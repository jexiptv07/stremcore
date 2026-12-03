#!/usr/bin/env python3
"""Update the StremCore catalog from the first ten SoloLatino listing pages."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from html import unescape
import json
from pathlib import Path
import re
import subprocess
import sys
import unicodedata
from urllib.parse import urljoin, urlsplit
import zlib

BASE = "https://sololatino.net"
PAGES = 10
ANCHOR = re.compile(r"""<a\b[^>]*\bhref=(["'])(.*?)\1[^>]*>(.*?)</a>""", re.I | re.S)
IMAGE = re.compile(r"""<img\b[^>]*\bsrc=(["'])(.*?)\1""", re.I | re.S)
JSON_LD = re.compile(r"""<script\b[^>]*type=["']application/ld\+json["'][^>]*>(.*?)</script>""", re.I | re.S)
EPISODE = re.compile(r"/serie/([^/]+)/temporada-([1-9]\d*)/episodio-([1-9]\d*)/?")
SECTIONS = {"movies": ("peliculas", "pelicula", "Movie"), "series": ("series", "serie", "TVSeries")}


def fetch(url):
    result = subprocess.run(
        ["curl", "--fail", "--location", "--silent", "--show-error",
         "--proto", "=https", "--proto-redir", "=https",
         "--max-time", "15", "--retry", "1", "--retry-delay", "1",
         "--user-agent", "Mozilla/5.0", url],
        capture_output=True, encoding="utf-8", errors="replace",
    )
    if result.returncode:
        print(f"Aviso: {url}: {result.stderr.strip()}", file=sys.stderr)
        return ""
    return result.stdout


def clean(value):
    return " ".join(unescape(re.sub(r"<[^>]*>", " ", value)).split()) if isinstance(value, str) else ""


def tag_text(html, name):
    pattern = rf"""<([a-z0-9]+)\b[^>]*class=["'][^"']*\b{name}\b[^"']*["'][^>]*>(.*?)</\1>"""
    match = re.search(pattern, html, re.I | re.S)
    return clean(match[2]) if match else ""


def anchors(html):
    for match in ANCHOR.finditer(html):
        url = urlsplit(urljoin(BASE, unescape(match[2])))
        if url.scheme == "https" and url.hostname == "sololatino.net":
            yield url.path.rstrip("/"), match[3]


def poster(html):
    image = IMAGE.search(html)
    if image:
        url = urljoin(BASE, unescape(image[2]))
        if url.startswith("https://"):
            return url
    return ""


def cards(html, kind):
    path_prefix = "/" + SECTIONS[kind][1] + "/"
    for path, block in anchors(html):
        if not path.startswith(path_prefix) or "/" in path[len(path_prefix):]:
            continue
        title = tag_text(block, "card__title")
        if title:
            year = tag_text(block, "card__year")
            yield BASE + path, {
                "titulo": title, "poster": poster(block),
                "release_date": f"{year}-01-01" if re.fullmatch(r"\d{4}", year) else "",
            }


def detail(html, kind):
    for match in JSON_LD.finditer(html):
        try:
            document = json.loads(match[1])
        except json.JSONDecodeError:
            continue
        if not isinstance(document, dict):
            continue
        for item in document.get("@graph", [document]):
            if not isinstance(item, dict) or item.get("@type") != SECTIONS[kind][2]:
                continue
            result = {"overview": clean(item.get("description"))}
            date = item.get("datePublished")
            if isinstance(date, str) and re.fullmatch(r"\d{4}-\d{2}-\d{2}", date):
                result["release_date"] = date
            rating = item.get("aggregateRating") or {}
            value = rating.get("ratingValue") if isinstance(rating, dict) else None
            if isinstance(value, (float, int)) and not isinstance(value, bool):
                result["rating"] = value
            return result
    return {}


def episodes(html):
    for path, block in anchors(html):
        match = EPISODE.fullmatch(path)
        if match:
            slug, season, number = match.groups()
            yield BASE + "/serie/" + slug, int(season), int(number), {
                "titulo": tag_text(block, "ep-card__ep") or tag_text(block, "leading-tight"),
                "imagen": poster(block), "sololatino_url": BASE + path,
            }


def title_key(record):
    raw = unicodedata.normalize("NFKD", (record.get("titulo") or "").casefold())
    title = "".join(char for char in raw if char.isalnum())
    return title, (record.get("release_date") or "")[:4]


def read(path):
    return json.loads(path.read_text(encoding="utf-8")) if path.exists() else {}


def save(path, record):
    if read(path) == record:
        return False
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(".tmp")
    temporary.write_text(json.dumps(record, ensure_ascii=False, separators=(",", ":")) + "\n", encoding="utf-8")
    temporary.replace(path)
    return True


class Catalog:
    def __init__(self, directory):
        self.directory = directory
        self.records = {}
        self.sources = {}
        self.titles = {}
        for path in directory.glob("*.json"):
            record = read(path)
            record_id = record.get("id")
            if not isinstance(record_id, int) or record_id <= 0:
                continue
            self.records[record_id] = record
            if record.get("sololatino_url"):
                self.sources[record["sololatino_url"]] = record_id
            self.titles.setdefault(title_key(record), []).append(record_id)

    def match(self, url, card):
        if url in self.sources:
            return self.sources[url]
        key = title_key(card)
        if all(key):
            candidates = [record_id for record_id in self.titles.get(key, [])
                          if not self.records[record_id].get("sololatino_url")]
            if len(candidates) == 1:
                return candidates[0]
        record_id = 1 + (zlib.crc32(url.encode()) & 0x7ffffffe)
        while record_id in self.records:
            record_id = record_id % 2147483647 + 1
        return record_id

    def merge(self, url, card, metadata, now):
        record_id = self.match(url, card)
        old = self.records.get(record_id, {})
        record = dict(old)
        if not old:
            record.update(id=record_id, slug=urlsplit(url).path.rsplit("/", 1)[-1], added_at=now,
                          genres=[], release_date="")
            if self.directory.name == "movies":
                record["servidores"] = []
        for key, value in {**card, **metadata}.items():
            if value not in ("", None) and not record.get(key):
                record[key] = value
        if metadata.get("release_date") and record.get("release_date") == card.get("release_date"):
            record["release_date"] = metadata["release_date"]
        record["sololatino_url"] = url
        if metadata.get("overview"):
            record["sololatino_details"] = True
        changed = save(self.directory / f"{record_id}.json", record)
        self.records[record_id] = record
        self.sources[url] = record_id
        return changed

    def merge_episodes(self, incoming):
        seasons = {}
        for url, season, number, item in incoming:
            if url in self.sources:
                entries = seasons.setdefault((self.sources[url], season), {})
                entries.setdefault(number, {}).update({key: value for key, value in item.items() if value})
        changed = 0
        for (record_id, season), items in seasons.items():
            path = self.directory / str(record_id) / f"t{season}.json"
            previous = read(path)
            stored = {item["number"]: item for item in previous.get("episodios", [])}
            for number, item in items.items():
                episode = stored.setdefault(number, {
                    "number": number, "id": record_id * 100000 + season * 1000 + number,
                    "servidores": [],
                })
                episode["sololatino_url"] = item["sololatino_url"]
                for key in ("titulo", "imagen"):
                    if not episode.get(key) and item.get(key):
                        episode[key] = item[key]
                episode.setdefault("titulo", f"Episodio {number}")
            changed += save(path, {**previous, "serie_id": record_id, "number": season,
                                   "episodios": [stored[number] for number in sorted(stored)]})
        return changed


def listings(pool):
    requests = [(kind, page, f"{BASE}/{section}" + (f"?page={page}" if page > 1 else ""))
                for kind, (section, _, _) in SECTIONS.items() for page in range(1, PAGES + 1)]
    result = {kind: {} for kind in SECTIONS}
    valid = dict.fromkeys(SECTIONS, 0)
    for (kind, page, _), html in zip(requests, pool.map(fetch, [row[2] for row in requests])):
        matches = dict(cards(html, kind))
        if not matches:
            print(f"Aviso: {kind} página {page} sin fichas", file=sys.stderr)
            continue
        valid[kind] += 1
        result[kind].update(matches)
    for kind in result:
        print(f"{kind}: {valid[kind]}/{PAGES} páginas, {len(result[kind])} títulos únicos", flush=True)
    if not all(result.values()):
        raise RuntimeError("SoloLatino no devolvió fichas en una de las secciones")
    return result


def update(root, dry_run):
    with ThreadPoolExecutor(max_workers=4) as pool:
        found = listings(pool)
        if dry_run:
            return
        now = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        home = pool.submit(fetch, BASE + "/")
        for kind, items in found.items():
            catalog = Catalog(root / kind)
            pending = [url for url in items
                       if not catalog.records.get(catalog.sources.get(url), {}).get("sololatino_details")]
            fresh = dict(zip(pending, pool.map(fetch, pending)))
            changes = 0
            for url, card in items.items():
                changes += catalog.merge(url, card, detail(fresh.get(url, ""), kind), now)
            missing = sum(not catalog.records[catalog.sources[url]].get("overview") for url in items)
            print(f"{kind}: {changes} fichas cambiadas; {missing} sinopsis pendientes", flush=True)
            if kind == "series":
                current = [episode for episode in episodes(home.result()) if episode[0] in items]
                for html in fresh.values():
                    current.extend(episodes(html))
                print(f"series: {catalog.merge_episodes(current)} temporadas cambiadas", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", required=True, type=Path)
    parser.add_argument("--dry-run", action="store_true", help="leer el listado sin modificar archivos")
    options = parser.parse_args()
    try:
        update(options.root.resolve(), options.dry_run)
    except (OSError, RuntimeError, ValueError) as error:
        sys.exit(str(error))
