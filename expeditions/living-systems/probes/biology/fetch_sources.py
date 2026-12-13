#!/usr/bin/env python3
"""Fetch the public sources this expedition reads, and write a fetch manifest.

Raw files go to data/ (git-ignored). The manifest (URL, date, size, SHA-256) is
committed. Run with --check to re-hash files already on disk against the manifest.

    python3 -I -B probes/biology/fetch_sources.py            # fetch what is missing
    python3 -I -B probes/biology/fetch_sources.py --check    # verify hashes only
"""
from __future__ import annotations

import datetime
import hashlib
import json
import sys
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / "data"
MANIFEST = ROOT / "manifests" / "fetch_manifest.json"

SOURCES = [
    {
        "id": "NCBI_GC",
        "file": "gc.prt",
        "url": "https://ftp.ncbi.nlm.nih.gov/entrez/misc/data/gc.prt",
        "terms": "NCBI genetic code tables; US Government work, public domain",
    },
    {
        "id": "ANAGE",
        "file": "anage_dataset.zip",
        "url": "https://genomics.senescence.info/species/dataset.zip",
        "terms": "AnAge (Human Ageing Genomic Resources); CC BY per the HAGR site",
    },
    {
        "id": "PANTH",
        "file": "PanTHERIA_1-0_WR05_Aug2008.txt",
        "url": "https://esapubs.org/archive/ecol/E090/184/PanTHERIA_1-0_WR05_Aug2008.txt",
        "terms": "PanTHERIA 1.0, Jones et al. 2009, Ecological Archives E090-184",
    },
    {
        "id": "WOL_INDEX",
        "file": "wol_network_info.csv",
        "url": "https://www.web-of-life.es/get_network_info.php",
        "terms": "Web of Life index (Bascompte lab); each network cites its original paper",
    },
]


def fail(msg: str) -> None:
    sys.stderr.write("FAIL " + msg + "\n")
    raise SystemExit(2)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def fetch(url: str, dest: Path) -> None:
    req = urllib.request.Request(url, headers={"User-Agent": "research-fetch/1.0"})
    with urllib.request.urlopen(req, timeout=120) as resp:
        body = resp.read()
    if len(body) == 0:
        fail("empty response from " + url)
    dest.write_bytes(body)


def load_manifest() -> dict:
    if MANIFEST.exists():
        return json.loads(MANIFEST.read_text(encoding="utf-8"))
    return {"schema": "bi0.fetch_manifest.v1", "entries": {}}


def main(argv: list[str]) -> int:
    check_only = "--check" in argv
    extra = [a for a in argv if a.startswith("--wol=")]
    manifest = load_manifest()
    entries = manifest["entries"]
    sources = list(SOURCES)
    for arg in extra:
        for name in arg[len("--wol="):].split(","):
            sources.append({
                "id": "WOL_" + name,
                "file": "wol/" + name + ".json",
                "url": "https://www.web-of-life.es/get_networks.php?network_name=" + name,
                "terms": "Web of Life network; cite the original paper named in the index",
            })
    DATA.mkdir(exist_ok=True)
    (DATA / "wol").mkdir(exist_ok=True)
    bad = 0
    for src in sources:
        path = DATA / src["file"]
        known = entries.get(src["id"])
        if check_only:
            if known is None or not path.exists():
                continue
            if sha256_file(path) != known["sha256"]:
                sys.stderr.write("MISMATCH " + src["id"] + "\n")
                bad += 1
            continue
        if not path.exists():
            fetch(src["url"], path)
        digest = sha256_file(path)
        if known is not None and known["sha256"] != digest:
            fail("hash of " + src["id"] + " differs from the manifest; upstream changed")
        if known is None:
            entries[src["id"]] = {
                "file": src["file"],
                "url": src["url"],
                "terms": src["terms"],
                "retrieved": datetime.date.today().isoformat(),
                "bytes": path.stat().st_size,
                "sha256": digest,
            }
    if check_only:
        for key, known in sorted(entries.items()):
            path = DATA / known["file"]
            if path.exists() and sha256_file(path) != known["sha256"]:
                sys.stderr.write("MISMATCH " + key + "\n")
                bad += 1
        print("checked", len(entries), "entries;", bad, "mismatches")
        return 2 if bad else 0
    MANIFEST.write_text(json.dumps(manifest, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    print("manifest entries:", len(entries))
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
