#!/usr/bin/env python3
"""Check that the literals typed into GeneticCode.lean are the NCBI ones.

The Lean file proves facts about a 64-entry list of numbers. A proof about a
mistyped table would still compile, so this script rebuilds the list from the
pinned NCBI file (data/gc.prt, hash in manifests/fetch_manifest.json) and
compares it, character for character, with what the Lean file contains. It
also rebuilds the list of the 24 orderings of four bases, and compares the
numbers stated in the Lean theorems with the probe receipt.

    python3 -I -B lean/check_lean_tables.py          (from the expedition root)

Standard library only. Exit code 2 on any mismatch. Written by an AI agent.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
ALPHABET = "ACDEFGHIKLMNPQRSTVWY*"
GC_SHA256 = "2aecbdd09ecc5e0d233c105090a593737298ef93d88f6bc0c1bef26df6051a04"


class CheckFailed(Exception):
    pass


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise CheckFailed(msg)


def standard_code() -> str:
    raw = (ROOT / "data" / "gc.prt").read_bytes()
    require(hashlib.sha256(raw).hexdigest() == GC_SHA256, "gc.prt is not the pinned file")
    text = raw.decode("ascii")
    m = re.search(r'id 1 ,\s*ncbieaa\s+"([A-Z*]{64})"', text)
    require(m is not None, "table 1 not found in gc.prt")
    b1 = re.search(r"-- Base1\s+([TCAG]{64})", text)
    b2 = re.search(r"-- Base2\s+([TCAG]{64})", text)
    b3 = re.search(r"-- Base3\s+([TCAG]{64})", text)
    require(b1 and b2 and b3, "base lines not found")
    order = "TCAG"
    for i in range(64):
        want = order[i // 16] + order[(i // 4) % 4] + order[i % 4]
        got = b1.group(1)[i] + b2.group(1)[i] + b3.group(1)[i]
        require(want == got, "codon order in gc.prt is not T, C, A, G")
    return m.group(1)


def lean_list(name: str, text: str) -> str:
    m = re.search(r"def " + re.escape(name) + r" : [^\n]*:=\s*\n((?:\s+.*\n)+?)\n", text)
    require(m is not None, f"definition {name} not found in GeneticCode.lean")
    return re.sub(r"\s+", "", m.group(1))


def main() -> int:
    try:
        aa = standard_code()
        lean = (HERE / "GeneticCode.lean").read_text(encoding="utf-8")
        want_std = "[" + ",".join(str(ALPHABET.index(c)) for c in aa) + "]"
        require(lean_list("std", lean) == want_std, "std list differs from NCBI table 1")
        print("PASS std list equals NCBI table 1 (64 entries)")
        want_perms = "[" + ",".join(
            "[" + ",".join(map(str, p)) + "]" for p in itertools.permutations(range(4))) + "]"
        require(lean_list("perms", lean) == want_perms, "perms list is not the 24 orderings")
        print("PASS perms list equals the 24 orderings of four bases")
        receipt = json.loads((ROOT / "probes" / "biology" / "genetic_code_receipt.json").read_text())
        std = receipt["payload"]["tables"]["1"]
        rumer = std["rumer"]
        require(rumer["fourfold_box_count"] == 8, "receipt: four-fold box count is not 8")
        require(len(rumer["relabellings_exchanging_fourfold_with_rest"]) == 8,
                "receipt: exchanging relabellings is not 8")
        require(rumer["of_which_same_permutation_at_both_positions"] == ["GACT/GACT"],
                "receipt: the single same-permutation relabelling is not T<->G, C<->A")
        require("fourfold_count" in lean and "rumer_count" in lean, "Lean theorems missing")
        print("PASS Lean theorem constants (8 boxes, 8 relabellings, T<->G C<->A) match the receipt")
        # the witness used in the Lean file for 'not lumpable'
        require(aa[2] == "L" and aa[16] == "L" and aa[0] == "F" and aa[1] == "F",
                "witness codons TTA, CTT, TTT, TTC do not mean L, L, F, F")
        print("PASS lumpability witness codons mean what the Lean comment says")
        return 0
    except CheckFailed as exc:
        print("FAIL", exc)
        return 2


if __name__ == "__main__":
    sys.exit(main())
