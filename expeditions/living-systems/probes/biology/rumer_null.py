#!/usr/bin/env python3
"""How special is Rumer's exchange? An exact count, in two layers.

In the standard genetic code 8 of the 16 codon boxes are "four-fold" (the
third base does not matter). Rumer (1966) noticed that swapping T with G and
C with A in the first two positions turns every four-fold box into one that
is not, and back. genetic_code_structure.py found that exactly 8 of the 576
relabellings of the first two positions do this.

This probe asks whether that is surprising, by exhaustive counting.

  Layer 0. Take every way of choosing 8 boxes out of 16 (12,870 ways). For
           how many is there at least one relabelling that exchanges the
           chosen boxes with the rest?
  Layer 1. Keep only the "nested" choices: the sets of second bases allowed
           after each first base can be ordered so that each contains the
           next. (This is what a threshold rule gives: a box is four-fold
           when first base strength plus second base strength is large
           enough.) Ask the same question.

It also checks that when an exchanging relabelling exists, their number
equals the number of relabellings that keep the chosen set fixed, which is
why the count for the real code is 8.

    python3 -I -B probes/biology/rumer_null.py --write probes/biology/rumer_null_receipt.json
    python3 -I -B probes/biology/rumer_null.py --check probes/biology/rumer_null_receipt.json

Standard library only; integers and exact fractions only. Written by an AI agent.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import re
import sys
from fractions import Fraction
from math import factorial
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
GC_PATH = ROOT / "data" / "gc.prt"
GC_SHA256 = "2aecbdd09ecc5e0d233c105090a593737298ef93d88f6bc0c1bef26df6051a04"
PERMS = tuple(itertools.permutations(range(4)))
BASES = "TCAG"


class CheckFailed(Exception):
    pass


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise CheckFailed(msg)


def fq(x: Fraction) -> str:
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def nibble_map(p: tuple) -> tuple:
    """Image of each 4-bit set of second bases under the relabelling p."""
    return tuple(sum(1 << p[y] for y in range(4) if (n >> y) & 1) for n in range(16))


NIBBLE = tuple(nibble_map(p) for p in PERMS)


def arrangements(rows: tuple) -> int:
    """Number of orderings of the four rows that give the same list."""
    out = 1
    for value in set(rows):
        out *= factorial(rows.count(value))
    return out


def analyse(rows: tuple) -> dict:
    """rows[x] = 4-bit set of second bases y such that box (x, y) is chosen."""
    comp = tuple(15 ^ r for r in rows)
    comp_sorted = tuple(sorted(comp))
    own_sorted = tuple(sorted(rows))
    exchange = 0
    stabiliser = 0
    same_both = []
    for k, p in enumerate(PERMS):
        mapped = tuple(NIBBLE[k][r] for r in rows)
        ms = tuple(sorted(mapped))
        if ms == comp_sorted:
            exchange += arrangements(ms)
        if ms == own_sorted:
            stabiliser += arrangements(ms)
        # same relabelling at both positions: row x goes to row p[x]
        if all(mapped[x] == comp[p[x]] for x in range(4)):
            same_both.append("".join(BASES[p[t]] for t in range(4)))
    return {"exchange": exchange, "stabiliser": stabiliser, "same_both": same_both}


def analyse_slow(rows: tuple) -> tuple:
    """The same three answers by moving the 16 boxes one at a time."""
    chosen = frozenset((x, y) for x in range(4) for y in range(4) if (rows[x] >> y) & 1)
    rest = frozenset((x, y) for x in range(4) for y in range(4)) - chosen
    exchange = stabiliser = same = 0
    for p1 in PERMS:
        for p2 in PERMS:
            image = frozenset((p1[x], p2[y]) for (x, y) in chosen)
            exchange += image == rest
            stabiliser += image == chosen
            same += image == rest and p1 == p2
    return exchange, stabiliser, same


def is_nested(rows: tuple) -> bool:
    ordered = sorted(rows, key=lambda r: bin(r).count("1"))
    return all(ordered[i] & ordered[i + 1] == ordered[i] for i in range(3))


def standard_rows() -> tuple:
    raw = GC_PATH.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == GC_SHA256, "gc.prt is not the pinned file")
    m = re.search(r'id 1 ,\s*ncbieaa\s+"([A-Z*]{64})"', raw.decode("ascii"))
    require(m is not None, "table 1 not found")
    aa = m.group(1)
    rows = []
    for x in range(4):
        r = 0
        for y in range(4):
            box = aa[16 * x + 4 * y: 16 * x + 4 * y + 4]
            if len(set(box)) == 1:
                r |= 1 << y
        rows.append(r)
    return tuple(rows)


def build() -> dict:
    std = standard_rows()
    std_info = analyse(std)
    require(sum(bin(r).count("1") for r in std) == 8, "standard code does not have 8 four-fold boxes")
    total = with_exchange = with_same = nested = nested_exchange = nested_same = cross_checked = 0
    shapes: dict[tuple, list[int]] = {}
    for rows in itertools.product(range(16), repeat=4):
        if sum(bin(r).count("1") for r in rows) != 8:
            continue
        total += 1
        info = analyse(rows)
        require(info["exchange"] in (0, info["stabiliser"]),
                "number of exchanging relabellings is neither 0 nor the stabiliser size")
        if total % 41 == 0:
            slow = analyse_slow(rows)
            require(slow == (info["exchange"], info["stabiliser"], len(info["same_both"])),
                    "fast and slow counts disagree")
            cross_checked += 1
        has = info["exchange"] > 0
        same = bool(info["same_both"])
        with_exchange += has
        with_same += same
        if is_nested(rows):
            nested += 1
            nested_exchange += has
            nested_same += same
            shape = tuple(sorted((bin(r).count("1") for r in rows), reverse=True))
            entry = shapes.setdefault(shape, [0, 0])
            entry[0] += 1
            entry[1] += has
    require(total == 12870, "did not enumerate 12,870 choices")
    require(analyse_slow(std) == (std_info["exchange"], std_info["stabiliser"], len(std_info["same_both"])),
            "fast and slow counts disagree on the standard code")
    payload = {
        "source": {"file": "data/gc.prt", "sha256": GC_SHA256},
        "standard_code": {
            "second_bases_giving_a_fourfold_box_after_each_first_base":
                {BASES[x]: "".join(BASES[y] for y in range(4) if (std[x] >> y) & 1) for x in range(4)},
            "is_nested": is_nested(std),
            "row_sizes": sorted((bin(r).count("1") for r in std), reverse=True),
            "relabellings_exchanging": std_info["exchange"],
            "relabellings_fixing_the_set": std_info["stabiliser"],
            "same_relabelling_at_both_positions": std_info["same_both"],
        },
        "layer_0_all_choices_of_8_boxes": {
            "choices": total,
            "with_an_exchanging_relabelling": with_exchange,
            "share": fq(Fraction(with_exchange, total)),
            "with_one_using_the_same_relabelling_twice": with_same,
            "share_same_twice": fq(Fraction(with_same, total)),
        },
        "layer_1_nested_choices_only": {
            "choices": nested,
            "with_an_exchanging_relabelling": nested_exchange,
            "share": fq(Fraction(nested_exchange, nested)),
            "with_one_using_the_same_relabelling_twice": nested_same,
            "share_same_twice": fq(Fraction(nested_same, nested)),
            "by_row_sizes": {",".join(map(str, k)): {"choices": v[0], "with_exchange": v[1]}
                             for k, v in sorted(shapes.items())},
        },
        "choices_cross_checked_box_by_box": cross_checked,
        "reading": "exhaustive count; oracle class exact",
    }
    blob = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()
    return {"payload": payload, "payload_sha256": hashlib.sha256(blob).hexdigest()}


def main(argv: list[str]) -> int:
    try:
        out = build()
        if "--write" in argv:
            target = Path(argv[argv.index("--write") + 1])
            target.write_text(json.dumps(out, indent=1, sort_keys=True) + "\n", encoding="utf-8")
            print("wrote", target.name, out["payload_sha256"])
        elif "--check" in argv:
            stored = json.loads(Path(argv[argv.index("--check") + 1]).read_text(encoding="utf-8"))
            require(stored["payload_sha256"] == out["payload_sha256"], "receipt does not match a fresh run")
            print("PASS rumer_null payload_sha256=" + out["payload_sha256"])
        else:
            print(json.dumps(out, indent=1, sort_keys=True))
        return 0
    except CheckFailed as exc:
        print("FAIL", exc)
        return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
