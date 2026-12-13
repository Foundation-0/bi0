#!/usr/bin/env python3
"""Executed links from this expedition to sibling Foundation-0 repositories.

A link counts as executed only if an object built here is passed to code that
lives in the sibling repository and both sides give the same exact number.
Three links are run:

  L1  genetic code  ->  continuum  (Kemeny-Snell lumpability, same object)
      The 64-codon substitution chain of each NCBI table, with codons grouped
      by meaning, is given to continuum's kemeny_snell_lumpability_defect_q.
      Its answer must equal the "largest spread" this expedition computed
      with its own code.

  L2  selection on correlated traits  ->  continuum  (Schur complement, instance)
      Lande-Arnold selection with one trait left unmeasured, computed here
      from the definition (solve P*beta = s on the measured traits), must
      equal continuum's schur_omitted2 / schur_omitted3 on the same numbers.

  L3  saturating responses  ->  continuum  (Moebius map and cross-ratio, same object)
      continuum's compartment map q(p; r, c) is defined inside a function and
      cannot be imported. Its formula is checked to be present, word for
      word, in the pinned sibling file, and is then shown to be the Moebius
      map with matrix [[r - c, c], [r - 1, 1]]. Michaelis-Menten is the
      Moebius map [[Vmax, 0], [1, Km]]. Both keep the cross-ratio; a Hill
      response with exponent 2 does not (the control that must fail).

The sibling checkouts are looked for next to this repository (or under the
directory named by the environment variable F0_SIBLINGS). Every sibling file
used is pinned by SHA-256; if a file is missing or has changed, the link is
reported as SKIPPED or STALE, never as passed.

    python3 -I -B probes/convergence/bridges.py --write probes/convergence/bridges_receipt.json
    python3 -I -B probes/convergence/bridges.py --check probes/convergence/bridges_receipt.json

Standard library only, exact arithmetic only. Written by an AI agent.
"""
from __future__ import annotations

import hashlib
import importlib.util
import json
import os
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SIBLINGS = Path(os.environ.get("F0_SIBLINGS", str(ROOT.parents[2])))

PINS = {
    "continuum_lumpability": {
        "repo": "continuum", "commit": "a0b7bae30fd09280f55629a3c84df3888237811d",
        "path": "periodic-table-invariants/verify_periodic_table_invariants.py",
        "sha256": "6bfd6a83add46178ced79a0a8d66ae279879eddd6c060c5bd37eb6270a606ede",
    },
    "continuum_schur": {
        "repo": "continuum", "commit": "a0b7bae30fd09280f55629a3c84df3888237811d",
        "path": "studies/schur-omitted-gauge-invariance/schur_omitted_gauge_verifier.py",
        "sha256": "9ae648e89ef76ee40ff3b7a991b343b830111cf1e45197725235ad249ffc5d9f",
    },
    "continuum_moebius": {
        "repo": "continuum", "commit": "a0b7bae30fd09280f55629a3c84df3888237811d",
        "path": "expedition-synthesis/optimal_inertia_rank.py",
        "sha256": "91489eecb14ce89e20af0ce9be6e249887a7319ae583f9107f8c147234548b59",
    },
}

ASMA_LINES = (
    "def asma_q(p_val: Fraction, r_val: Fraction, c_val: Fraction) -> Fraction:",
    "return (r_val * p_val + c_val * (Fraction(1) - p_val)) / (",
    "r_val * p_val + (Fraction(1) - p_val)",
    "def cross_ratio(x1: Fraction, x2: Fraction, x3: Fraction, x4: Fraction) -> Fraction:",
    "return ((x1 - x3) * (x2 - x4)) / ((x1 - x4) * (x2 - x3))",
)


class CheckFailed(Exception):
    pass


class Skipped(Exception):
    pass


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise CheckFailed(msg)


def fq(x: Fraction) -> str:
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def sibling_file(key: str) -> Path:
    pin = PINS[key]
    path = SIBLINGS / pin["repo"] / pin["path"]
    if not path.is_file():
        raise Skipped(f"{pin['repo']}/{pin['path']} not found under {SIBLINGS}")
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    if digest != pin["sha256"]:
        raise Skipped(f"STALE: {pin['repo']}/{pin['path']} has sha256 {digest}, pinned {pin['sha256']}")
    return path


def load_module(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    require(spec is not None and spec.loader is not None, f"cannot load {path}")
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


# ------------------------------------------------------------------ L1

def link_lumpability() -> dict:
    gcs = load_module("bi0_genetic_code", ROOT / "probes" / "biology" / "genetic_code_structure.py")
    sib = load_module("continuum_pti", sibling_file("continuum_lumpability"))
    tables = gcs.parse_gc_prt(gcs.GC_PATH.read_text(encoding="ascii"))
    receipt = json.loads((ROOT / "probes" / "biology" / "genetic_code_receipt.json").read_text())
    ninth = Fraction(1, 9)
    rows = {}
    for tid, tab in sorted(tables.items()):
        aa = tab["aa"]
        trans = []
        for i in range(64):
            row = [Fraction(0)] * 64
            for j, _pos, _old, _new in gcs.NEIGH[i]:
                row[j] += ninth
            trans.append(tuple(row))
        blocks: dict[str, list[int]] = {}
        for i in range(64):
            blocks.setdefault(aa[i], []).append(i)
        partition = tuple(tuple(v) for _k, v in sorted(blocks.items()))
        theirs = sib.kemeny_snell_lumpability_defect_q(tuple(trans), partition)
        ours = Fraction(receipt["payload"]["tables"][str(tid)]["lumpability_uniform"]["largest_spread"])
        require(theirs == ours, f"table {tid}: continuum says {theirs}, this expedition says {ours}")
        rows[str(tid)] = fq(theirs)
    # control: a code that is lumpable by construction
    trans = []
    for i in range(64):
        row = [Fraction(0)] * 64
        for j, _pos, _old, _new in gcs.NEIGH[i]:
            row[j] += ninth
        trans.append(tuple(row))
    first_base = tuple(tuple(range(16 * b, 16 * b + 16)) for b in range(4))
    control = sib.kemeny_snell_lumpability_defect_q(tuple(trans), first_base)
    require(control == 0, "control: grouping by first base should be exactly lumpable")
    require(all(Fraction(v) > 0 for v in rows.values()), "some NCBI table came out exactly lumpable")
    return {
        "connection": "same object",
        "sibling_function": "kemeny_snell_lumpability_defect_q",
        "tables_compared": len(rows),
        "defect_by_table": rows,
        "all_equal_to_this_expedition": True,
        "control_first_base_partition_defect": fq(control),
    }


# ------------------------------------------------------------------ L2

def solve2(p11: Fraction, p12: Fraction, p22: Fraction, s1: Fraction, s2: Fraction):
    det = p11 * p22 - p12 * p12
    require(det != 0, "singular 2x2")
    return (s1 * p22 - s2 * p12) / det, (p11 * s2 - p12 * s1) / det


def link_omitted_trait() -> dict:
    sib = load_module("continuum_schur", sibling_file("continuum_schur"))
    two = []
    for (a, b, c, beta, gamma) in ((4, 2, 3, 5, 7), (9, -3, 2, 1, 4), (5, 0, 6, 2, 3),
                                    (7, 5, 4, -2, 6), (3, 1, 1, 0, 2), (6, 2, 5, 3, 0)):
        # Traits x (measured) and z (not measured): variances a, c, covariance b.
        # True selection gradients beta (on x) and gamma (on z).
        s_x = Fraction(a * beta + b * gamma)          # selection differential on x
        naive = s_x / a                               # gradient estimated from x alone
        bias = naive - beta
        fitness_var = Fraction(beta * beta * a + 2 * beta * gamma * b + gamma * gamma * c)
        unexplained = fitness_var - s_x * s_x / a     # fitness variance x cannot account for
        theirs = sib.schur_omitted2(a, b, c, beta, gamma)
        require(Fraction(theirs["bias"]) == bias, "2 traits: bias differs")
        require(Fraction(theirs["excess"]) == unexplained, "2 traits: unexplained variance differs")
        require(bias == Fraction(gamma * b, a), "2 traits: bias is not gamma*b/a")
        require(unexplained == Fraction(gamma * gamma * (a * c - b * b), a), "2 traits: not gamma^2 * Schur")
        two.append({"P": [a, b, c], "beta": beta, "gamma": gamma, "bias": fq(bias),
                    "unexplained_fitness_variance": fq(unexplained)})
    three = []
    for (S, beta, gamma) in (([[4, 1, 2], [1, 3, 1], [2, 1, 5]], [2, 3], 7),
                             ([[6, -1, 2], [-1, 5, 0], [2, 0, 3]], [1, -2], 4),
                             ([[2, 1, 0], [1, 2, 1], [0, 1, 2]], [3, 1], 5)):
        p, q, s = S[0]
        r, t, c = S[1][1], S[1][2], S[2][2]
        s1 = Fraction(p * beta[0] + q * beta[1] + s * gamma)
        s2 = Fraction(q * beta[0] + r * beta[1] + t * gamma)
        est1, est2 = solve2(Fraction(p), Fraction(q), Fraction(r), s1, s2)
        fitness_var = Fraction(
            beta[0] * beta[0] * p + 2 * beta[0] * beta[1] * q + beta[1] * beta[1] * r
            + 2 * gamma * (beta[0] * s + beta[1] * t) + gamma * gamma * c)
        unexplained = fitness_var - (est1 * s1 + est2 * s2)
        theirs = sib.schur_omitted3(S, beta, gamma)
        require(Fraction(theirs["excess"]) == unexplained, "3 traits: unexplained variance differs")
        require(Fraction(theirs["gamma2_schur"]) == unexplained, "3 traits: not gamma^2 * Schur")
        three.append({"P": S, "beta": beta, "gamma": gamma,
                      "estimated_gradients": [fq(est1), fq(est2)],
                      "bias": [fq(est1 - beta[0]), fq(est2 - beta[1])],
                      "unexplained_fitness_variance": fq(unexplained)})
    refused = False
    try:
        sib.schur_omitted2(1, 2, 1, 1, 1)             # not a possible covariance matrix
    except Exception as exc:                          # the sibling's own refusal class
        refused = type(exc).__name__ == "ExactFail"
    require(refused, "control: an impossible covariance matrix was not refused")
    require(two[-1]["bias"] == "0", "control: gamma = 0 should give zero bias")
    return {
        "connection": "instance",
        "sibling_functions": ["schur_omitted2", "schur_omitted3"],
        "two_trait_cases": two,
        "three_trait_cases": three,
        "control_gamma_zero_bias": two[-1]["bias"],
        "control_impossible_matrix_refused": refused,
    }


# ------------------------------------------------------------------ L3

def cross_ratio(x1: Fraction, x2: Fraction, x3: Fraction, x4: Fraction) -> Fraction:
    return ((x1 - x3) * (x2 - x4)) / ((x1 - x4) * (x2 - x3))


def moebius(m: tuple, x: Fraction) -> Fraction:
    (a, b), (c, d) = m
    return (a * x + b) / (c * x + d)


def link_moebius() -> dict:
    text = sibling_file("continuum_moebius").read_text(encoding="utf-8")
    for line in ASMA_LINES:
        require(line in text, f"sibling formula line not found: {line}")
    quad = (Fraction(1, 20), Fraction(1, 10), Fraction(1, 5), Fraction(2, 5))
    cr_in = cross_ratio(*quad)
    worlds = []
    for r, c in ((Fraction(16), Fraction(0)), (Fraction(11), Fraction(1, 4)),
                 (Fraction(37, 5), Fraction(2, 11))):
        matrix = ((r - c, c), (r - 1, Fraction(1)))
        for p in quad:
            copied = (r * p + c * (Fraction(1) - p)) / (r * p + (Fraction(1) - p))
            require(copied == moebius(matrix, p), "compartment map is not the stated Moebius map")
        out = [moebius(matrix, p) for p in quad]
        require(cross_ratio(*out) == cr_in, "compartment map changed the cross-ratio")
        worlds.append({"r": fq(r), "c": fq(c), "determinant": fq(matrix[0][0] - c * (r - 1))})
    enzymes = []
    for vmax, km in ((Fraction(10), Fraction(3)), (Fraction(7, 2), Fraction(1, 8)),
                     (Fraction(250), Fraction(41, 10))):
        matrix = ((vmax, Fraction(0)), (Fraction(1), km))
        conc = (Fraction(1, 2), Fraction(1), Fraction(3), Fraction(10))
        out = [moebius(matrix, s) for s in conc]
        require(cross_ratio(*out) == cross_ratio(*conc), "Michaelis-Menten changed the cross-ratio")
        enzymes.append({"Vmax": fq(vmax), "Km": fq(km), "cross_ratio": fq(cross_ratio(*out))})
    conc = (Fraction(1, 2), Fraction(1), Fraction(3), Fraction(10))
    hill = [s * s / (1 + s * s) for s in conc]
    require(cross_ratio(*hill) != cross_ratio(*conc), "control: Hill exponent 2 kept the cross-ratio")
    return {
        "connection": "same object",
        "sibling_formula_lines_found": len(ASMA_LINES),
        "compartment_map_matrix": "[[r - c, c], [r - 1, 1]]",
        "michaelis_menten_matrix": "[[Vmax, 0], [1, Km]]",
        "input_cross_ratio": fq(cr_in),
        "compartment_worlds": worlds,
        "michaelis_menten_cases": enzymes,
        "control_hill_2": {"input_cross_ratio": fq(cross_ratio(*conc)),
                           "output_cross_ratio": fq(cross_ratio(*hill)), "kept": False},
        "lean": "lean/LifeIdentities.lean: cross_ratio_invariant, hill2_breaks_cross_ratio",
    }


def build() -> dict:
    links = {}
    for name, fn in (("L1_lumpability", link_lumpability), ("L2_omitted_trait", link_omitted_trait),
                     ("L3_moebius", link_moebius)):
        try:
            links[name] = {"status": "executed", **fn()}
        except Skipped as exc:
            links[name] = {"status": "skipped", "reason": str(exc)}
    payload = {"pins": PINS, "links": links}
    blob = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()
    return {"payload": payload, "payload_sha256": hashlib.sha256(blob).hexdigest()}


def main(argv: list[str]) -> int:
    try:
        if "--pins" in argv:
            for key, pin in PINS.items():
                path = SIBLINGS / pin["repo"] / pin["path"]
                print(key, hashlib.sha256(path.read_bytes()).hexdigest())
            return 0
        out = build()
        skipped = [k for k, v in out["payload"]["links"].items() if v["status"] != "executed"]
        if "--write" in argv:
            require(not skipped, f"refusing to write a receipt with skipped links: {skipped}")
            target = Path(argv[argv.index("--write") + 1])
            target.write_text(json.dumps(out, indent=1, sort_keys=True) + "\n", encoding="utf-8")
            print("wrote", target.name, out["payload_sha256"])
            return 0
        if "--check" in argv:
            if skipped:
                for k in skipped:
                    print("SKIPPED", k, out["payload"]["links"][k]["reason"])
                return 3
            stored = json.loads(Path(argv[argv.index("--check") + 1]).read_text(encoding="utf-8"))
            require(stored["payload_sha256"] == out["payload_sha256"], "receipt does not match a fresh run")
            print("PASS bridges payload_sha256=" + out["payload_sha256"])
            return 0
        print(json.dumps(out, indent=1, sort_keys=True))
        return 0
    except CheckFailed as exc:
        print("FAIL", exc)
        return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
