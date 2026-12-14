#!/usr/bin/env python3
"""Genuine single-site source mutation test suite for verify_order1_schmitt.py.

Each mutant replaces a unique occurrence of a single expression or statement
in a temporary copy of verify_order1_schmitt.py and runs it across all three
isolated Python execution modes (-I -B, -I -O -B, -I -B -W error). A mutant
is killed in a mode iff the verifier exits nonzero or fails to reproduce
certificate.json byte-for-byte.
"""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import tempfile


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


MUTATIONS: list[tuple[str, str, str]] = [
    # Core exact arithmetic
    (
        "pow_nat_init",
        "    require(exp >= 0, \"negative exponent in pow_nat\")\n    acc = 1",
        "    require(exp >= 0, \"negative exponent in pow_nat\")\n    acc = 2",
    ),
    (
        "fact_range_start",
        "    for k in range(1, n + 1):\n        acc = acc * k",
        "    for k in range(2, n + 1):\n        acc = acc * (k + 1)",
    ),
    (
        "binom_step_num",
        "        num = num * (n - r + j)",
        "        num = num * (n - r + j + 1)",
    ),
    (
        "alt_sign_flip",
        "    return 1 if (k % 2 == 0) else -1",
        "    return -1 if (k % 2 == 0) else 1",
    ),
    # Schmitt-PAC transition, dwell safety, and chatter tightness
    (
        "schmitt_cooldown_step",
        "    if cooldown > 0:\n        return (mode, cooldown - 1)",
        "    if cooldown > 0:\n        return (mode, cooldown)",
    ),
    (
        "schmitt_rise_strict",
        "        if x >= theta_high:\n            return (True, dwell - 1)",
        "        if x > theta_high:\n            return (True, dwell - 1)",
    ),
    (
        "schmitt_rise_cooldown",
        "            return (True, dwell - 1)",
        "            return (True, dwell)",
    ),
    (
        "schmitt_fall_strict",
        "    if x <= theta_low:\n        return (False, dwell - 1)",
        "    if x < theta_low:\n        return (False, dwell - 1)",
    ),
    (
        "schmitt_switched_cooldown_guard",
        "    if cooldown > 0:\n        return False",
        "    if cooldown > 1:\n        return False",
    ),
    (
        "chatter_witness_cooldown",
        "            out.append(theta_high if next_high else theta_low)\n            next_high = not next_high\n            cooldown = dwell - 1",
        "            out.append(theta_high if next_high else theta_low)\n            next_high = not next_high\n            cooldown = dwell",
    ),
    (
        "chatter_upper_formula",
        "            expected_max = (horizon + dwell - 1) // dwell",
        "            expected_max = (horizon + dwell) // dwell",
    ),
    (
        "dwell_safety_strict",
        "                switch_times[j] - switch_times[i] >= dwell,",
        "                switch_times[j] - switch_times[i] > dwell,",
    ),
    # Equivalence, separators, synchronization, and periodic cycles
    (
        "separator_hi_cmp",
        "    if hi1 < hi2:\n        return [hi1]",
        "    if hi1 <= hi2:\n        return [hi1]",
    ),
    (
        "separator_d1_suffix",
        "    if d1 < d2:\n        return ([hi1] * d1) + [lo_min]",
        "    if d1 < d2:\n        return ([hi1] * d1) + [hi1]",
    ),
    (
        "separator_lo1_suffix",
        "    if lo1 < lo2:\n        return ([hi1] * d1) + [lo2]",
        "    if lo1 < lo2:\n        return ([hi1] * d1) + [lo1]",
    ),
    (
        "canonical_cycle_second_half",
        "    return ([theta_high] * dwell) + ([theta_low] * dwell)",
        "    return ([theta_high] * dwell) + ([theta_high] * dwell)",
    ),
    (
        "sync_reset_length",
        "        sync_len = 2 * d1 - 1",
        "        sync_len = 2 * d1 - 2",
    ),
    (
        "deadband_width_def",
        "        deadband_width = hi1 - lo1 - 1",
        "        deadband_width = hi1 - lo1",
    ),
    (
        "periodic_switch_linear",
        "            require(len(sw_k) == 2 * k, \"repeated cycle switch scaling failed\")",
        "            require(len(sw_k) == 2 * k + 1, \"repeated cycle switch scaling failed\")",
    ),
    # Forward differences, falling factorials, and unipotent lifts
    (
        "eval_poly_horner",
        "        acc = c + x * acc",
        "        acc = c - x * acc",
    ),
    (
        "fwd_diff_alt_sign",
        "        sign = alt_sign(order - j)",
        "        sign = alt_sign(order - j + 1)",
    ),
    (
        "fall_pow_step",
        "        acc = acc * (n - j)",
        "        acc = acc * (n + j)",
    ),
    (
        "geom_sum_step",
        "        cur = cur * x",
        "        cur = cur + x",
    ),
    (
        "unipotent_lift_outer_exp",
        "    return 1 - pow_int(1 - pow_int(x, h), h)",
        "    return 1 - pow_int(1 - pow_int(x, h), h + 1)",
    ),
    # Cleared-denominator Lagrange interpolation and rank moments
    (
        "poly_mul_linear_sign",
        "    return poly_add([0] + cs, poly_scale(-root, cs))",
        "    return poly_add([0] + cs, poly_scale(root, cs))",
    ),
    (
        "lagrange_skip_target",
        "        if j != target_m:\n            cs = poly_mul_linear(cs, j)",
        "        if j == target_m:\n            cs = poly_mul_linear(cs, j)",
    ),
    (
        "rank_moment_index",
        "            acc = acc + pow_int(i, k)",
        "            acc = acc + pow_int(i + 1, k)",
    ),
    (
        "lagrange_denom_sign",
        "            denom = alt_sign(length - 1 - m) * fact(m) * fact(length - 1 - m)",
        "            denom = alt_sign(length - m) * fact(m) * fact(length - 1 - m)",
    ),
    # Presburger-census gauge
    (
        "presburger_key_shift",
        "    return cap + (a % mod)",
        "    return cap + ((a + 1) % mod)",
    ),
    (
        "presburger_alike_cap_logic",
        "    if a < cap or b < cap:\n        return a == b",
        "    if a < cap and b < cap:\n        return a == b",
    ),
    # Constructive gcd/lcm, Bezout, Nair beta, and factorial sieve
    (
        "nat_gcd_swap_mod",
        "        r = x % y",
        "        r = y % x",
    ),
    (
        "nat_egcd_sign",
        "    return (g, v1, u1 - v1 * q)",
        "    return (g, v1, u1 + v1 * q)",
    ),
    (
        "nat_lcm_factor",
        "    return (a // g) * b",
        "    return (a // g) * (b + 1)",
    ),
    (
        "beta_sum_sign",
        "        acc = acc + alt_sign(j) * binom(b, j) * (m_val // denom)",
        "        acc = acc + alt_sign(j + 1) * binom(b, j) * (m_val // denom)",
    ),
    (
        "sieve_range_lo",
        "    for q in range(e + 1, 2 * e + 2):",
        "    for q in range(e + 2, 2 * e + 2):",
    ),
]


def main() -> int:
    study_dir = Path(__file__).resolve().parent.parent
    verifier_path = study_dir.joinpath("python", "verify_order1_schmitt.py")
    cert_path = study_dir.joinpath("certificate.json")

    source = verifier_path.read_text(encoding="utf-8")
    golden = cert_path.read_bytes()

    modes: list[tuple[str, list[str]]] = [
        ("base", [sys.executable, "-I", "-B"]),
        ("optimized", [sys.executable, "-I", "-O", "-B"]),
        ("warnings", [sys.executable, "-I", "-B", "-W", "error"]),
    ]

    require(len(MUTATIONS) >= 35, "mutation suite must contain at least 35 mutants")

    total = len(MUTATIONS)
    killed_by_mode: dict[str, int] = {name: 0 for name, _ in modes}
    survivors: list[str] = []

    with tempfile.TemporaryDirectory() as tmpdir_str:
        tmpdir = Path(tmpdir_str)
        for idx, (mut_name, target, replacement) in enumerate(MUTATIONS):
            occurrences = source.count(target)
            require(
                occurrences == 1,
                f"mutant {mut_name}: expected 1 target occurrence, found {occurrences}",
            )
            mutated_src = source.replace(target, replacement, 1)
            require(mutated_src != source, f"mutant {mut_name}: replacement was a no-op")
            mut_script = tmpdir.joinpath(f"mut_{idx}_{mut_name}.py")
            mut_script.write_text(mutated_src, encoding="utf-8")

            for mode_name, cmd_prefix in modes:
                out_file = tmpdir.joinpath(f"out_{idx}_{mode_name}.json")
                if out_file.exists():
                    out_file.unlink()
                proc = subprocess.run(
                    cmd_prefix + [str(mut_script), "--out", str(out_file)],
                    capture_output=True,
                    check=False,
                    timeout=30,
                )
                killed = (proc.returncode != 0) or (not out_file.exists()) or (out_file.read_bytes() != golden)
                if killed:
                    killed_by_mode[mode_name] = killed_by_mode[mode_name] + 1
                else:
                    survivors.append(f"{mut_name}({mode_name})")

    summary = {
        "mutants_total": total,
        "killed_by_mode": killed_by_mode,
        "survivors": survivors,
        "all_killed": len(survivors) == 0,
    }
    sys.stdout.write(json.dumps(summary, sort_keys=True) + "\n")
    require(len(survivors) == 0, f"surviving mutants: {survivors}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
