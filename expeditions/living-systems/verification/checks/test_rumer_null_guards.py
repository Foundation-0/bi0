#!/usr/bin/env python3
"""Does every safety check in rumer_null.py actually fire?

For each `require(...)` in the script, this test arranges an input for which
the check must raise, and fails if it does not. It is the test command for
`aletheia mutate`, which deletes the checks one at a time and expects this
test to notice.

    python3 -I -B verification/checks/test_rumer_null_guards.py probes/biology/rumer_null.py

Standard library only. Written by an AI agent.
"""
from __future__ import annotations

import hashlib
import importlib.util
import io
import contextlib
import json
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def load(path: Path):
    spec = importlib.util.spec_from_file_location("target_rumer_null", str(path))
    module = importlib.util.module_from_spec(spec)
    sys.modules["target_rumer_null"] = module
    spec.loader.exec_module(module)
    return module


def must_raise(label: str, fn, failures: list) -> None:
    try:
        fn()
    except Exception as exc:                       # the script's own CheckFailed
        if type(exc).__name__ == "CheckFailed":
            print("PASS guard fires:", label)
            return
        failures.append(f"{label}: raised {type(exc).__name__}, not CheckFailed")
        return
    failures.append(f"{label}: no error raised")


def main(argv: list[str]) -> int:
    target = Path(argv[0]).resolve() if argv else ROOT / "probes" / "biology" / "rumer_null.py"
    t = load(target)
    failures: list[str] = []
    real_gc = (ROOT / "data" / "gc.prt")
    receipt = ROOT / "probes" / "biology" / "rumer_null_receipt.json"

    # 0. the helper itself
    must_raise("require(False)", lambda: t.require(False, "x"), failures)
    t.require(True, "x")

    with tempfile.TemporaryDirectory() as tmp:
        tmpdir = Path(tmp)
        # 1. a data file that is not the pinned one
        bad = tmpdir / "bad.prt"
        bad.write_bytes(real_gc.read_bytes() + b"\n")
        keep_path, keep_sha = t.GC_PATH, t.GC_SHA256
        t.GC_PATH = bad
        must_raise("data file hash", t.standard_rows, failures)
        # 2. right hash, but no table 1 inside
        empty = tmpdir / "empty.prt"
        empty.write_bytes(b"no tables here\n")
        t.GC_PATH = empty
        t.GC_SHA256 = hashlib.sha256(empty.read_bytes()).hexdigest()
        must_raise("table 1 missing", t.standard_rows, failures)
        t.GC_PATH, t.GC_SHA256 = keep_path, keep_sha

        # 3. a "standard code" with seven four-fold boxes
        keep_rows = t.standard_rows
        t.standard_rows = lambda: (2, 11, 2, 3)
        must_raise("eight four-fold boxes", t.build, failures)
        t.standard_rows = keep_rows

        # 4. exchange count that is neither 0 nor the stabiliser size
        keep_analyse = t.analyse
        t.analyse = lambda rows: {"exchange": 3, "stabiliser": 8, "same_both": []}
        keep_slow = t.analyse_slow
        t.analyse_slow = lambda rows: (3, 8, 0)
        must_raise("exchange is 0 or stabiliser size", t.build, failures)
        t.analyse, t.analyse_slow = keep_analyse, keep_slow

        # 5. slow count disagrees on sampled choices (but not on the standard code)
        std = keep_rows()

        def slow_wrong_elsewhere(rows):
            return keep_slow(rows) if rows == std else (-1, -1, -1)

        t.analyse_slow = slow_wrong_elsewhere
        must_raise("fast equals slow on sampled choices", t.build, failures)

        # 6. slow count disagrees on the standard code only
        def slow_wrong_on_std(rows):
            return (-1, -1, -1) if rows == std else keep_slow(rows)

        t.analyse_slow = slow_wrong_on_std
        must_raise("fast equals slow on the standard code", t.build, failures)
        t.analyse_slow = keep_slow

        # 7. an enumeration that misses a choice
        class ShortItertools:
            permutations = staticmethod(t.itertools.permutations)

            @staticmethod
            def product(*args, **kwargs):
                first = True
                for item in keep_itertools.product(*args, **kwargs):
                    if first and sum(bin(r).count("1") for r in item) == 8:
                        first = False
                        continue
                    yield item

        keep_itertools = t.itertools
        t.itertools = ShortItertools
        must_raise("all 12,870 choices enumerated", t.build, failures)
        t.itertools = keep_itertools

        # 8. a receipt that does not match
        wrong = tmpdir / "wrong.json"
        stored = json.loads(receipt.read_text(encoding="utf-8"))
        stored["payload_sha256"] = "0" * 64
        wrong.write_text(json.dumps(stored), encoding="utf-8")
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            code = t.main(["--check", str(wrong)])
        if code == 2 and "FAIL" in buf.getvalue():
            print("PASS guard fires: receipt mismatch")
        else:
            failures.append("receipt mismatch: not reported")

    # 9. and the real thing still passes
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        code = t.main(["--check", str(receipt)])
    if code == 0 and "PASS" in buf.getvalue():
        print("PASS real receipt replays")
    else:
        failures.append("real receipt does not replay")

    for f in failures:
        print("FAIL", f)
    return 2 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
