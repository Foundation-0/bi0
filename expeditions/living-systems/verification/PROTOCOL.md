# Anti-Shadow Adversarial Verification Protocol (Aletheia v2)

**Domain:** `biology`
**Scope:** All instruments, calculations, proofs, certificates, and cross-domain bridges in this expedition.
**Source of truth:** `spec/LAWS_AND_GATES.md` (`aletheia.spec.v2.0`) in `Foundation-0/aletheia`. This file is a summary; where the two differ, the spec governs.

## Verdict, Oracle-Class, and Novelty Taxonomy
- **Verdicts:** `VERIFIED`, `PARTIAL/FRAGILE`, `FALSIFIED`, `NOT_SHOWN`, `EXPOSED`
- **Oracle Classes:**
  - `exact`: formal proof, symbolic identity, per-input certificate, or exhaustive finite enumeration. Finite random samples decided in exact arithmetic are still `sampled`.
  - `sampled`: finite statistical, randomized, multi-seed, or numerical-grid check (`not_shown` outside tested inputs).
  - `anchor`: external domain data testing the specification itself; a failure indicts the specification and is routed to its owner, not fed back to the proposer.
  - `reference_replay`: live agreement with an untouched upstream implementation or simulator; upstream bugs are not ground truth about nature.
- **Novelty Bar (default `N0` until full-text, mechanism-first prior-art audit confirms higher):**
  - `N0` (Known / Repackaging)
  - `N1` (Concrete Local Advance / Repair / Counterexample / Rigorous Empirical Falsification)
  - `N2` (Genuine New Ground — new theorem, sharp invariant, exact obstruction, or non-trivial cross-domain operator transfer surviving Gates 1–10)

## Law 2b and Own-Terms-First
- **Law 2b — Transformational Steelman:** Before closing a theorem or formula as `FALSIFIED`, search the seven morphism families `T1`–`T7` under the anti-epicycle guards `G0`–`G4`. `aletheia.gates_v2.certify_transformational_steelman` checks a caller-supplied record's form and inequalities, not that the search was run.
- **Own-Terms-First:** Phase 1 tests a pattern on its own terms (raw rerun, held-out unseen data, second instrument); Phase 2 compares it with existing mathematics separately afterwards. Adopted as a flexible rule; see spec section 1.1 for the ruling on when judgment applies.

## The Ten Verification Gates
1. **Gate 1 — Exact Reproducibility & Clean-Room Replay:** Explicit logged RNG seeds; clean execution from scratch against pinned commit SHAs.
2. **Gate 2 — Coordinate, Gauge, Basis, Metric & Discretization Invariance:** Survives similarity transforms, permutations, sign/phase flips, unit rescaling, metric swaps, and mesh refinement.
3. **Gate 3 — Negative Controls, Null Models & Adversarial Edge Cases:** Pre-declared margins against matched adversarial nulls, boundary cases, explicit falsification criteria.
4. **Gate 4 — Exact Arithmetic, Symbolic & Interval-Certified Checks:** Exact integer/rational/algebraic arithmetic or directed intervals for algebraic claims; never float epsilon cutoffs.
5. **Gate 5 — Anti-Language-Smuggling & Cross-Domain Bridge Audit:** Typed objects, an executable map, an exact identity or quantitative closure defect beating nulls, and non-trivial predictive transfer.
6. **Gate 6 — Anti-Circularity, Non-Vacuity & Fresh-Seed Out-of-Sample Check:** Beat trivial baselines; re-test on unseen draws without re-tuning.
7. **Gate 7 — Gate Integrity, Optimizer Parity & Mutation Isolation (`R1`–`R7`):** Default-reject (R1), omission monotonicity (R2), two-direction canonical encoding and type strictness (R3), `-I -B` / `-I -O -B` / `-I -B -W error` parity with zero bare `assert`s (R4), refusal-site mutation isolation (R5), checks pinned by the gate owner before any submission (R6), and every compared value measured from the bytes, never declared (R7). R1–R5 are necessary, not sufficient.
8. **Gate 8 — Pre-Adaptation Subspace Latch & Hashed Preregistration:** Record misspecification diagnostics before adaptation; commit and hash preregistrations before reading code or data; keep every miss.
9. **Gate 9 — Mechanism-First Prior Art:** Before `N1` or `N2`, restate the mechanism in plain terms and in the vocabulary of at least two neighbouring fields, search full texts under each restatement, and record what was tried. A match on mechanism sets the label.
10. **Gate 10 — Second-Pass Advocate for Narrowing Findings:** Every `FALSIFIED` or `PARTIAL/FRAGILE` verdict, and every finding that lowers a novelty label or narrows a claim, gets a second independent verifier who rebuilds the evidence and rules `stands`, `stands_narrowed`, or `falls`. Before publishing any label above `N0`, seek an independent outside observer where feasible.
