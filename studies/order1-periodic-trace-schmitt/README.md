# Order-1 periodic-trace Schmitt-PAC equivalence, unipotent corners, and factorial sieves

This study formalises finite-state hysteresis guards (Schmitt triggers with integer thresholds and dwell locks) alongside the exact integer algebra that governs polynomial-degree forward differences, cleared-denominator Lagrange rank moments, Presburger-census quotients, and Nair's elementary factorial sieve. Lean 4.36.0 proves all 83 public theorems over pure `Init` with empty axiom dependencies (`[]`), avoiding `propext`, `Quot.sound`, `Classical.choice`, and `native_decide`. Independent exact-integer Python and strict ISO C11 verifiers reproduce [certificate.json](certificate.json) byte-for-byte, and a single-site source mutation suite kills all 35 injected defects across three isolated Python execution modes.

The decidable equivalence theorem proved here applies strictly to order-1 finite-state hysteresis transducers without arbitrary lookback; equivalence for general order-2 polyregular word functions is a distinct, undecidable problem and is not claimed to reduce to this fragment. Likewise, the executable certificates verify concrete integer grids, whereas the Lean proofs establish the universal theorems over arbitrary integer thresholds, dwell counts, polynomial degrees, and moduli.

## Reproduce

From the repository root, run:

```bash
bash studies/order1-periodic-trace-schmitt/check.sh
```

Requirements: Linux, Bash, Python 3.10+, GCC with AddressSanitizer and UndefinedBehaviorSanitizer, `util-linux` (`flock`), and Lean 4.36.0 (`lake` and `leanchecker`). No network access occurs. Lean imports only `Init`, compiles inside a temporary directory, serialises builds through `LEAN_BUILD_LOCK` (default `/tmp/lean_build.lock`), and removes temporary artefacts on exit.

Passing requires six stages: static source hygiene (banning floating-point literals, bare assertions, true-division and exponentiation operators in Python, floating-point or 128-bit integer types in C11, and unverified declarations in Lean); byte-identical regeneration of [certificate.json](certificate.json) across three isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`) together with 35/35 killed single-site source mutations; strict ISO C11 `-O3` byte parity; strict ISO C11 `-O1 -g -fsanitize=address,undefined` byte parity; complete Lean theorem coverage in [VerifyAxioms.lean](lean/VerifyAxioms.lean) (`[]` axioms on all 83 public theorems), README symbol verification, and fresh kernel replay via `leanchecker --fresh Order1Schmitt`; and `sha256sum --check SHA256SUMS`.

## 1. Schmitt-PAC hysteresis automata and bounded order-1 equivalence

A Schmitt-PAC guard has integer parameters `(thetaLow, thetaHigh, dwell)` satisfying `thetaLow < thetaHigh` and `dwell >= 1`. Its state `(mode, cooldown)` tracks a Boolean alarm flag and a non-negative dwell lock counter starting from `(false, 0)`. While `cooldown > 0`, the guard holds `mode` and decrements `cooldown` regardless of the incoming quantized hazard sample `x`. Once unlocked (`cooldown = 0`), it switches from `false` to `true` when `x >= thetaHigh`, or from `true` to `false` when `x <= thetaLow`, reloading `cooldown = dwell - 1` on each transition. Samples strictly inside the deadband `(thetaLow, thetaHigh)` leave an unlocked state unchanged.

An order-1 trace view (`Order1View`) exposes the stream length `len`, the active-position predicate `live`, the position value `label`, and the strict position order `less`, with no predecessor relation. Because `Order1View.ofList` determines the underlying stream (`order1View_ext`), two streams sharing the same length and active labels induce identical output traces and switch counts (`schmitt_order1_view_equiv`). From the dwell lock follow exact operational guarantees:

- **Dwell safety and chatter bound:** Any two distinct switching indices `t1 < t2` satisfy `t1 + dwell <= t2` (`schmitt_dwell_safety`), and over any stream of length `T` the transition count satisfies `traceSwitches p w <= (T + dwell - 1) / dwell` (`schmitt_chatter_bound`). An explicit alternating witness achieves equality (`schmitt_chatter_tight`), showing the bound is sharp for every valid parameter triple and horizon.
- **State minimisation dichotomy and synchronisation:** Every reachable state satisfies `cooldown < dwell` (`schmitt_run_cooldown_lt`), and all `2 * dwell` states are reachable from `(false, 0)` within at most `2 * dwell` steps (`schmitt_all_states_reachable`). Constant words of length `2 * dwell - 1` at `thetaLow` or `thetaHigh` synchronise every reachable state to `(false, 0)` or `(true, 0)` (`schmitt_sync_low_word`, `schmitt_sync_high_word`). When `thetaHigh = thetaLow + 1` and `dwell = 1`, the automaton collapses to a 1-state stateless threshold comparator (`schmitt_stateless_collapse`); in every other valid regime, all `2 * dwell` reachable states are pairwise Myhill-Nerode distinguishable (`schmitt_myhill_nerode_minimal`).
- **Decidable equivalence via bounded witnesses:** Two valid guards `p1` and `p2` produce identical output traces on all finite integer streams if and only if their parameter triples are equal (`schmitt_equiv_iff_params_eq`), and if and only if they agree on the six-word suite `canonicalWitnesses p1 p2` (`schmitt_order1_equiv_iff_witnesses`, `schmitt_order1_equiv_decidable`). Each word in `canonicalWitnesses p1 p2` has length at most `max(p1.dwell, p2.dwell) + 1`, while whenever `p1 != p2` the constructive selector `findSeparator p1 p2` picks a single separating witness from that suite of length at most `min(p1.dwell, p2.dwell) + 1` (`schmitt_separator_sound`, `schmitt_separator_complete`).
- **Periodic traces and deadband quotients:** Repeating a cycle block `u` that returns state `s` to `s` yields periodic outputs and linear transition counts `k * schmittSwitches p s u` (`schmitt_periodic_state_invariant`, `schmitt_periodic_outputs`, `schmitt_periodic_switches_linear`). On the canonical cycle of length `2 * dwell`, each repetition emits exactly two transitions (`schmitt_canonical_cycle_exact`). Any run whose samples lie strictly inside the open deadband preserves `mode` and triggers zero switches from every state (`schmitt_deadband_trace_invariant`), and whenever `s.cooldown < dwell` and `w.length >= dwell` it drains `cooldown` to `0` (`schmitt_deadband_run_quotient`).

## 2. Forward-difference vanishing and unipotent-corner lifts

For any integer sequence `f : Nat -> Int`, the iterated forward difference `(Delta^k f)(n)` satisfies the exact binomial expansion `sum_{j=0}^k (-1)^(k-j) C(k, j) f(n + j)` (`fwdDiffIter_binomial`). On falling factorials and integer polynomials of degree strictly less than `k`, `(Delta^k f)` vanishes identically (`fwdDiffIter_fallPow_vanish`, `fwdDiffIter_pow_vanish`, `fwdDiffIter_poly_vanish`), while at degree `d` it recovers the exact leading factorial `d!` (`fwdDiffIter_pow_self`). Whenever `(Delta^K f)` vanishes everywhere, the Newton-Gregory series truncates at order `K` (`unipotent_corner_truncation`), recovering `f(n)` for every `n` from the `K` initial corner differences at `n = 0`.

The Hensel unipotent-idempotent lift `u_h(x) = 1 - (1 - x^h)^h` satisfies the exact integer amplification identity

```
u_h(x) * (1 - u_h(x)) = (x * (1 - x))^h * geomSum(1 - x^h, h) * (geomSum(x, h))^h
```

(`unipotent_lift_idempotent_amp`). Consequently, whenever `m` divides `x * (1 - x)` with `h >= 1`, `u_h(x)` remains congruent to `x` modulo `m` while its idempotency defect `u_h(x) * (1 - u_h(x))` becomes divisible by `m^h` (`unipotent_lift_mod_idempotent`).

## 3. Cleared-denominator Lagrange interpolation and trace rank moments

For a trace length `L` and target position `m < L`, the integer polynomial `lagrangeBasisNum L m x = prod_{j < L, j != m} (x - j)` evaluates to `(-1)^(L - 1 - m) * m! * (L - 1 - m)!` at `x = m` and to `0` at every other index `j < L` (`lagrange_cleared_indicator`). Scaling any target function `f` by `(L - 1)!` yields an exact integer Lagrange interpolation formula requiring no rational division (`lagrange_factorial_interpolation`).

For any Boolean alarm trace `bs` of length `L`, define the `k`-th exact integer rank moment `rankMoment k bs = sum_{i < L, bs[i] = true} i^k`. Evaluating any polynomial `cs` summed over active indices reduces linearly to those moments (`polyTraceSum_eq_moment_linear`). Taking `cs = lagrangeCoeffs L m` recovers each individual bit `bs[m]` without division (`rankMoment_recovers_trace_bit`), so two traces of equal length have identical outputs at every step if and only if their first `L` integer rank moments agree (`schmitt_moment_determines_trace`, `schmitt_trace_eq_iff_moments`).

## 4. Presburger-census gauges and periodic switch transfer

Given a threshold cap `cap` and positive modulus `mod`, two natural numbers `a` and `b` are `(cap, mod)`-Presburger-alike when they either coincide below `cap` or both lie at least at `cap` with identical remainders modulo `mod`. The map `presburgerKey cap mod a` collapses `Nat` onto `{0, ..., cap + mod - 1}` (`presburgerKey_lt`) and gives an exact bijection between the equivalence relation and key equality (`presburgerAlike_iff_key_eq`). The relation is a congruence under addition, constant scaling, and divisor coarsening (`presburgerAlike_add`, `presburgerAlike_mul_const`, `presburgerAlike_coarsen`), transferring directly to repetition counts of periodic Schmitt-PAC switch totals (`schmitt_periodic_presburger_switches`).

## 5. Constructive gcd/lcm, Bezout, and Nair's factorial sieve

Working strictly over fuel-bounded structural recursion on `Nat` and `Int` yields `[]`-axiom proofs of Euclidean divisibility (`natGcd_dvd_both`), Bezout's linear combination (`natGcd_bezout`), and the universal property of `natLcm` (`natLcm_universal`). Comparing all binomial coefficients against the central entry gives `4^e <= (2e + 1) * C(2e, e)` (`central_binom_scaled_lower`) and the exact factorial inequality `4^e * (e!)^2 <= (2e + 1)!` (`factorial_sieve_lower_bound`).

Let `M = lcmRange (e + 1) (2e + 1)`. By induction on the cleared-denominator alternating Beta sum `betaSum a b M`, the integer product `((a + b + 1) * C(a + b, a)) * betaSum a b M` equals `M` whenever every integer from `a + 1` to `a + b + 1` divides `M` (`nair_beta_cleared_identity`). Setting `a = b = e` proves `(2e + 1) * C(2e, e) | lcmRange (e + 1) (2e + 1)` (`nair_lcm_divisible_by_central`) and hence `4^e <= lcmRange (e + 1) (2e + 1) = lcmRange 1 (2e + 1)` (`nair_lcm_ge_four_pow`, `lcmRange_half_eq_full`). As an immediate constructive corollary, for any distinct natural numbers `x != y` with `|x - y| < 4^e`, the finite scan `findSieveModulus e x y` is guaranteed to return a modulus `q` with `e + 1 <= q <= 2e + 1` separating `x mod q != y mod q` (`factorial_sieve_separating_modulus`).

## Layout

| Path | Role |
|---|---|
| [lean/Order1Schmitt.lean](lean/Order1Schmitt.lean) | Pure-`Init` Lean 4.36.0 formalisation (83 public theorems, `[]` axioms) |
| [lean/VerifyAxioms.lean](lean/VerifyAxioms.lean) | Complete `#print axioms` audit across all 83 public theorems |
| [python/verify_order1_schmitt.py](python/verify_order1_schmitt.py) | Exact-integer Python oracle emitting `certificate.json` |
| [python/test_mutations.py](python/test_mutations.py) | 35 single-site source mutations checked across `-I -B`, `-I -O -B`, and `-I -B -W error` |
| [src/order1_schmitt_cert.c](src/order1_schmitt_cert.c) | Strict ISO C11 oracle matching `certificate.json` byte-for-byte |
| [certificate.json](certificate.json) | Canonical triple-oracle exact integer certificate |
| [check.sh](check.sh) | End-to-end six-stage verification script |
| [SHA256SUMS](SHA256SUMS) | SHA-256 manifest of study files |
