# Comparative sleep operators

Five finite algebraic families isolate the structural trade-offs separating sleep architectures across phylogeny — smooth variational synaptic homeostasis, block-alternating unihemispheric consolidation, cadence and duty-cycle optimisation alongside local-versus-global resolvent coupling, hysteretic threshold switching alongside bond-Laplacian leverage conservation, and the active-replay necessity barrier illustrated by torpor. The cleared-integer identities, conditional optimality results, dwell bounds, Foster conservation, and three-regime barrier inequalities are formalised in pure `Init` Lean 4.36.0 (`140` public theorems, zero Mathlib, empty axiom sets `[]`, replayed by `leanchecker --fresh`); general rational solution existence, the uniform-routing probability model, and derivation of inverse symmetry from matrix invertibility remain outside the formal statements. Independent exact-arithmetic verifiers in Python (`int`/`Fraction`, no floats, no bare assertions) and strict ISO C11 (`-O3` and AddressSanitizer/UndefinedBehaviorSanitizer) regenerate byte-identical [certificate.json](certificate.json) and reject `100` distinct single-site operator and guard mutations across `20` categories. Comparative biology supplies the mechanisms and caveats; the proofs establish exact finite-dimensional algebraic consequences within each idealised operator class rather than physiological parameter calibrations.

## Reproduce

From the repository root, run:

```bash
bash studies/comparative-sleep-operators/check.sh
```

Requirements: Linux, Bash, Python 3.10+, GCC with AddressSanitizer and UndefinedBehaviorSanitizer, `util-linux` (`flock`), and Lean 4.36.0 (`lake` and `leanchecker`). No network access is used. Lean imports only `Init`, builds inside a temporary directory, serialises Lean invocations through `LEAN_BUILD_LOCK` (default `/tmp/lean_build.lock`), and removes temporary artefacts on exit.

Passing verifies five stages: source hygiene; byte-identical regeneration of [certificate.json](certificate.json) across three isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`) and two ISO C11 builds (`-O3` and `-O1 -g -fsanitize=address,undefined`); `100/100` killed single-site mutants; exhaustive axiom auditing in [VerifyAxioms.lean](lean/VerifyAxioms.lean) where every public theorem in [ComparativeSleep.lean](lean/ComparativeSleep.lean) reports empty dependency sets (`[]`); and fresh kernel replay via `leanchecker --fresh ComparativeSleep`.

## 1. Variational optimality of smooth Woodbury–Tikhonov consolidation

For a symmetric positive semidefinite waking curvature matrix `H`, regularisation strength `a = aₙ/a_d > 0`, and shrinkage target `γ = gₙ/g_d`, consider the quadratic synaptic-homeostasis functional

```
L(W') = tr((W' − W) H (W' − W)ᵀ) + a ‖W' − γW‖_F².
```

Because `H` is symmetric PSD and `a > 0`, any solution `W_WT` to the cleared normal equation `g_d W_WT (a_d H + aₙ I) = W (a_d g_d H + aₙ gₙ I)` — corresponding to `W_WT(a, γ) = W (H + γ a I)(H + a I)⁻¹` — makes the cross-term vanish identically and yields exact square completion for every perturbation `D = W' − W_WT`:

```
L(W') − L(W_WT) = tr(D (H + a I) Dᵀ) = tr(D H Dᵀ) + a ‖D‖_F².
```

Strict positivity of the ridge term alone forces `L(W') > L(W_WT)` whenever `D ≠ 0`, so `W_WT` is the unique global minimiser even when `H` is merely PSD rather than strictly positive definite and for arbitrary signed `γ`. Over the rationals, existence of a rational solution is treated separately from optimality via explicit cleared normal-equation witnesses; on a single curvature eigenmode `λ ≥ 0`, the transfer factor `F_WT(λ) = (λ + γa)/(λ + a)` satisfies the exact AM–GM distortion ceiling

```
λ (1 − F_WT(λ))² = (1 − γ)² a² λ / (λ + a)²  ≤  (1 − γ)² a / 4,
```

with exact residual `(1 − γ)² a (λ − a)² / (4 (λ + a)²)` and strict equality if and only if `λ = a` (for `γ ≠ 1`, whereas `γ = 1` collapses every mode to zero distortion). This places smooth resolvent-style consolidation (cf. Stojnic 2026) directly as an exact quadratic proximal minimiser.

On the nonscalar witness `H = [[2, 1], [1, 2]]`, `W = [[2, 1], [−1, 4]]`, `a = 3/2`, `γ = 1/3`, the unique minimiser is `W_WT = (1/15)[[22, 13], [−5, 40]]`. Perturbing by `D = [[1, −1], [0, 1]]` (`Q_H(D) = 4`, `‖D‖_F² = 3`) raises the cleared objective from `672/5` to `1437/5`, matching the exact quadratic excess `153`; three independent scalar eigenmode probes `λ ∈ {0, 3/2, 3}` (the displayed `2 × 2` Hessian itself has eigenvalues `1` and `3`, whereas `0` and `3/2` test the nullspace and the ceiling optimum `λ = a`) give distortions `{0, 1/6, 4/27}` against the ceiling `1/6`, attaining exact zero residual at `λ = 3/2 = a`.

## 2. Unihemispheric slow-wave sleep and sparse co-activation

Partitioning a coupled system into two blocks `H = [[A, B], [Bᵀ, C]] ≻ 0` models unihemispheric slow-wave sleep (`USWS`), where one hemisphere consolidates while the complementary block remains active. Whenever `A z = −d B y` with `d > 0`, the full block quadratic form collapses to the cleared Schur complement

```
Q_H(z, d y) = d² yᵀ C y + d zᵀ B y = d² yᵀ (C − Bᵀ A⁻¹ B) y > 0   (y ≠ 0),
```

proving strict positivity of `S = C − Bᵀ A⁻¹ B` for arbitrary finite block dimensions `n_A, n_B`. In the scalar-block case (`a > 0`, `ac − b² > 0`), exact block-alternating Gauss–Seidel consolidation `x_{j+1} = −(b/a) y_j`, `y_{j+1} = −(b/c) x_{j+1}` contracts by `ρ_USWS = b²/(ac) < 1`:

```
y_m = ρ_USWS^m y_0,     x_{m+1} = −(b/a) ρ_USWS^m y_0,
Q_j − Q_{j+1} = a (x_j − x_{j+1})² + c (y_j − y_{j+1})²,
Q_{j+1} = ρ_USWS² Q_j   (j ≥ 1).
```

The first-cycle energy ratio `Q_1 / Q_0` generally differs from `ρ_USWS²` unless `(x_0, y_0)` already lies on the completed-sweep manifold `c y_0 = −b x_0`, a distinction verified directly on `H = [[2, −1], [−1, 3]]` from `(2, 6)` (`Q_0 = 92`, `Q_1 = 15`, `Q_2 = 5/12`, where `Q_2/Q_1 = 1/36 = ρ²` while `Q_1/Q_0 = 15/92 ≠ 1/36`). The formalisation derives `(a c)^m y_m = (b²)^m y_0` and `a (a c)^m x_{m+1} = −b (b²)^m y_0` for arbitrary rational alternating Gauss–Seidel trajectories (in cleared integer form) rather than only closed-form sequences. Diagonal ridge damping `α > 0` reduces the contraction factor by `b² α (a + c + α) / (ac(a + α)(c + α))`, which is strictly positive precisely when `b ≠ 0` and `α > 0`. Constructive Bernoulli induction `(p + n + 1) pⁿ ≤ q^{n+1}` for `0 ≤ p < q` gives explicit eventual geometric convergence `K p^m < q^m` for every `m ≥ K p + 1` (hence `ρ_USWS^m < 1/K` whenever `K > 0`) without real limits or choice axioms. On the `4 × 4` block witness `A = [[3, 1], [1, 3]]`, `B = [[1, 1], [−1, 1]]`, `C = diag(3, 2)`, the exact Schur complement is `diag(2, 3/2)` and the block iteration matrix `J = A⁻¹ B C⁻¹ Bᵀ = (1/24)[[7, −1], [−1, 7]]` has exact eigenpairs `(1, −1) ↦ (1/3)(1, −1)` and `(1, 1) ↦ (1/4)(1, 1)`, certifying spectral radius `ρ(J) = 1/3 < 1`.

A separate counting bound applies to sparse Mixture-of-Experts routing: under uniform top-`k` selection out of `E` experts (`2 ≤ k ≤ E`), the pairwise co-activation probability for any fixed pair of experts `(i, j)` is

```
P(k, E) = C(k, 2) / C(E, 2) = k(k − 1) / (E(E − 1)),
```

strictly increasing in `k` (for `k < E`) and strictly decreasing in `E`. For `k = 8`, `P(8, 256) = 7/8160 < 0.00086` and `P(8, 128) = 7/2032 < 0.00345`. That bounds the per-token pairwise co-activation frequency for each fixed expert pair — it does **not** by itself make the expected cross-expert Hessian sparse (every off-diagonal pair still has positive co-activation probability under uniform routing) nor bound entry magnitudes without separate assumptions on conditional curvature, and it does **not** imply that two large disjoint macro-halves rarely co-activate on the same token (for two halves of `128` experts under uniform top-`8` routing, both halves are hit simultaneously with probability `1 − 2 C(128, 8) / C(256, 8) ≈ 99.30%`). Coarse block decoupling therefore requires structured routing beyond bare uniform top-`k` selection.

## 3. Microsleep cadence, duty cycle, and local-versus-global resolvents

Three exact identities govern scheduling granularity and decentralised versus centralised consolidation:

- **Microsleep cadence.** For `α, β, T > 0`, the cycle cost `J(T) = α T + β / T` satisfies the unconditional square-free AM–GM identity `(α T² + β)² − 4 α β T² = (α T² − β)² ≥ 0`. Conditional on a rational stationary point `T_*` satisfying `α T_*² = β`, the rational excess is exact: `J(T) − J(T_*) = (α / T)(T − T_*)² > 0` for `T ≠ T_*` (witness: `α = 2`, `β = 18`, `T_* = 3`, `J(3) = 12`, `J(2) = 13`, cleared residual `100`).
- **Compute-constrained duty cycle.** With waking drift budget `u = w d > 0`, consolidation throughput `c > 0`, and downtime cost `κ > 0`, the objective `J(η) = u(1 − η)/(cη) + κη` on `η ∈ (0, 1]` shifts by `−u/c` to the same unconditional AM–GM structure: `(cη J(η) + uη)² − 4 c κ u η² = (c κ η² − u)²`. Conditional on a rational stationary point `η_*` satisfying `c κ η_*² = u` in the interior regime `u < cκ`, the exact excess is `(κ/η)(η − η_*)² > 0` for `η ≠ η_*`; throughout the saturated regime `u ≥ cκ`, the boundary `η_* = 1` is uniquely optimal with exact strict excess `cη(J(η) − J(1)) = (1 − η)(u − cκη) > 0` for every `0 < η < 1`. Formal theorems verify that `η_* = min(1, √(u/(cκ)))` decreases strictly in `κ` across both the interior branch and the saturated-to-interior transition while the optimal cost `J(η_*)` increases strictly in `κ` within the interior, across the transition, and along the saturated plateau (`J(1) = κ`) (witnesses: `u ∈ {3, 12, 15}` at `c = 3, κ = 4`).
- **Local-versus-global resolvent gap.** Writing `U = H_blk + aI` (local layer-block curvature) and `V = U + H_off` (full coupled curvature) with two-sided scaled inverse certificates `UR = RU = d₁ I` and `VS = SV = d₂ I` (`d₁, d₂ > 0`), the exact resolvent difference and WT operator gap are

```
d₂ R − d₁ S = R H_off S,     F_blk − F_tot = −(1 − γ) a (R H_off S)/(d₁ d₂),
```

and the commutator identity `[H_blk, H_off] R S = U V [R, S]` establishes the exact equivalence `[R, S] = 0 ⇔ [H_blk, H_off] = 0`. Nonzero off-block coupling (`H_off ≠ 0`) forces a nonzero local-versus-global resolvent gap whenever `γ ≠ 1`, even when `[H_blk, H_off] = 0` (verified by a commuting `2 × 2` control), while noncommutation introduces order-dependent mixing between local and global consolidation steps (verified on explicit `2 × 2` and `4 × 4` noncommuting witnesses, where `[R, S]_AB = [[−65, 80], [65, 80]]` mirrors `[H_blk, H_off]_AB = [[−1, 2], [1, 2]]`).

## 4. Hysteretic Schmitt switching and bond-Laplacian leverage

- **Drosophila `dFB`-motivated hysteretic switch.** Motivated by bistable dorsal fan-shaped body (`dFB`) homeostat gating (Pimentel et al., *Nature* 2016) and network-specific slow-wave sleep-drive synchronisation in *Drosophila* (Raccuglia et al., *Current Biology* 2019), define a dual-threshold Schmitt switch (`0 < θ_low < θ_high`) that enters sleep at `s_t ≥ θ_high`, exits at `s_t ≤ θ_low`, and latches its state inside the dead band `(θ_low, θ_high)`. Two exact properties separate it from a single-threshold trigger: (i) **zero-waste** — any waking trace staying strictly below `θ_high` produces `0` sleep triggers and `0` flips; (ii) **sharp minimum dwell** — under per-step decay bound `s_t − s_{t+1} ≤ Δ_max` (`Δ_max > 0`), once sleep is entered the switch cannot exit in fewer than `K = ⌈(θ_high − θ_low)/Δ_max⌉` steps (characterised without floats by `(K − 1) Δ_max < θ_high − θ_low ≤ K Δ_max`), with an identical awake refractory bound under upward step bound `s_{t+1} − s_t ≤ Δ_max` and exact attainment on the clamped linear ramp. On an alternating sequence `θ_high, θ_high − 1, …` of length `N`, a single threshold chatters on every step (`N` flips), whereas any Schmitt trigger with `θ_low < θ_high − 1` latches once (`1` flip for all `N ≥ 1`). Both `θ_high − θ_low = 5, Δ_max = 2` (`K = 3`) and the exact-divisibility control `θ_high − θ_low = 6, Δ_max = 2` (`K = 3`) are verified.
- **Cnidarian-scale bond-Laplacian Foster leverage (prior art).** For a conductance-weighted incidence matrix `B ∈ ℤ^{m × r}`, nonnegative diagonal conductances `K = diag(k)`, reduced Laplacian `L = Bᵀ K B`, and two-sided scaled inverse `LR = RL = d I_r` with nonzero scale `d ≠ 0`, `B` has trivial kernel (`B v = 0 ⇒ v = 0`, formally proved in Lean, establishing full column rank `r = rank(B)`), and the weighted edge projector `P = K B R Bᵀ` satisfies `P² = d P` and exact Foster conservation `tr(P) = d r`, so the individual bond leverages `f_b = P_{bb}/d` sum identically to `r = rank(B)`. The cleared bond-Laplacian sensitivity matrix `L^c_{ij} = d δ_{ij} P_{ii} − P_{ij} P_{ji}` (preserving the generally asymmetric product `P_{ij} P_{ji}` rather than `P_{ij}²`) is symmetric, has zero row sums, nonpositive off-diagonals (`Z`-matrix), and exact quadratic energy

```
2 xᵀ L^c x = ∑_{i, j} P_{ij} P_{ji} (x_i − x_j)² ≥ 0.
```

The physical projection, dominance conservation, and bond-Laplacian sensitivity law are established prior art from Elmeligy, Pashine & Schwarz (2026), *Why do continual physical learners need sleep?* (`arXiv:2611.22070`, equations (7) and (9)); here we provide a constructive zero-axiom Lean formalisation and exact integer certificates on a `5`-edge weighted diamond graph (`k = (2, 3, 1, 2, 4)`, `d = 88`, `f = (46, 60, 36, 62, 60)/88`, `∑ f_b = 3`, sensitivity row 0 `(1932, −1176, −72, −36, −648)`) plus a conductance-`5` bridge control (`f = 1`, sensitivity `0`).

## 5. Torpor anti-example and the active-replay necessity barrier

Comparing three parameterisations inside the Woodbury–Tikhonov family `W_WT(a, γ)` isolates why metabolic shutdown alone cannot perform selective synaptic clearance. Given symmetric PSD `H_true`, a nonzero nullspace drift vector `u` (`H_true u = 0`), a positive waking eigenmode `t` (`H_true t = λ t`, `λ > 0`, `t ≠ 0`), and solutions to the respective cleared WT normal equations (`a > 0`, `0 ≤ γ < 1`), every regime action below is derived directly from `WtNormalEq` and the spectral hypotheses rather than assumed:

1. **Passive freeze (`γ = 1`, arbitrary PSD `H`).** `W` and `u` solve their own normal equations, so by uniqueness `W_pass = W` and `u_pass = u` across arbitrarily many iterations: waking distortion is `0`, yet untagged nullspace drift energy `‖u‖² − ‖u_pass‖² = 0` experiences strictly zero clearance.
2. **Unprobed blind shrinkage (`H = 0`, `0 ≤ γ < 1`).** Without curvature information, the normal equation collapses to uniform scaling `W_blind = γ W` and `t_blind = γ t`, inflicting exact waking-subspace distortion `(1 − γ)² Q_{H_true}(t) > 0` on every positive waking eigenmode `t` and `(1 − γ)² Q_{H_true}(W) > 0` for any weight matrix `W` with positive waking curvature energy `Q_{H_true}(W) > 0`.
3. **Active covariance projection (`H = H_true`, `0 ≤ γ < 1`).** Uniqueness of the normal equation derives `u_act = γ u` on the nullspace (`H_true u = 0`) and `t_act = ((λ + γ a)/(λ + a)) t` on the positive eigenmode (`H_true t = λ t`). Consequently, nullspace energy strictly contracts by `(1 − γ²) ‖u‖² > 0`, while waking distortion on `t` drops strictly below blind shrinkage (`Q_{H_true}(t_act − t) < Q_{H_true}(t_blind − t)`) by the exact eigenmode gap

```
‖t‖² (1 − γ)² λ² (λ + 2a) / (λ + a)² > 0.
```

On the nonscalar witness `H_true = [[1, 1], [1, 1]]`, `t = (1, 1)` (`λ = 2`, `‖t‖² = 2`, `Q(t) = 4`), `u = (2, −2)` (`‖u‖² = 8`), `w = t + u = (3, −1)` at `a = 3/2, γ = 1/3`, passive freeze leaves `‖u‖² = 8` untouched, blind shrinkage incurs waking distortion `16/9`, and active covariance projection attains transfer `5/7` on `t`, waking distortion `16/49` (unit-mode gap `320/441`, scaled by `‖t‖² = 2` to vector gap `640/441`), and nullspace drop `64/9` (with `2`-row matrix analogue `Q(W) = 20 > 0`, distortion `80/9` versus `80/49`).

Two boundaries keep this result honest. Algebraically, the theorem establishes necessity within this three-regime WT comparison class; it does not rule out non-WT selective operators supplied with external covariance information. Biologically, mammalian torpor is not a static weight freeze: while Daan, Barnes & Strijkstra (1991) and Trachsel, Edgar & Heller (1991) documented high slow-wave activity immediately upon arousal from torpor, Larkin & Heller (1999) showed that this post-hibernation slow-wave activity does not behave as simple homeostatic sleep debt under post-arousal sleep deprivation, questioning a purely homeostatic interpretation. With that physiological caveat noted, the theorem applies strictly to the idealised WT operator class rather than asserting that biological torpor is a literal static freeze.

## 6. Verification inventory and kernel rates

| Artefact | Scope | Verified result |
|---|---|---|
| [ComparativeSleep.lean](lean/ComparativeSleep.lean) | Pure `Init`, Sections 1–5 | `140` public theorems, `AXIOMS=[]`, `leanchecker --fresh` exit `0` |
| [verify_comparative_sleep.py](python/verify_comparative_sleep.py) | Exact `int`/`Fraction`, 3x `-I` | Byte-identical [certificate.json](certificate.json), `100/100` mutants killed |
| [comparative_sleep_cert.c](src/comparative_sleep_cert.c) | Strict ISO C11 (`-O3` & ASan/UBSan) | Byte-identical [certificate.json](certificate.json), `0` sanitizer findings |

Single-core computational kernel rates measured via `--bench` (`gcc -O3 -std=c11`, host-dependent and excluded from `certificate.json`; individual kernels vary inputs across iterations to defeat hoisting while `full_cert_100mut` measures optimized end-to-end certificate throughput, where constant mutation checks may fold under `-O3`): `wt_normal_2x2` `5.02 Mops/s`, `usws_block_schur_4x4` `114.14 Mops/s`, `resolvent_comm_4x4` `2.51 Mops/s`, `schmitt_osc_8step` `204.37 Mops/s`, `bond_diamond_5x3` `2.10 Mops/s`, and `full_cert_100mut` `14.17 kcert/s`.

## References

- Elmeligy, N., Pashine, N., & Schwarz, J. M. (2026). *Why do continual physical learners need sleep?* [`arXiv:2611.22070`](https://arxiv.org/abs/2611.22070) (established prior art for physical bond-Laplacian dominance conservation and sensitivity).
- Stojnic, M. (2026). [`arXiv:2612.07754`](https://arxiv.org/abs/2612.07754) (exact dreaming Hopfield resolvent and capacity analysis).
- Pimentel, D., Donlea, J. M., Talbot, C. B., Song, S. M., Thurston, A. J. F., & Miesenböck, G. (2016). Operation of a homeostatic sleep switch. *Nature*, 536(7616), 333–337.
- Raccuglia, D., Huang, S., Ender, A., Heim, M.-M., Laber, D., Suárez-Grimalt, R., Liotta, A., Sigrist, S. J., Geiger, J. R. P., & Owald, D. (2019). Network-specific synchronization of electrical slow-wave oscillations regulates sleep drive in *Drosophila*. *Current Biology*, 29(21), 3611–3621.e3.
- Daan, S., Barnes, B. M., & Strijkstra, A. M. (1991). Warming up for sleep? Ground squirrels sleep during arousals from hibernation. *Neuroscience Letters*, 128(2), 265–268.
- Trachsel, L., Edgar, D. M., & Heller, H. C. (1991). Are ground squirrels sleep deprived during hibernation? *American Journal of Physiology*, 260(6 Pt 2), R1123–R1129.
- Larkin, J. E., & Heller, H. C. (1999). Sleep after arousal from hibernation is not homeostatically regulated. *American Journal of Physiology*, 276(2), R522–R529.
