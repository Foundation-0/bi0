# Sleep consolidation operators

Four finite operator families isolate what actually holds algebraically underneath synaptic downscaling, anti-Hebbian unlearning, nested phase gating, pulsatile clearance, and resolvent dreaming. Lean proves the exact integer identities for symbolic dimensions and parameters over pure `Init` with zero axioms. Python (`int`/`Fraction`) and strict ISO C11 independently evaluate bounded witnesses and reject 112 single-site operator mutations. The biological literature supplies the questions and structural hypotheses; it does not supply the linear-algebraic idealisations or any physiological calibration of the thresholds.

## Reproduce

From the repository root, run:

```bash
bash studies/sleep-consolidation-operators/check.sh
```

Requirements: Linux, Bash, Python 3.10+, GCC with AddressSanitizer and UndefinedBehaviorSanitizer, `util-linux` (`flock`), and Lean 4.36.0 (`lake` and `leanchecker`). No network downloads occur. Lean imports only `Init`, builds inside a temporary directory, serialises Lean invocations via `LEAN_BUILD_LOCK` (default `/tmp/lean_build.lock`), and removes build artefacts on exit.

Passing requires five stages: source hygiene; byte-identical regeneration of [certificate.json](certificate.json) across three isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`) and two ISO C11 builds (`-O3` and `-O1 -g -fsanitize=address,undefined`); a complete [theorem inventory](lean/VerifyAxioms.lean) where every public theorem prints empty axiom dependencies (`[]`); and fresh kernel replay via `leanchecker --fresh`. The [Lean proofs](lean/SleepConsolidation.lean) work pointwise on vectors and matrices using signed differences of naturals and explicit finite searches, avoiding `propext`, `Quot.sound`, and `Classical.choice`.

## 1. Protected-subspace downscaling

Decompose a weight vector as `w = t + u`, where `t·u = 0` and `Hu = 0` for a calibration curvature operator `H`. For integers `0 < a < b` representing contraction ratio `γ = a/b ∈ (0, 1)`, define the cleared-denominator downscaling operator `y = bt + au` and measure quadratic displacement from `bw`. Nullspace alignment forces the calibration loss `(y − bw)ᵀ H (y − bw)` to vanish identically for every integer `a, b`, while orthogonality separately gives the exact norm contraction

```
b² ‖w‖² − ‖y‖² = (b² − a²) ‖u‖².
```

Iterating `k` cycles replaces `(a, b)` by `(aᵏ, bᵏ)` with zero loss and strictly smaller untagged energy whenever `‖u‖² > 0`. By contrast, for symmetric `H`, uniform global shrinkage `w ↦ aw` incurs exact loss `(a − b)² tᵀ H t > 0` whenever `tᵀ H t > 0`. On any coordinate where `tᵢ = 0` and `uᵢ ≠ 0`, the magnitude contracts strictly (`|yᵢ| < b|wᵢ|`), though a large protected coordinate can still govern the global quantiser ceiling.

In the four-dimensional witness `H = diag(2, 3, 0, 0)`, `t = (2, −1, 0, 0)`, `u = (0, 0, 8, −5)` at `a/b = 3/4`, the cleared peak drops from `32` to `24`; protected, uniform, and missing-second-tag calibration losses are `0`, `11`, and `3`.

## 2. Anti-Hebbian unlearning and the overdose boundary

Work with full outer products, **including self-couplings**, and cleared-denominator field `R(x) = qW(x) − p(u·x)u` representing `W − (p/q) uuᵀ`. A strict bipolar fixed point requires `xᵢ R(x)ᵢ > 0` at every coordinate; zero is an exact tie. (These local-field conditions characterise fixed-point stability, not basin volume.)

An orthogonal unlearning target `u` (`u·v = 0`) leaves every stored pattern's field scaled by `q` and its Hopfield energy unchanged, while raising the target's own energy by `p‖u‖⁴/(2q)`. For a correlated bipolar eigenpattern `v` (`Wv = nv`) with positive overlap `c = u·v`, any aligned coordinate (`uᵢ = vᵢ`) has cleared margin `qn − pc`, giving the general exact critical threshold `p/q = n/c`. Both executable verifiers additionally probe a single-bit flip in dimension `n = 8` (`c = 6`) across the exact boundary `p/q = 8/6`.

For three mutually orthogonal bipolar memories `a, b, c` with `W = aaᵀ + bbᵀ + ccᵀ` and coordinatewise majority mixture `s = sgn(a + b + c)`, every overlap equals `n/2`, at least one coordinate carries a 2-to-1 split (`sᵢ(aᵢ + bᵢ + cᵢ) = 1`), and each memory aligns with `s` on at least one coordinate. Subtracting `ε ssᵀ` (`ε = p/q`) yields exact worst-coordinate margins:

| State | Cleared minimum margin | Exact first tie (`p/q`) |
|---|---:|---:|
| Spurious mixture `s` | `n(q − 2p)/2` | `1/2` |
| Each stored memory `a, b, c` | `n(2q − p)/2` | `2` |

The open interval `1/2 < p/q < 2` strictly destabilises the spurious mixture while keeping all three true memories strictly stable. At `p/q = 2` an aligned true-memory coordinate hits zero, and for `p/q > 2` excessive unlearning destroys all three stored patterns. Meanwhile, the Hopfield energy separation `E(s) − E(v)` rises linearly by `3pn²/(8q)` for all `p > 0` — even inside the overdose regime — showing that an increasing energy gap alone does not certify memory preservation.

## 3. Nested `1 : r : r²` phase gating and pulsatile clearance

Define three discrete square-wave clocks with periods `2r²` (slow oscillation), `2r` (spindle), and `2` (ripple). During the `UP` half of each slow cycle (`phase < r²`), slot `b ∈ {0, …, r−1}` gates the ripple over `br ≤ phase < (b+1)r`. Distinct slots have identically zero pointwise product for arbitrary signals and arbitrary finite horizons, giving zero weight-update crosstalk across disjoint consolidation windows. Over `K` complete slow cycles, the gated ripple Gram matrix is `Kr · Iᵣ`, whereas two updates sharing a slot collide with inner product `Kr`. When `r` is even, all three clocks and every gated burst also have exact zero DC mean and pairwise zero cross-correlation; odd `r` retains the non-zero residuals shown in the witness rows.

For wake increment `d > 0` and offline contraction ratio `ρ = p/q ∈ (0, 1)`, the post-sleep clearance recurrence `x_{k+1} = p(x_k + d)/q` has exact closed form

```
x_k = L + (p/q)^k (x_0 − L),     L = pd / (q − p).
```

Starting from `x_0 = 0`, the post-sleep load rises monotonically yet remains strictly below `L` for all `k`, and the pre-sleep peak stays strictly below `L + d = qd/(q − p)`. Setting `p = q` (zero clearance) produces linear drift `x_0 + kd`, which strictly exceeds `L` by step `k = p + 1` from zero and surpasses any finite bound.

## 4. Woodbury–Tikhonov spectral unification

In the resolvent dreaming model for a `p × n` pattern matrix `Ḡ`, the dreaming interaction matrix

```
G(t) = (1 + t) Ḡᵀ (I_p + (t/n) Ḡ Ḡᵀ)⁻¹ Ḡ
```

commutes through the push-through identity `Ḡ(n t_d I_n + t_n Ḡᵀ Ḡ) = (n t_d I_p + t_n Ḡ Ḡᵀ) Ḡ` (for rational depth `t = t_n/t_d > 0`) to equal the `n × n` Tikhonov-regularised operator

```
G(t) = (1 + t) (I_n + (t/n) G)⁻¹ G = (n(1 + t)/t) (G + a I_n)⁻¹ G,     G = Ḡᵀ Ḡ,   a = n/t.
```

On any eigenmode `Gv = λv` (`λ ≥ 0`), the exact cleared-rational spectral transfer is

```
φ_{t,n}(λ) = (1 + t) λ / (1 + (t/n) λ) = [n(t_d + t_n) λ] / [n t_d + t_n λ],
```

which unifies the REM whitening and NREM downscaling regimes inside one parameterised resolvent:

- **Fixed endpoints:** `φ_{t,n}(0) = 0` (nullspace clutter remains extinguished) and `φ_{t,n}(n) = n` (orthogonal stored modes are exact fixed points at every depth `t > 0`).
- **Exact distance contraction and three-regime monotonicity in `t`:** `φ_{t,n}(λ) − n = n(λ − n)/(n + tλ)`. Super-orthogonal correlated clusters (`λ > n`) contract monotonically down toward `n` as `t` increases (`a = n/t` decreases); sub-orthogonal modes (`0 < λ < n`) lift monotonically up toward `n`; and for any `0 < λ₁ < λ₂`, the spectral ratio compresses strictly (`φ(λ₂)/φ(λ₁) < λ₂/λ₁`).
- **Tikhonov–Schur ridge crossover (`a = n/t`):** The normalised ridge factor `R(λ, a) = λ/(λ + a)` satisfies `R ≥ k/(k+1)` in the deep-whitening regime `λ ≥ k a`, `R ≤ 1/(k+1)` in the heavy-damping contraction regime `k λ ≤ a`, and `R = 1/2` at the exact crossover `λ = a`.

On the correlated `2 × 4` witness `Ḡ = [[1, 1, 1, 1], [1, 1, 1, −1]]`, `G = Ḡᵀ Ḡ` has exact eigenvalues `λ₊ = 6`, `λ₋ = 2`, and `λ₀ = 0` (initial condition number `κ = 3`). Across depths `t ∈ {1/2, 1, 2, 4}` (`a ∈ {8, 4, 2, 1}`), the non-zero spectrum contracts monotonically toward `n = 4` and the condition number drops monotonically through `15/7 → 9/5 → 3/2 → 9/7`.

## Certificate layout and mutation suite

Every array in [certificate.json](certificate.json) uses a fixed integer column order; squared norms and margins use cleared denominators, while rational ratios are reduced fractions.

| Array | Columns in order |
|---|---|
| `shy` | `a`, `b`, `k`, protected loss, uniform loss, missing-tag loss, original squared norm, resulting squared norm, resulting peak |
| `rem` | `n`, `p`, `q`, orthogonal gain, true score, mixture score, minimum margins for memories `a, b, c` and mixture `s`, energy gap numerator and denominator |
| `pac` | `r`, cycles, ticks, three clock sums, slow–spindle / slow–ripple / spindle–ripple inner products, slot 0 energy, slots 0–1 inner product, slot 0 sum |
| `glymphatic` | `p`, `q`, `d`, initial load, `k`, post-sleep numerator, `qᵏ`, awake load |
| `dreaming` | `n`, `t_n`, `t_d`, `λ`, `dreamNum`, `dreamDen`, reduced `φ(λ)` numerator/denominator, reduced ridge `R(λ, a)` numerator/denominator, reduced condition number `κ(t)` numerator/denominator |

Both Python and C replace one operator expression per trial across 28 sites × 4 alternatives (`112/112` mutants killed). Timing stays outside the certificate; `--bench` measures four integer throughput kernels (SHY coordinate contraction, 8-coordinate REM update and stability, coupled PAC/glymphatic step, and Woodbury–Tikhonov spectral transfer).

## Prior work

- Synaptic homeostasis and tagging: Tononi & Cirelli ([2003](https://pubmed.ncbi.nlm.nih.gov/14638388/), [2014](https://pubmed.ncbi.nlm.nih.gov/24411729/)); [Frey & Morris 1997](https://pubmed.ncbi.nlm.nih.gov/9020359/); [Diering et al. 2017](https://pubmed.ncbi.nlm.nih.gov/28154077/).
- Anti-Hebbian unlearning, spin-glass attractors, and dreaming resolvents: [Hopfield, Feinstein & Palmer 1983](https://doi.org/10.1038/304158a0); [Crick & Mitchison 1983](https://doi.org/10.1038/304111a0); [Amit, Gutfreund & Sompolinsky 1985](https://doi.org/10.1103/PhysRevA.32.1007); [Stojnic 2026](https://arxiv.org/abs/2612.07754) (exact dreaming Hopfield resolvent `G(t)` and capacity analysis).
- Nested sleep oscillations and glymphatic clearance: [Rasch & Born 2013](https://pubmed.ncbi.nlm.nih.gov/23589831/); [Buzsáki 2015](https://pubmed.ncbi.nlm.nih.gov/26135716/); [Staresina et al. 2015](https://pubmed.ncbi.nlm.nih.gov/26389842/); [Xie et al. 2013](https://pubmed.ncbi.nlm.nih.gov/24136970/).
