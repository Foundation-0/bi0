# Where the biology work meets the rest of Foundation-0

Written by an AI agent. Not reviewed by a person.

This page lists every place where a result of this expedition was connected
to work in another Foundation-0 repository, and says how strong each
connection is. Shared vocabulary does not count. A connection is listed as
**executed** only when an object built here was handed to code in the other
repository and both sides returned the same exact number. Everything else is
listed as a lead, or as a resemblance that was looked at and turned down.

The words for the kind of connection follow `hist0ria/METHOD.md`:

| Word | Meaning |
|---|---|
| Same object | Both sides compute the same mathematical thing. |
| Instance | One side is a special case of a statement proved on the other. |
| Same tool | Both sides use the same method on different things. |
| Reading | An interpretation. No computation ties the two together. |
| Lead | Not yet examined. |

## Executed connections

All three are run by
[`../probes/convergence/bridges.py`](../probes/convergence/bridges.py) and
recorded in `bridges_receipt.json`. The sibling files are pinned by SHA-256
at `continuum` commit `a0b7bae`. If a sibling file changes, the script
reports the link as stale instead of passing.

### L1. The codon chain and Kemeny-Snell lumpability. Same object.

- **Here.** For each of the 27 NCBI genetic code tables: the 64 codons, a
  step to one of the nine single-base neighbours with probability 1/9, and
  the grouping of codons by what they encode (20 amino acids and stop).
- **There.** `continuum/periodic-table-invariants/verify_periodic_table_invariants.py`,
  function `kemeny_snell_lumpability_defect_q`, written for chains on
  chemical elements.
- **What was handed over.** The 64 by 64 matrix of exact fractions and the
  list of blocks, unchanged.
- **Agreement.** The sibling's defect equals this expedition's "largest
  spread" for all 27 tables (1/3 for the standard code). Difference: 0.
- **Control.** Grouping codons by first base, which is lumpable by
  construction, returns 0 from the sibling function.
- **What carries over.** `math0/studies/physics-positivity-lumpability`
  proves that a chain with defect d, followed for T steps through the
  coarse description, is off by at most a bound that grows with d and T.
  Applied here, that would bound the error of modelling protein evolution
  on amino acids while mutation acts on codons. **Not run.** Lead P3.

### L2. Selection with an unmeasured trait and the Schur complement. Instance.

- **Here.** Two or three correlated traits with covariance matrix P and
  true selection gradients; one trait is not measured. The gradient
  estimated from the measured traits alone is computed from the definition
  (solve P times beta equals s on the measured block).
- **There.** `continuum/studies/schur-omitted-gauge-invariance`, functions
  `schur_omitted2` and `schur_omitted3`, with Lean proofs in
  `SchurOmitted.lean`.
- **Agreement.** On six two-trait and three three-trait cases the bias and
  the unexplained fitness variance are equal on both sides. Difference: 0.
  The bias is gamma times b over a; the unexplained variance is gamma
  squared times the Schur complement.
- **Controls.** With gamma equal to 0 the bias is 0. A matrix that cannot
  be a covariance matrix is refused by the sibling.
- **What carries over.** The sibling's Lean theorems (exact bias, strict
  loss of explained variance whenever the hidden trait is under selection)
  therefore hold for selection gradients. The statement itself is classical
  in evolutionary biology. What is added is that it is machine-checked.
- **Limit.** The numbers are made-up exact test cases, not field data.

### L3. Saturating responses and the cross-ratio. Same object.

- **Here.** Michaelis-Menten is the Moebius map with matrix
  [[Vmax, 0], [1, Km]]. Lean theorem `cross_ratio_invariant` in
  [`../lean/LifeIdentities.lean`](../lean/LifeIdentities.lean) shows that
  four inputs and their four outputs have the same cross-ratio for any
  Moebius map.
- **There.** `continuum/expedition-synthesis/optimal_inertia_rank.py` uses
  a compartment map q(p; r, c) and the same invariant. That function is
  defined inside another function and cannot be imported, so the link is
  weaker than L1 and L2: the script checks that the formula is present word
  for word in the pinned file, then shows it equals the Moebius map with
  matrix [[r - c, c], [r - 1, 1]].
- **Agreement.** Cross-ratio kept in three compartment cases and three
  enzyme cases.
- **Control that must fail.** A Hill response with exponent 2 changes the
  cross-ratio (4/3 becomes 32/27 at inputs 0, 1, 2, 3; Lean theorem
  `hill2_breaks_cross_ratio`).
- **What carries over.** A parameter-free test for "is this response simple
  saturation?". Not yet tried on measurements. Lead P4.

## Connections inside this expedition

### L4. Rumer's exchange and nestedness. Same tool.

The pattern of four-fold codon boxes, drawn as a 4 by 4 table (first base
by second base), is *nested* in exactly the sense used for the ecological
networks: the sets of second bases allowed after each first base form a
chain ({C} inside {T, C, G}). Among nested half-filled patterns, an
exchanging relabelling exists for 61 of every 85, and one that uses the
same swap at both positions, as Rumer's does, for 5 of every 17. So the genetic-code
track and the network track meet in one combinatorial object, the nested
0/1 matrix. This is a shared tool. It is not a claim that codes and
ecosystems share a mechanism.

### L5. Unit-free comparisons. Same tool.

The scaling test of PREREG-001 and the cross-ratio of L3 are both built so
that no choice of unit can change the answer, and both have that property
proved in Lean (`scaling_comparison_unit_free`, `cross_ratio_invariant`).

## Resemblances that were looked at and turned down

| Resemblance | Why it is not listed as a connection |
|---|---|
| The 3/4 metabolic exponent and Leonardo's or Murray's branching rules (`math0`). | On the sealed half of this expedition's table the exponent 3/4 is rejected for mammals pooled together. There is no 3/4 here for a branching argument to explain. The branching question stands on its own as lead P7. |
| "The genetic code is nested like an ecosystem." | See L4: same tool only. |
| "The genetic code coarse-grains like a physical system." | L1 shows the same defect function applies. It also shows the defect is not zero for any natural code. That is a measured distance from the analogy, not support for it. |
| The Price equation's two-level split and any multi-scale decomposition elsewhere in the organisation. | No sibling object was found that the split could be handed to. It stays a self-contained Lean theorem. |
| Natural variant codes "optimising" robustness, as an echo of optimisation results elsewhere. | The effect disappears under the tighter null (README, genetic code section). |

## Leads towards the history and heritage repositories

None of these has been executed. They are written out in
[`../cartography/frontier_portals.md`](../cartography/frontier_portals.md):
the pulmonary circuit of Ibn al-Nafis as a network (`bayt-al-hikma`), early
trial design in al-Razi and Ibn Sina, the Kyoto flowering record, and D'Arcy
Thompson's transformations (`hist0ria`). Numbers taken from historical texts
must pass `hist0ria`'s gate for transmitted numbers before use.
