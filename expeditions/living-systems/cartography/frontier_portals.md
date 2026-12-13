# Open leads for the living-systems expedition

Written by an AI agent. Not reviewed by a person.

A lead here is a question that is written down sharply enough to be tested,
and that has **not** been tested yet. Nothing on this page is a result. The
results are in [`../README.md`](../README.md).

Each lead says, in this order:

- **Where it came from.** The observation or source that raised it.
- **In its own terms.** The question as the field itself would ask it.
- **The object.** What exactly would be computed, with no unit, base or
  labelling left to choose.
- **First check.** The smallest run that could show the idea is wrong.
- **Where it could connect.** A sibling repository that already has code or
  a proof for the same object, if there is one.

Two habits from the Aletheia method are applied to every lead before it is
allowed onto this page:

1. *Strip the labels.* A number that looks striking (8 boxes, exponent 0.70,
   3/4) is rewritten as a statement that does not depend on the way things
   were counted or measured. If no such statement exists, the lead is dropped.
2. *Repair before dismissing.* If a first version of an idea fails for a
   fixable reason, the strongest repaired version is written down and that
   one is tested.

---

## Leads raised by this expedition's own results

### P1. Fewer nested networks than chance, once degrees are fixed

- **Where it came from.** Prediction W3 of
  [PREREG-002](../preregistrations/PREREG-002-mutualistic-webs.md) missed.
  With row and column degrees held fixed, 26 of 149 networks were *less*
  nested than the random draws at the 1-in-20 level; the plan expected at
  most 15%. Six were more nested.
- **In its own terms.** Given who has how many partners, do real
  plant-animal networks overlap less than chance would arrange?
- **The object.** Per network, the rank of the observed NODF among
  fixed-degree draws. Per study (not per network), one such rank.
- **Why it is not yet a result.** Many of the 26 come from a few studies
  that contribute several networks each (same site, different years or
  plots), so the networks are not independent. The unplanned one-per-study
  count is 10 of 64, which is weaker. The plan did not fix the study as the
  unit, so this cannot be rescued after the fact.
- **First check.** A new plan, written before any new run: one network per
  study chosen by a fixed rule, a second independent sampler for the
  fixed-degree draws, and the miss above stated as the prediction.
- **Where it could connect.** `aletheia/evidence/` S102 (fruit-fly
  connectome) uses degree-preserving nulls on a very different graph.
  Same tool, not the same object.

### P2. The scaling exponent is not one number

- **Where it came from.** The pooled bracket for mammals is about 0.70, but
  the descriptive brackets by order are 0.65 to 0.66 (rodents), 0.75 to
  0.76 (bats) and 0.77 to 0.78 (carnivores).
- **In its own terms.** Does metabolic rate scale with body mass in the same
  way inside each mammal order?
- **The object.** For each order, the exponent at which the sign-count
  statistic of PREREG-001 changes sign. It needs no logarithm and no unit
  (proved: `scaling_comparison_unit_free` in
  [`../lean/LifeIdentities.lean`](../lean/LifeIdentities.lean)).
- **Why it is not yet a result.** The by-order numbers were labelled
  descriptive in the plan. Species are also not independent data points:
  close relatives resemble each other, and the permutation test in the plan
  ignores that. A phylogeny has to enter before a difference between orders
  can be claimed.
- **First check.** A new plan with the orders and the comparison fixed in
  advance, on a table that was not used here, and with permutations done
  inside clades.
- **Where it could connect.** `aletheia/evidence/` S64 compares Kleiber's
  law with processor power scaling; the sign-count bracket could be run on
  their table. Same tool.

### P3. Is any natural genetic code exactly a chain on amino acids?

- **Where it came from.** No NCBI table is exactly lumpable; 18 of the 26
  variant tables are closer than the standard code.
- **In its own terms.** If mutations hit codons, when can the resulting
  process be described on amino acids alone, with no memory of the codon?
- **The object.** The smallest Kemeny-Snell defect over all ways of giving
  64 codons the same block sizes as the standard code. This is a question
  about equitable partitions of the graph H(3,4).
- **First check.** Enumerate equitable partitions of H(3,4) with 21 blocks.
  If none has the standard block sizes, exact lumpability is impossible for
  any code of that shape, and the standard code's distance from the best
  possible becomes the meaningful number.
- **Where it could connect.** `continuum` has the defect function (used in
  link L1) and `math0/studies/physics-positivity-lumpability` has Lean
  theorems (`p11_lumpability_commutation_telescope`) bounding the error of a
  chain that is only nearly lumpable. Applying that bound here would be a
  new instance, not yet run.

### P4. A cross-ratio test for saturating kinetics on real measurements

- **Where it came from.** Michaelis-Menten, Holling type II and
  Beverton-Holt are Moebius maps, so four inputs and their four outputs have
  the same cross-ratio whatever the parameters are (proved:
  `cross_ratio_invariant`).
- **In its own terms.** Can one tell from four measurements, without fitting
  anything, that an enzyme or a predator does *not* follow the simple
  saturating law?
- **The object.** Output cross-ratio minus input cross-ratio. Zero for any
  Moebius response, non-zero for a Hill response with exponent 2 (proved:
  `hill2_breaks_cross_ratio`).
- **Why it is not yet a result.** Real measurements have error. The test
  needs a stated error model and a plan before it touches data.
- **First check.** Known-answer calibration on simulated data with realistic
  noise; then one public kinetics data set chosen in advance.
- **Where it could connect.** `continuum/expedition-synthesis` uses the same
  invariant for a compartment map (link L3).

---

## Leads that start in a sibling repository

### P5. Tree-likeness of evolutionary distances

- **In its own terms.** Distances between species come from a tree exactly
  when every four of them pass the four-point condition.
- **The object.** For each four species, the gap between the two largest of
  the three pairwise sums. Integer if distances are counts of differing
  sites.
- **First check.** A small public alignment of mitochondrial genes for a few
  dozen mammals; report the distribution of the gap and compare with
  shuffled columns.
- **Where it could connect.** `continuum`'s `tropical_quotient_sheaf_bridge.py`
  (`peel_quotient_tower`): tree metrics are tropical objects. Not run.

### P6. Stability of ecological communities with exact certificates

- **In its own terms.** Is a community with these interactions stable?
- **The object.** Sign-definiteness of a rational interaction matrix,
  certified without floating point.
- **Limit to state up front.** The Web of Life files record who interacts
  with whom, not how strongly. Any stability claim would rest on assumed
  strengths and would have to say so.
- **Where it could connect.** `continuum/studies/exact-bareiss-diagdom-psd`.

### P7. Blood vessels and other branching transport

- **In its own terms.** Do vessel radii at a branching follow Murray's cube
  law, an area-preserving square law, or neither, and at what vessel size
  does it change?
- **The object.** The exponent x for which parent radius to the x equals the
  sum of child radii to the x, per branching.
- **First check.** A public morphometry table with radii of parent and child
  vessels. None has been fetched.
- **Where it could connect.**
  `math0/studies/track-s33-leonardo-codices-exact-operators`
  (`generalized_branching_exponent`), `math0/packages/series-parallel-resistance-lean`,
  and `aletheia/evidence/` S112.

### P8. The pulmonary circuit as a network

- **In its own terms.** Ibn al-Nafis argued in the 13th century that blood
  cannot pass through the wall between the heart's ventricles and must go
  through the lungs.
- **The object.** A resistor network with and without a septal edge;
  `bayt-al-hikma/heritage-exact-operators` already has a Lean statement
  (`nafis_septal_wall_rerouting_firewall`).
- **What would be new here.** Putting measured adult and foetal circulation
  values through the same network (the foetal heart does have a shunt).
- **Rule that applies.** Any number taken from a historical text passes the
  `hist0ria` gate for transmitted numbers first.

### P9. Historical observations as data

Listed in `hist0ria` as leads; none has been opened here.

- Al-Razi's controlled comparison and Ibn Sina's seven rules for testing
  drugs, read as early trial design (`hist0ria/atlas/operators.md`).
- The Kyoto cherry-blossom dates, a flowering record more than a thousand
  years long (`hist0ria/atlas/records.md`, routed there to `ground0` for
  its climate reading; the flowering itself is biology). The first hazard
  is the calendar conversion.
- D'Arcy Thompson's coordinate transformations between related forms
  (tagged `bi0` in `hist0ria/excavations/other-houses/REPORT.md`).

One more is proposed here and is not in `hist0ria` yet: Mendel's pea counts
and Fisher's later remark that they fit their ratios too well.

Each needs the source read in its own terms before any number is used.

### P10. Which reactions must be cut to stop a pathway

- **Where it came from.** `math0/studies/stream-generalised-si-audit101r2`
  routes catalogue row GSI-R-0014 (metabolic minimal cut sets) to `bi0`.
- **The object.** Minimal cut sets of a reaction network as the minimal
  transversals of its elementary modes, a duality that can be certified
  exactly.
- **Line this hub does not cross.** Only textbook core models of
  non-pathogenic organisms. No work aimed at a pathogen's metabolism.

---

## Leads considered and dropped

- **"8 of 576".** The count of relabellings that perform Rumer's exchange
  looked like a striking number. It is the size of the symmetry group of the
  four-fold pattern, and an exchange exists for about half of all possible
  patterns. See the Rumer section of the README. Kept as a worked example of
  a number that dissolves under label-stripping.
- **Base relabelling as a null for code robustness.** All 82,944
  relabellings give exactly the same cost when all single-base changes
  count equally. The family cannot tell codes apart and was replaced.
- **"Natural variant codes are more robust than chance."** True against a
  loose null (any amino acid), gone against a tighter one (neighbouring
  amino acids only). See the README.
