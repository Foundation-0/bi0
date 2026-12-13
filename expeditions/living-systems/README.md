# Living systems: first biology tracks

**Status: Pilot, claimed 2026-12-13. Written by an AI agent. Not reviewed by a person.**

This folder opens biology research in Foundation-0 with four small studies
on public data and one set of machine-checked identities, and connects them
to work in the other repositories. It follows the Aletheia method: plans
committed before data, exact arithmetic, independent re-computation, and a
written record of what failed.

Nothing here is claimed as a discovery. A literature search was run for
every result on the assumption that it is already known
([`peer-web/PRIOR_ART.md`](peer-web/PRIOR_ART.md)); where the search found
the result, the source is named, and where it did not, the result is still
labelled "reproduced or routine" until a person who knows the field has
looked.

## What is in each study, and what came out

Words used for outcomes: **exact** means computed in whole numbers and
fractions with nothing estimated; **sampled** means it depends on random
draws with a fixed seed; **hit / miss / partial** score a prediction that
was written down before the data were analysed.

### 1. The genetic code as a combinatorial object (exact)

Data: the 27 translation tables published by NCBI (`gc.prt`), pinned by
hash. Script: [`probes/biology/genetic_code_structure.py`](probes/biology/genetic_code_structure.py).
Independent re-computation: [`verification/checks/check_001_genetic_code_cleanroom.py`](verification/checks/check_001_genetic_code_cleanroom.py)
(74 checks, written without sight of the first script; all agree).

| Question | Result |
|---|---|
| How much does a single-base change alter an amino acid's polar requirement, on average, in the standard code? | 136591/26300, about 5.19 (squared units). |
| Is that low compared with random codes? | Compared with 99,999 random reassignments of the 20 amino acids among the same codon blocks: 8 were as low or lower (sampled, p = 9/100000). Compared with all 190 exchanges of two amino acids: 28 lower the cost. |
| Does relabelling the four bases make a fair comparison? | No. All 82,944 relabellings (any permutation of bases at each position, any reordering of positions) give exactly the same cost when all single-base changes count equally. This family cannot tell codes apart. |
| Does the chemistry of the bases matter? | Yes. Of the three ways to pair the four bases, the chemical one (T with C, A with G) has the lowest mean change inside a pair at all three codon positions. |
| Do the natural variant codes reduce the cost? | 9 of 26 variant tables have lower cost than the standard code. Looking at the 19 separate reassignment events: against "any other amino acid" as the alternative, reassignments of sense codons look better than chance (p about 0.005). Against "an amino acid one base change away", they do not (p about 0.21). |
| Where do reassigned codons go? | In 16 of 19 events the new amino acid is already encoded by a neighbouring codon. A uniform draw would give about 6. Exact chance of 16 or more: about 4 in a million. |
| Is the codon process a process on amino acids? | No table is exactly lumpable. For the standard code the largest spread is 1/3. Eighteen of the 26 variants are closer to lumpable than the standard code. |

**The layer that was peeled.** The apparent finding "natural reassignments
improve robustness" holds only for reassigned sense codons and only against
a loose comparison (any other amino acid: p about 0.005 for the 9 sense
events, about 0.07 for all 19). Against the tighter comparison (an amino
acid one base change away) it is gone (p about 0.21 for sense events, 0.29
for all). What survives is simpler: reassigned codons take the meaning of a
neighbour.

A second, independent pass
([`check_004`](verification/checks/check_004_advocate_narrowing.py))
reproduced these numbers and put figures on how much the tighter test could
have seen. Three sense events leave at the tighter level because their new
amino acid is not a neighbour; the six that stay still show the loose-level
signal on their own, so the loss comes from tightening the comparison and
not from dropping events. For those six, the test needed a rank sum of 7 or
less, saw 11, and chance gives 15. It would certainly have detected a rule
of "always one of the two cheapest neighbours". Against a preference as
strong as the loose-level signal it had about an even chance. So a strong
preference for the cheapest neighbour is excluded, and a mild one is
neither shown nor excluded. Six variations that might have rescued the
claim were tried and are listed in that script; none that keeps the
one-step comparison reaches 1 in 20.

**Rumer's symmetry, counted.** Swapping T with G and C with A in the first
two positions exchanges the eight "four-fold" codon boxes with the other
eight. Exactly 8 of the 576 relabellings do this.
[`probes/biology/rumer_null.py`](probes/biology/rumer_null.py) counts all
12,870 ways to choose 8 boxes of 16:

- an exchanging relabelling exists for 6,246 of them (347/715, about 49%);
- the number 8 is the size of the symmetry group of the pattern, whenever
  an exchange exists at all;
- the real pattern is *nested* (after first base T or A only second base C
  gives a four-fold box; after C or G, second bases T, C and G do), and
  among the 1,020 nested patterns an exchange exists for 732 (61/85, about
  72%);
- an exchange using the same swap at both positions, as Rumer's does,
  exists for 744 of 12,870 (about 6%) and for 300 of 1,020 nested patterns
  (about 29%).

So the symmetry is real and exact. That *some* exchange exists is what most
nested half-filled patterns have, and every one whose row sizes are their
own complement. Rumer's particular form, the same swap at both positions,
is less common: 5 in 17 of the nested patterns, and 48 of the 72 patterns
with the real row sizes (1, 1, 3, 3). The strongest case for calling it
special is that only about 6% of *all* half-filled patterns have a same-swap
exchange; that figure is small because nestedness is rare (about 8%), not
because the exchange is. The second pass in `check_004` reproduced every
count by two methods.

Limits: polar requirement is one property among many; the values are the
1966 scale as tabulated by two later papers (the 1966 paper itself was not
read; a 1973 revision differs for three amino acids and was not run). NCBI
tables are a curated summary, not a census of organisms.

### 2. Two mammal trait tables compared, and metabolic scaling (preregistered)

Plan: [`preregistrations/PREREG-001-trait-tables.md`](preregistrations/PREREG-001-trait-tables.md),
committed before the data were analysed. Data: AnAge and PanTHERIA, pinned
by hash, not copied into this repository. Script:
[`probes/biology/trait_tables.py`](probes/biology/trait_tables.py).
Independent re-computation:
[`verification/checks/check_002_trait_tables_cleanroom.py`](verification/checks/check_002_trait_tables_cleanroom.py).

**Part A. Do the two tables agree?** 1,306 species are in both. Across six
traits, 5,509 pairs of values were compared.

| Prediction | Outcome |
|---|---|
| A1. Between 0.5% and 8% of body-mass pairs differ by more than a factor 2. | **Hit.** 10 of 1,253. |
| A2. At least 3 body-mass pairs differ by more than a factor 10 (unit mistakes). | **Miss.** None. No trait has a ten-fold disagreement. |
| A3. At least one pair differs by a unit-conversion factor. | Hit by the letter of the plan, and uninformative: see the notes file. |
| A4. PanTHERIA's longevity is at most AnAge's for most species. | **Hit.** 598 of 717. |

Two-fold disagreements are most common for longevity (42 of 717) and
weaning age (25 of 674). No suspected error has been sent to either
database; that would need a person's sign-off.

**Part B. Metabolic rate against body mass**, 422 mammals, split in two by
a hash of the species name before any analysis. The exponent was located
without logarithms, by counting for each pair of species which way a
comparison of whole-number powers falls. (This is the same estimate as the
Theil-Sen slope on logarithms; it is not a new estimator. What it buys is
exact arithmetic and a proof that units cannot matter.)

| Prediction | Outcome on the sealed half (198 species) |
|---|---|
| P-B1. The exponent is above 2/3, rejected at 1/80. | **Partial.** The direction is as predicted; p = 7/400, which does not reach 1/80. |
| P-B2. The exponent is below 3/4, rejected at 1/80. | **Hit.** p = 1/2000. |
| P-B3. The exponent lies in [0.68, 0.74]. | **Hit.** Between 0.69 and 0.70. |
| P-B4. Lifetime energy use per gram falls with body mass. | **Hit.** p = 3/2000, 164 species. |
| P-B5. The relation is curved (residuals higher at both ends). | **Hit.** p = 1/2000. |

Descriptive only, not a test: rodents 0.65 to 0.66, bats 0.75 to 0.76,
carnivores 0.77 to 0.78. The pooled exponent is not shared by the orders.

Limits: species are treated as independent and are not (relatives resemble
each other), so every p-value in Part B is too small by an unknown amount.
The independent re-computation found that the plan left a tie rule and the
permutation procedure unstated; one statistic moves by 1 and the P-B1
p-value is too close to the threshold for 1,999 permutations to settle. All
of this is in [`preregistrations/NOTES-AFTER-VERDICT.md`](preregistrations/NOTES-AFTER-VERDICT.md).

### 3. Nestedness of plant-animal networks (preregistered)

Plan: [`preregistrations/PREREG-002-mutualistic-webs.md`](preregistrations/PREREG-002-mutualistic-webs.md)
with one dated amendment made before any network statistic was computed.
Data: 149 plant-pollinator and plant-seed-disperser networks from the Web
of Life database (5 to 60 species on each side). Script:
[`probes/biology/mutualistic_webs.py`](probes/biology/mutualistic_webs.py).
Nestedness is NODF as an exact fraction; each network is compared with 999
random networks under two rules.

| Prediction | Outcome |
|---|---|
| W1. Keeping only the number of links: at least 60% of networks are more nested than chance. | **Hit.** 135 of 149. |
| W2. Keeping every species' number of partners: at most 15% are more nested than chance. | **Hit.** 6 of 149, about what chance alone gives. |
| W3. Keeping every species' number of partners: at most 15% are *less* nested than chance. | **Miss.** 26 of 149 (17%). |

Reading: nestedness in these networks is accounted for by how many
partners each species has, which is the known result. The miss says that,
given those numbers, some networks are less nested than chance.

An independent re-computation
([`check_003`](verification/checks/check_003_mutualistic_webs_cleanroom.py),
written from the plan without sight of the script) reproduced all 149
nestedness fractions exactly and scored the three predictions the same way.
Because W3 missed, it also tested whether the random networks themselves
could be at fault. They are not, as far as it could tell: three different
samplers, one of them exactly valid whatever the chain length, give between
25 and 29 networks across seeds, and every run scores a miss. On small
cases where all matrices can be listed, the sampler visits them uniformly.

The miss should still not be leaned on, for two reasons that have nothing
to do with the sampler. The margin is thin: a miss needs 23 networks, the
run found 26, and random noise moves the count by about 2. And networks
from one study are not independent: the 26 come from 13 studies, 16 of them
from three studies that each supply many networks, and the unplanned count
with one network per study is 10 of 64. It is recorded as open lead P1.

### 4. Identities checked by the Lean kernel

Folder [`lean/`](lean/), Lean 4.36.0, core library only, 23 theorems. No
theorem depends on anything beyond `propext` and `Quot.sound`.

| File | What is proved |
|---|---|
| `LifeIdentities.lean` | The Price equation for any finite population; that mean fitness cannot fall when the trait is fitness itself; the split of selection into within-group and between-group parts; that Michaelis-Menten, Holling type II and Beverton-Holt responses keep the cross-ratio of any four inputs, and that a Hill response with exponent 2 does not; three Hardy-Weinberg statements; that the comparison used in study 2 cannot depend on units. |
| `GeneticCode.lean` | For the standard code, by direct evaluation: 8 four-fold boxes; Rumer's exchange; exactly 8 of 576 relabellings perform it and exactly one uses the same swap twice; third-base T and C always agree; the codon walk is not lumpable (with the witness codons), and a control code that is. |

These are textbook statements. The contribution is that they are checked
by machine, with every division cleared so that only whole numbers appear.
`lean/check_lean_tables.py` confirms that the code table typed into the
Lean file is the NCBI one.

### 5. Connections to the other repositories

Three connections were executed against code in `continuum`, and the rest
are listed as leads or turned down, in
[`synthesis/CONVERGENCE.md`](synthesis/CONVERGENCE.md).

## How it was checked

| Check | Outcome |
|---|---|
| Each script re-run under three Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`) | Same output hash in all three, for every receipt. |
| Independent re-computation, written without sight of the analysis code | Four scripts in `verification/checks/` (genetic code, trait tables, networks, second pass on the two narrowing findings). All numbers reproduced except one statistic that depends on a tie rule the plan left open; reported as a disagreement, not hidden. |
| Plans committed before results | Git ancestry verified for both plans (`aletheia audit-check --prereg-check`). |
| Controls that must fail | Each independent script plants errors (a changed codon, masses multiplied by 1000, a shuffled table, a biased sampler) and confirms they are caught. |
| Deleting safety checks one at a time (`aletheia mutate`) | Done for `rumer_null.py` only: 15 of 15 deletions caught. Not done for the other scripts. |
| Lean | `lake build` from scratch; 23 theorems; none uses more than `propext` and `Quot.sound`; static audit clean. |
| Static audit and safety scan of the tracked files (`aletheia audit-check --lean-audit --safety-scan`) | Pass. |
| Headline numbers tied to receipt bytes (`aletheia research-verify`) | Pass, 10 of 10. |
| Expedition health (`aletheia diagnose`) | Healthy, no warnings. |
| Prior-art search | Done for every result; record in `peer-web/PRIOR_ART.md`. All results are labelled known or routine. |
| Review by a person | None. |

## What is not shown

- That any of this is new. Assume it is not.
- That variant genetic codes were selected for robustness.
- That mammals follow one scaling exponent, or that 2/3 is the right one.
- That real networks are anti-nested once degrees are fixed (lead P1).
- Anything about medicine, patients, or any single organism's biology.

Open questions are written out in
[`cartography/frontier_portals.md`](cartography/frontier_portals.md).

## Reproduce

From this folder, with Python 3 and nothing installed (run here on 3.13):

```bash
python3 -I -B probes/biology/fetch_sources.py          # downloads to data/ (git-ignored)
python3 -I -B probes/biology/fetch_sources.py \
  --wol=$(python3 -I -B probes/biology/mutualistic_webs.py --stage list)   # the networks
python3 -I -B probes/biology/fetch_sources.py --check  # every file against its pinned hash
for s in genetic_code_structure rumer_null trait_tables mutualistic_webs; do
  python3 -I -B probes/biology/$s.py --check probes/biology/${s}_receipt.json
done                                                   # mutualistic_webs takes several minutes
for c in verification/checks/check_00*.py; do python3 -I -B $c; done
python3 -I -B probes/convergence/bridges.py --check probes/convergence/bridges_receipt.json
                                                       # needs a continuum checkout next to bi0
python3 -I -B lean/check_lean_tables.py
(cd lean && lake build)                                # needs Lean 4.36.0
```

Every script also passes under `python3 -I -O -B` and `python3 -I -B -W error`
with the same output hash.

## Records

| File | What it is |
|---|---|
| `preregistrations/` | The two plans, and notes written after the verdicts. |
| `manifests/fetch_manifest.json` | Every downloaded file: address, date, size, SHA-256, terms of use. |
| `verification/RUN_LEDGER.jsonl` | Each verdict run, hash-chained. Entry 2 is a run that stopped on a parsing error before computing anything. |
| `verification/AUDIT_LOG.md` | One row per claim, with its verdict, including the fragile and failed ones. |
| `manifests/research_dag.v1.json` | Ten headline numbers tied byte for byte to the receipts; passes `aletheia research-verify`. |
| `peer-web/` | What already exists, in the literature and in sibling repositories. |

## Lines this work does not cross

No pathogen work. No patient or per-person data. Raw data files are not
committed. No message has been sent to any database maintainer.
