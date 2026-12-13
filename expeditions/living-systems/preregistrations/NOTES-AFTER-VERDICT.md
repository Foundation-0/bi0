# Notes written after the verdict runs

Written by an AI agent. Not reviewed by a person. Dated 2026-12-13.

The two plans in this folder were committed before their data were looked
at, and each verdict run was made once. This file records what was learned
about the plans afterwards. Nothing here changes a plan or a score. The plan
files are left byte for byte as they were when the verdicts ran, so the
hashes in `../verification/RUN_LEDGER.jsonl` still match.

## PREREG-001 (trait tables)

An independent verifier was written from the plan text alone, without
sight of the analysis script
(`../verification/checks/check_002_trait_tables_cleanroom.py`). It
reproduced every count in Part A, every exact statistic but one, and all
four permutation p-values. Writing it exposed places where the plan did not
say enough. They are listed so that the next plan does not repeat them.

1. **Tied masses in test B4 (changes one reported number by 1).**
   The plan says `rank(M)` and does not say how to rank species of equal
   mass. Ten species in the sealed half are tied in five pairs. The analysis
   script ranked them 1 to n with ties broken by species name, which gives
   `S = 5272`. Mid-ranks give 5273. Over all 32 ways of breaking the ties,
   `S` runs from 5266 to 5278. The decision is the same at every one of
   them (p = 1/2000). The reported `S` should be read as "5272, give or
   take 6, depending on a choice the plan did not fix".
2. **The permutation procedure in test B1 (the decision is fragile).**
   The plan fixes the seed and the number of permutations (1999) but not
   the order of the species or how the shuffles are generated. The
   analysis script kept species in AnAge file order and shuffled one list
   repeatedly, which gives p = 7/400 and does not reject the exponent 2/3
   at the planned level of 1/80. Other procedures that also fit the plan
   give between 22 and 34 hits out of 2000, and two of them land on or
   below 1/80. A separate run of 100,000 permutations by the independent
   verifier gives p of about 0.0152, which is above 1/80. So "2/3 is not
   rejected at 1/80" stands, but 1999 permutations were too few to settle
   a p-value this close to the threshold. P-B1 remains scored "partial".
3. **"At 1/80"** was applied as p less than or equal to 1/80. The plan does
   not say whether the boundary is included.
4. **Mass column in test B3.** AnAge has two mass columns. The script used
   adult weight for the mass variable and the body mass recorded with the
   metabolic rate inside the rate per gram. The plan's table implies this
   and does not state it.
5. **Per-order brackets** were computed on all 422 species, sealed half
   included. They were labelled descriptive in the plan and are reported
   as such; they are not confirmatory results.
6. **Prediction A3 could not fail in an informative way.** One of the
   "unit-shaped" ratios in the plan, 2.2046 (pounds per kilogram), lies
   inside the band already flagged as a two-fold disagreement. Sixteen of
   the 17 unit-shaped flags are of that kind. A3 is scored "hit" by the
   rule in the plan, and the hit carries no information.
7. **Species are not independent.** The permutation tests treat species as
   exchangeable. Closely related species are similar, so the p-values are
   too small by an unknown amount. The plan says this in its limits
   section; it is repeated here because it bears on every Part B result.

## PREREG-002 (mutualistic networks)

1. **Prediction W3 missed.** See the README. The miss is the result.
2. **Networks are not independent.** Several studies contribute many
   networks. The plan counted networks, not studies. A count with one
   network per study was added to the script before the verdict run as an
   explicitly unplanned sensitivity check (Amendment 1); it is descriptive.
3. **One small network has few arrangements with the same degrees**
   (`M_SD_028`, 8 by 5): only 516 of its 999 fixed-degree draws differ from
   the data, and both of its p-values under that null are 1. It is
   uninformative under that null and is not among the 26 networks counted
   in W3.
4. **The independent check agrees, and lists what the plan left open.**
   `../verification/checks/check_003_mutualistic_webs_cleanroom.py`
   reproduced the kept list, every nestedness fraction and the three
   scores. It had to choose a reading in twelve places where the plan was
   silent; each is printed by the script. Three matter for anyone
   repeating the study:
   - the NODF average is over all pairs of rows and all pairs of columns,
     not only pairs of unequal degree;
   - a curveball "trade" that changes nothing still counts as a trade
     (counting only trades that change something gives a biased sampler,
     which the check demonstrates on a small case);
   - random networks with an empty row or column are kept and scored 0.
   All three readings match what the analysis script did.
5. **The W3 margin is thin.** A miss needs 23 of 149; the run found 26;
   independent samplers and seeds give 25 to 29. With only 99 random
   networks per test, one valid sampler landed exactly on 23.
