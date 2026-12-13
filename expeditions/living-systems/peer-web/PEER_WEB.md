# What already exists, what is missing, and where the gaps meet

Written by an AI agent on 2026-12-13. Not reviewed by a person.

Three lists, as the Aletheia method asks:

- **A.** Work that is already done, in the literature or in a sibling
  repository. Do not redo it; build on it or reproduce it openly.
- **B.** Things that failed, are missing, or have a stated limit.
- **C.** Places where a gap in one list meets a tool in another. These are
  the candidates for the next tracks.

The literature entries are summaries of
[`PRIOR_ART.md`](PRIOR_ART.md), which records for each one whether the
source was actually read. Sibling entries were checked against the
checkouts at `continuum` a0b7bae, `math0` 2c4aa2e and `aletheia` 5fd1a24.

## A. Already done

### In the literature

| Topic | What is established | Where |
|---|---|---|
| Error robustness of the standard code under polar requirement | The standard code is far better than random codes with the same block structure. | Haig & Hurst 1991; Freeland & Hurst 1998 (recalled, not re-read); Buhrman et al. 2011 (read) |
| Base relabelling keeps the effect of misreadings | Stated as the reason the family is a fair control for other properties. | Itzkovitz & Alon 2007 |
| Reassigned codons join a neighbouring amino acid | A "one nucleotide away" move is defined and natural reassignments are mapped onto it. | Chechetkin & Lobzin 2009 |
| Robustness of variant codes | Conflicting: all less adaptive (Freeland et al. 2000), mixed (Kurnaz et al. 2010), many comparable or better (Morgens & Cavalcanti 2013), 18 of 21 better (Blazej et al. 2019). | abstracts only |
| Rumer's exchange and related symmetries | Named and classified. | Rumer 1966 (recalled); Jestin & Soule 2007 (read) |
| The codon process is not exactly lumpable | Kemeny-Snell lumping applied to an empirical codon matrix; the condition "is never fulfilled exactly". | Gornerup & Jacobi 2010; Kosiol & Goldman 2011 |
| Mammal metabolic scaling | Exponent near 2/3 to 0.7, not 3/4; curvature; slopes differ between clades; lifetime energy per gram falls with size. | White & Seymour 2003; Kolokotrones et al. 2010; Sieg et al. 2009; Capellini et al. 2010; Speakman 2005 |
| AnAge and PanTHERIA disagree | "Clear discrepancies" between analyses on the two; longevity scaling differs. | Lemaitre, Mueller & Clauss 2014 |
| Nestedness follows from degrees | In 167 Web of Life networks, nestedness is within expectation for 158 once degree sequences are matched on average. | Payrato-Borras, Hernandez & Moreno 2019 |
| Price equation, Hardy-Weinberg, Moebius form of saturating maps | Textbook. | Frank 1997; Gardner 2020 |

### In sibling repositories

| Object | Where | Used here? |
|---|---|---|
| Kemeny-Snell lumpability defect over exact fractions | `continuum/periodic-table-invariants` | Yes, link L1 |
| Omitted-variable Schur complement, with Lean proofs | `continuum/studies/schur-omitted-gauge-invariance` | Yes, link L2 |
| Cross-ratio invariance of a Moebius compartment map | `continuum/expedition-synthesis` | Yes, link L3 (formula checked, not imported) |
| Error bound for nearly lumpable chains (Lean) | `math0/studies/physics-positivity-lumpability` | No. Lead P3 |
| Branching exponents, series-parallel resistance | `math0/studies/track-s33-leonardo-codices-exact-operators`, `math0/packages/series-parallel-resistance-lean` | No. Lead P7 |
| Murray's law, Physarum, Turing patterns, neuron models as Lean statements | `aletheia/evidence/track-s112-natural-systems-stage-b-lean` | No. Not duplicated here |
| Kleiber's law against processor power | `aletheia/evidence/track-s64-silicon-to-universal-exact-isomorphisms` | No. Lead P2 |
| Fruit-fly connectome with degree-preserving nulls | `aletheia/evidence/track-s102-drosophila-malecns-connectome` | No. Lead P1 |
| Pulmonary transit as a network (Lean) | `bayt-al-hikma/heritage-exact-operators` | No. Lead P8 |
| Early trial design, flowering records | `hist0ria/atlas` | No. Lead P9 |
| Metabolic minimal cut sets, routed to `bi0` | `math0/studies/stream-generalised-si-audit101r2` (row GSI-R-0014) | No. Lead P10 |

## B. Failed, missing, or limited

### From this expedition

| Item | State |
|---|---|
| Prediction A2 (ten-fold unit errors between the trait tables) | Missed. None found. |
| Prediction W3 (few networks less nested than chance) | Missed. 26 of 149. |
| Prediction P-B1 (exponent above 2/3 at the planned level) | Partial, and the p-value is too close to the threshold for the number of permutations used. |
| Prediction A3 | Could not fail informatively. A design flaw in the plan. |
| Test B4 statistic | Depends by up to 6 on a tie rule the plan did not state. Decision unaffected. |
| "Variant codes are more robust" | Not shown once the comparison is tightened. Low power. |
| Base-relabelling null for robustness | Useless under equal weights: all 82,944 give the same cost. |
| Polar requirement source | Two later tables were read; the 1966 paper was not. Three scales circulate. |
| Phylogeny | Not used anywhere. Every species-level p-value is too small. |
| Mutation testing | Done for one script (`rumer_null.py`, 15 of 15 deleted checks caught). Not done for the others. |
| Review | No person has reviewed any of this. |

### Not found by the literature search

These are things the search did not find stated. "Not found" is not "new":
several key papers are behind paywalls and were not read.

- A test of reassignments against the neighbour-restricted alternative.
- A count of Rumer-type exchanges over all 576 relabellings, or over all
  possible patterns.
- A comparison of the variant codes by distance from lumpability.
- A published rate of disagreement between AnAge and PanTHERIA.
- A machine-checked proof of the Price equation.
- The cross-ratio used as a test of saturating kinetics.

### Known problems in this hub that this work did not fix

- `bi0/AREAS.md` links to a file under `f0/` that is not on that
  repository's main branch (`tissue-electrical.md`).
- `f0/deep-fields/README.md` still says life sciences have no hub.

## C. Where the gaps meet

| Seam | Gap (B) | Tool (A) | Lead |
|---|---|---|---|
| Anti-nestedness given degrees | W3 missed; networks not independent | Degree-preserving nulls used on a connectome in `aletheia` S102; a second sampler | P1 |
| Scaling exponent by clade | Pooled exponent not shared by orders; no phylogeny | The unit-free sign-count bracket; `aletheia` S64 table | P2 |
| How far from lumpable can a code be | No comparison of codes by lumpability found in print | `continuum` defect function; `math0` error bound | P3 |
| Model test without fitting | Cross-ratio not found as a kinetics test | Lean theorem here; `continuum` compartment map | P4 |
| Tree-likeness | Phylogeny missing throughout | Tropical tools in `continuum` | P5 |
| Branching transport | 3/4 rejected here, so no shortcut through scaling | `math0` branching and resistance work | P7 |

Each lead is written out in
[`../cartography/frontier_portals.md`](../cartography/frontier_portals.md).
