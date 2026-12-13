# PREREG-001: do two public life-history tables agree, and what survives a sealed half?

**Status:** plan, frozen before any data file was parsed. Written by an AI agent. Not reviewed by a person.
**Date:** 2026-12-13.
**Anchor:** the git commit that adds this file to `Foundation-0/bi0`, pushed before the first fetch
manifest entry is written. `aletheia audit-check --prereg-check` compares that commit with the first
results commit.

## What had been seen before this plan was frozen

- Both source files were downloaded once to test that the hosts are reachable. Their byte sizes were
  printed. Neither file was opened, parsed or searched.
- The column names used below are recalled from the public documentation of the two tables. If a name
  differs in the file, the loader stops and the difference is recorded as a dated amendment below.
- The agent has read the published literature on these questions (Kleiber 1932; White and Seymour 2003;
  Savage et al. 2004; Kolokotrones et al. 2010; Speakman 2005). The predictions are informed guesses
  from that literature. They are not blind. The sealed half tests whether the agent's stated numbers
  hold, not whether the agent was ignorant.

## Sources

| id | table | URL | terms |
|---|---|---|---|
| ANAGE | AnAge, the animal ageing and longevity database (Human Ageing Genomic Resources) | `https://genomics.senescence.info/species/dataset.zip` | CC BY 3.0 per the HAGR site; re-check at fetch |
| PANTH | PanTHERIA 1.0, species-level life history of extant mammals (Jones et al. 2009, Ecology 90:2648, Ecological Archives E090-184) | `https://esapubs.org/archive/ecol/E090/184/PanTHERIA_1-0_WR05_Aug2008.txt` | data paper archive; re-check at fetch |

Neither file is committed. A fetch manifest (URL, retrieval date, size, SHA-256) is committed. Both
tables hold species-level values only, and no records about people.

The two tables are **not independent**: both were compiled from overlapping literature. Agreement
between them is not confirmation. A disagreement is a question for the maintainers, sent only after a
person signs off.

## Part A: cross-table agreement (descriptive)

**Matching rule.** A species is shared when AnAge `Genus` + one space + `Species` equals PanTHERIA
`MSW05_Binomial` as a string, after trimming outer spaces. No synonym resolution.

**Trait pairs** (AnAge column / PanTHERIA column, with the conversion applied to AnAge):

| key | AnAge | PanTHERIA | conversion |
|---|---|---|---|
| mass | `Adult weight (g)` | `5-1_AdultBodyMass_g` | none |
| longevity | `Maximum longevity (yrs)` | `17-1_MaxLongevity_m` | years x 12 |
| gestation | `Gestation/Incubation (days)` | `9-1_GestationLen_d` | none |
| litter | `Litter/Clutch size` | `15-1_LitterSize` | none |
| neonate | `Birth weight (g)` | `5-3_NeonateBodyMass_g` | none |
| weaning | `Weaning (days)` | `25-1_WeaningAge_d` | none |

PanTHERIA's missing-value code `-999` and empty AnAge cells are missing. A pair is compared only when
both values are present and positive. Values are parsed as exact rationals from their decimal strings.

**Statistic.** For each compared pair, the ratio `r = AnAge / PanTHERIA`. Flags, all decided in exact
rational arithmetic:

- `2x`: `r >= 2` or `r <= 1/2`.
- `10x`: `r >= 10` or `r <= 1/10`.
- `unit-shaped`: flagged `2x`, and `r` or `1/r` lies within 5% of one of `1000`, `12`, `365.25`,
  `30.4375`, `7`, `28.349523125`, `453.59237`, `2.20462262`.

**Predictions** (hit or miss, scored on the full shared set, since Part A is a census and has no
sealed half):

- **A1.** The share of mass pairs flagged `2x` lies in `[1/200, 8/100]`.
- **A2.** At least 3 mass pairs are flagged `10x`.
- **A3.** At least one pair, in any trait, is `unit-shaped`.
- **A4.** Among longevity pairs, PanTHERIA's value is less than or equal to AnAge's in at least 70%.

## Part B: scaling patterns on a sealed half (mammals, AnAge only)

**Population.** AnAge rows with `Class` equal to `Mammalia` and positive `Metabolic rate (W)` and
`Body mass (g)`. For test B3 the row must also have positive `Maximum longevity (yrs)`.

**Split rule.** A species is SEALED when the integer value of
`SHA-256("bi0-living-systems-2026-12|" + Genus + " " + Species)` is odd, and DEV otherwise. The data
are in a public archive, so this is the lower-assurance case of a holdout: the split is fixed by rule,
the sealed half is used by exactly one verdict run, and every run is in the run ledger.

**Instrument (no logarithms, no floats).** Write `B` for metabolic rate and `M` for body mass. For a
rational exponent `b = p/q` the residual is `B / M^b`. For two species `i`, `j`,
`residual_i > residual_j` exactly when `B_i^q * M_j^p > B_j^q * M_i^p`. The statistic is Kendall's

`S(b) = sum over pairs i<j of sign(M_i - M_j) * sign(residual_i - residual_j)`,

with a tied pair contributing 0. `S(b)` is unchanged by any change of units of `B` or `M` and by the
number base, and it never takes a logarithm. `S(b)` does not increase as `b` increases. The exponent
bracket is the pair of neighbouring hundredths `k/100`, `(k+1)/100` between which `S` changes sign (a
Theil-Sen estimate read off in exact arithmetic).

**Null and p-values.** Under "the exponent is `b` and residual order is exchangeable across species",
permuting the residual ranks against mass is exact. With `m = 1999` seeded permutations the two-sided
p-value is `(1 + count(|S_perm| >= |S_obs|)) / (1 + m)`, an exact rational. Seeds: Python
`random.Random("bi0-prereg-001|" + test id)`.

**Confirmatory family** (four tests on the SEALED half; family-wise level `1/20`, Bonferroni, so each
test is judged at `1/80`; the smallest attainable p-value is `1/2000`):

| test | null hypothesis | statistic |
|---|---|---|
| B1 | exponent is `2/3` | `S(2/3)` |
| B2 | exponent is `3/4` | `S(3/4)` |
| B3 | lifetime energy per gram, `(B / M) * longevity`, has no monotone relation to adult body mass | Kendall `S` between `Adult weight (g)` and that product |
| B4 | no curvature: at the exponent `b*` whose bracket midpoint was read off the DEV half, the residual has no monotone relation to distance from the median mass rank | Kendall `S` between residual at `b*` and `abs(2 * rank(M) - (n + 1))` |

**Predictions** (each is hit, partial or miss; a partial is the right sign without the stated level):

- **P-B1.** B1 rejects at `1/80` with `S(2/3) > 0` (the exponent is above 2/3).
- **P-B2.** B2 rejects at `1/80` with `S(3/4) < 0` (the exponent is below 3/4).
- **P-B3.** The SEALED exponent bracket lies inside `[0.68, 0.74]`.
- **P-B4.** B3 rejects at `1/80` with `S < 0` (larger mammals spend less lifetime energy per gram).
- **P-B5.** B4 rejects at `1/80` with `S > 0` (residuals are higher at both ends of the mass range).

**Outcome table.** Each prediction is scored on its own. No combination of results changes another
prediction's score. Unplanned observations are reported separately as leads.

**Descriptive only, not part of the family.** The exponent bracket for each mammal order with at least
30 species in the full population. This asks whether the exponent survives a change of taxon.

## Assumptions the inferential part rests on

- Species are treated as exchangeable. They are not: related species share ancestry. A phylogenetic
  reanalysis is a separate, later claim.
- AnAge's metabolic-rate entries come from earlier compilations. This is a test on one compiled table,
  not on new measurements.
- The scope is the species and mass range present in the sealed half. Nothing here extends to birds,
  reptiles, or within-species scaling.

## Amendments

None.
