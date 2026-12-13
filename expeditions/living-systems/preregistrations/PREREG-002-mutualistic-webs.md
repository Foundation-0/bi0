# PREREG-002: is nestedness in mutualistic networks more than their degree sequences?

**Status:** plan, frozen before any network file was parsed. Written by an AI agent. Not reviewed by a
person.
**Date:** 2026-12-13.
**Anchor:** the git commit that adds this file to `Foundation-0/bi0`, pushed before the first fetch
manifest entry is written.

## What had been seen before this plan was frozen

- The Web of Life index and one network file were downloaded once to test that the host is reachable.
  Their byte sizes were printed. Neither was opened or parsed.
- The agent knows the published debate: Bascompte et al. (2003) reported that mutualistic networks are
  nested; Payrato-Borras et al. (2019) reported that nestedness is what the degree sequences predict.
  The predictions below restate the second paper's conclusion as numbers that can fail. This is a
  replication on the current database with exact error accounting, not a new idea.

## Source

Web of Life (`https://www.web-of-life.es`, Bascompte lab). Index: `get_network_info.php`. One network:
`get_networks.php?network_name=<name>`. Each network was published by its original authors; the fetch
manifest records name, URL, date, size and SHA-256, and no network file is committed.

## Networks

All networks in the index snapshot whose name starts with `M_PL_` (plant-pollinator) or `M_SD_`
(plant-seed disperser). Each is reduced to a 0/1 matrix (a link is any positive weight). Rows and
columns with no links are dropped. A network is kept when, after that, it has between 5 and 60 rows,
between 5 and 60 columns, and is neither empty nor full. The size cap is a compute limit and is part
of the scope: nothing is claimed about larger networks.

## Statistic

NODF (Almeida-Neto et al. 2008), as an exact rational. For two rows with degrees `k_i > k_j > 0` the
pair scores `(shared links) / k_j`; a pair with equal degrees scores 0. Columns are scored the same
way. NODF is the sum over row pairs and column pairs divided by the number of such pairs. The factor
of 100 is left out.

## Nulls

- **N1, fixed fill.** The same number of links placed uniformly at random among the cells. Each draw is
  a seeded uniform shuffle of the cells, so draws are exchangeable with the data under the null.
- **N2, fixed degrees.** The same row and column degrees. Draws come from one seeded curveball chain
  (Strona et al. 2014) started at the observed matrix: a burn-in of `10 * T` trades, then one draw every
  `T` trades, with `T = max(100, 5 * rows)`. The chain is not exactly exchangeable with the data, so
  this null counts only if it passes the calibration below.

`m = 999` draws per network per null. One-sided p-values as exact rationals:
`p_high = (1 + count(null >= observed)) / (1 + m)` and `p_low = (1 + count(null <= observed)) / (1 + m)`.
Seeds: `random.Random("bi0-prereg-002|" + network name + "|" + null id)`.

## Calibration before any network is opened

All on synthetic matrices from seeds `random.Random("bi0-prereg-002|calibration|" + test id)`.

- **K1, false alarms under N2.** 200 synthetic 12 x 15 matrices, each drawn by a long curveball chain
  from a random start, tested with `m = 199`. The count with `p_high <= 1/20` must be at most 18
  (if the true rate is 1/20, more than 18 of 200 has probability below 1/100).
- **K2, planted nestedness under N1.** 50 synthetic 12 x 15 matrices that are perfectly nested
  (staircase) with fill between 0.2 and 0.5. At least 45 must have `p_high <= 1/20` under N1.
- **K3, known answer under N2.** A perfectly nested matrix is the only matrix with its degrees, so the
  curveball chain cannot move. For the 50 matrices of K2, every N2 draw must equal the start and
  `p_high` must be 1.
- **K4, wrong detector.** A detector that reports the fill instead of NODF must fail K2 (fill is the
  same in every N1 draw, so it can never reject).

No network is opened until K1 to K4 pass. If one fails, the plan is amended below, dated, before data.

## Predictions

Counts are over the kept networks. `n` is their number.

- **W1.** Under N1, at least 60% of networks have `p_high <= 1/20`.
- **W2.** Under N2, at most 15% of networks have `p_high <= 1/20`.
- **W3.** Under N2, at most 15% of networks have `p_low <= 1/20`.

Reported next to each: the exact binomial probability of a count at least that large when each network
independently has chance 1/20, so the reader can see whether the count differs from chance at all.

## Assumptions and scope

- Networks are treated as separate trials. Several come from the same authors, sites or seasons.
- A 0/1 matrix discards visit counts.
- The scope is plant-pollinator and seed-dispersal networks in Web of Life with 5 to 60 species on each
  side, in the index snapshot named in the manifest.

## Amendments

**Amendment 1, 2026-12-13, made after calibration passed and before any statistic was computed on
any network.** The first verdict run stopped while parsing: five names in the index (`M_PL_060`,
`M_PL_061`, `M_PL_069`, `M_PL_072`, `M_PL_074`) are umbrella entries for multi-part studies, and the
network endpoint answers them with the text `sql query result in an Empty set` instead of a link list.
Their parts (`M_PL_060_01` and so on) are separate index names and are unaffected. The plan said:

> All networks in the index snapshot whose name starts with `M_PL_` (plant-pollinator) or `M_SD_`
> (plant-seed disperser).

It now reads: all such names **whose endpoint returns a link list**; a name answered with the empty-set
text has no links and is listed in the receipt under `names_with_no_data_upstream`. The aborted run is
entry 2 of `verification/RUN_LEDGER.jsonl`. Nothing else changed.

The same failure showed that many kept networks are parts of one study (24 parts of `M_PL_060`, 48 of
`M_PL_061`). The plan already lists non-independence of networks as an assumption. The receipt adds one
unplanned, descriptive count using the first kept network of each study prefix; it is not a prediction.
