# Driven birth–death enclosure

Ahraz Arifuddin

Closing a finite birth–death path by a reset from its highest state to its lowest reduces the stationary probability of exceeding **every** nontrivial cut. A pump in the opposite direction increases each of those probabilities. When both operate, the same scalar determines the direction and magnitude of the displacement at every cut, because stationarity forces the current through any one edge of the path to pass through all of them.

## From local balance to a tail probability

On $0,\ldots,N$ with $N\ge2$, let $b_i>0$ and $d_i>0$ be the respective rates from $i$ to $i+1$ and back. Write $w_0=1$, $w_{i+1}=w_i b_i/d_i$, $Z=\sum_{i=0}^N w_i$. The open path has equilibrium law $\pi_i=w_i/Z$ by detailed balance.

Add $N\to0$ at rate $\gamma\ge0$ and $0\to N$ at rate $\delta\ge0$. For the resulting stationary law $p$, balance at each interior state equates adjacent currents, and balance at the endpoints fixes their common value

$$
J=\gamma p_N-\delta p_0=b_i p_i-d_i p_{i+1},
\qquad p_{i+1} = (b_i/d_i) p_i - J/d_i.
$$

Dividing by $w_{i+1}$ leaves an increment of $-J/(d_iw_{i+1})$. With $S_i=\sum_{\ell<i}1/(d_\ell w_{\ell+1})$ and $H=\sum_{i=0}^N w_i S_i$, telescoping and then normalising gives

$$
p_i/w_i = p_0-JS_i = (1+JH)/Z - J S_i.
$$

Substitution at the endpoints yields

$$
J=\frac{\gamma w_N-\delta}{Z+\gamma w_N(ZS_N-H)+\delta H}.
$$

The denominator is positive since $ZS_N-H=\sum_i w_i(S_N-S_i)>0$. The balance point therefore depends on the rates along the entire path through $w_N$.

For a pair of states on opposite sides of a cut, the normalising term cancels. Summing $p_iw_j-p_jw_i$ over those pairs gives exactly

$$
Z(\pi[X \ge k] - p[X \ge k]) = J \sum_{i<k \le j} w_i w_j (S_j - S_i).
$$

Every summand multiplying $J$ is positive and every cut $1\le k\le N$ separates at least one pair. Hence $p[X\ge k]<\pi[X\ge k]$ for $J>0$ and $p[X\ge k]>\pi[X\ge k]$ for $J<0$, strictly at every such cut. At $J=0$ the laws coincide.

## What survives of an equilibrium bound?

Suppose $b_i/d_i\le a_i$ for $i\ge m$, where $a_i=\alpha/(i+1)$ or $a_i=r$ with $0<r<1$. Write $E(i,j)=\prod_{i\le\ell<j}a_\ell$, with empty product one. Replacing the ratio in the recurrence preserves an upper bound because $p_i$ is positive. Iterating from $p_m$ gives $U_j=p_j$ below $m$ and, for $j\ge m$,

$$
p_j\le U_j=p_m E(m,j)-J\sum_{m\le i<j}\frac{E(i+1,j)}{d_i}.
$$

With $P=\sum_{j<k}p_j$ and $B=\sum_{j\ge k}U_j$, monotonicity of $x/(P+x)$ encloses the tail between $p_k/(P+p_k)$ and $B/(P+B)$.

For $b=(1,1)$, $d=(1,2)$ the equilibrium Poisson bound is exact at $k=2$. A unit reset, the open path and a unit pump give, respectively, $1/8 < 1/5 < 1/3$.

A pump can also exceed an equilibrium bound which already has slack. For $b=(2,1,1,1)$, $d=(1,3,4,3)$, $m=1$ and $r=1/2$, the unit pump tail at $k=4$, the equilibrium geometric upper bound and the equilibrium tail satisfy $19/232 > 3/49 > 1/70$. The ordering proves an increase over equilibrium. Whether that increase exhausts the slack depends on the bound.

## Where the argument fails

Give each direction of the path $0–1–2–3$ unit rate and add $2\to0$ at rate two and $1\to3$ at rate one. The two cycles give $p=(7,3,2,5)/17$ with successive path currents $(4,1,-3)/17$. Against the uniform equilibrium, the tail at $k=1$ falls to $10/17<3/4$ while the tail at $k=3$ rises to $5/17>1/4$. Stationarity alone permits both displacements in the same chain.

The comparison concerns finite stationary laws only. It makes no claim about first passage, transient probabilities or an infinite state space.

## Reproduce

[Lean 4.36.0](lean/DrivenBirthDeathEnclosure.lean) proves the current and ratio comparisons, the positive-current tail inequality and concrete balance identities over natural numbers after clearing denominators. All 16 theorems use only `Init` and have empty axiom dependencies. The telescoping and cross-cut identities are derived above.

The [exact rational verifier](verify_driven_ness_enclosure.py) enumerates directed spanning trees, checks the generator residual and independently solves for the stationary law by Gauss–Jordan elimination. It checks the enclosures for five paths under eight drives each and records the competing cycles in the [certificate](DRIVEN_NESS_ENCLOSURE_CERT.json). The field `pi` records the stationary law of each run.

From this directory, with Lean and its matching `leanchecker` on the search path, run

```bash
(cd lean && lake build && lake env leanchecker --fresh DrivenBirthDeathEnclosure)
python3 -I -B verify_driven_ness_enclosure.py
python3 -I -O -B verify_driven_ness_enclosure.py
python3 -I -B -W error verify_driven_ness_enclosure.py
```
