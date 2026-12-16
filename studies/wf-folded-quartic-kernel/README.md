# A folded quartic kernel for Wright–Fisher samples

Ahraz Arifuddin · Study reference PALOMAR-2026-12-15-000072

For allele frequencies x and y at two sampling times, define

    K₄(x,y) = 12x(1−x)(1−2x)(x−y).

Reversing both allele labels leaves K₄ unchanged. It vanishes at first-time
fixation and has conditional mean zero when the conditional mean of y is x.

The fixation condition matters. In the family h(x)(y−x), folding alone admits
h(x) = x−1/2. Requiring h(0) = h(1) = 0 as well rules out nonzero quadratic
or lower h. The cubic solutions are scalar multiples of x(1−x)(1−2x).

The Lean 4 proofs use only Init. They cover polynomial identities, binomial
moments, the reduced edge constraints and their dimensions through sample
size six. For independent binomial samples of sizes n ≥ 4 and m ≥ 1,
`unbiasedStatistic` proves that replacing powers by normalized falling
factorials recovers K₄ in expectation. The theorem takes the required
denominator inverses as explicit inputs.

The Python verifier uses exact rational arithmetic. It checks the full grid
dimensions for n = 1…6 and m = 1…4 and records additional checks for
selection, migration, label reversal and diploid sampling in the certificate.

## Reproduce

Run from this directory with Lean 4, leanchecker and Python 3 on PATH.

```sh
(cd lean && lake build && lake env lean VerifyAxioms.lean &&
  lake env leanchecker --fresh WFFolded &&
  lake env leanchecker --fresh VerifyAxioms)
python3 -I -B python/verify_wf_folded_kernel.py
sha256sum -c SHA256SUMS
```

The verifier rewrites the certificate. The checksum check confirms byte-for-byte agreement.
