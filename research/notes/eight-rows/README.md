# Equal sums below the quarter exponent

[Research index](../../README.md) · [Read the note](quarter.pdf) · [TeX source](quarter.tex)

Independent research note and reproducible checks, 12 December 2026.

These early proposals use eight rows. The programs check inequalities and finite examples. For the later sixteen-row method on uniform ordered legal lists, see the [separate classical theorem](../../classical/README.md).

## Results to examine

All exponents are for classical time and ordinary classical space, up to polynomial factors.

- Sections 1–8 and 8A–8B propose 0.2267 for independent uniform weights in the stated range and for the uniform distribution on all ordered positive lists satisfying PESS.
- Sections 1–7 also treat independent uniform offsets within sufficiently long intervals at 0.2375.
- Section 8C proposes 0.2398 for each input outside an exceptional fraction at most 2^(-0.024 n) of the legal ordered lists, for sufficiently large n.
- Sections 9–13 propose 0.2495 under a support bound of 0.152 n, or under the additional count and distribution conditions in Section 11 up to distance 0.30 n. A distance of 0.30 n alone does not give that guarantee.
- Sections 8 and 13 explain the remaining obstacle. No unrestricted exponent below 0.25 is claimed.

## Reproduction

Use Python 3.9 or later with assertions enabled and no third-party packages. Run from this directory. The scripts do not need a network connection.

```sh
python3 -B certificate.py
python3 -B short.py
python3 -B filters.py
python3 -B abundance.py
python3 -B simplex.py
python3 -B experiment.py --full
```

Each script has an accompanying .txt file with the observed output. The experiments use fixed seeds. Exact inequalities use integers and fractions. Printed decimal summaries use rounding. Random samples can vary with Python versions. The small test implementations use tiny instances, nearby primes and explicit sublist generation where indicated. They are intended to expose implementation errors. Extrapolating their measured success rates or runtimes to the asymptotic algorithm would be unjustified.

| Program | Checks |
| --- | --- |
| certificate.py | The two eight-bit laws, the projection bounds and all 59 rank cases for four parameter choices |
| short.py | Sparse search rates, signs and padded masks against direct enumeration |
| filters.py | Sampled projection matrices with exact probabilities, parity and congruence counts, unplanted labels |
| abundance.py | Rational enclosures on 296 intervals, exhaustive sign counts and small list tests |
| simplex.py | The positive composition sampler, complete boxes and trials on legal ordered tuples |
| experiment.py | Full tree against exhaustive enumeration on tiny instances and seeded tests through n = 64 with --full |

The short.py and filters.py trials include cases outside the sparse guarantee to exercise the mechanism. In filters.py the cases inside the cutoff are marked. The signed representation in experiment.py uses a bit for the presence of a negative contribution. Complementing the four right-hand bits yields the convention of the proof.

## Rebuild the note

With a LaTeX distribution including latexmk and the packages named in quarter.tex, use the following command.

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=compile quarter.tex
```
