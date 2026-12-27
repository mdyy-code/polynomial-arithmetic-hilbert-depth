# Linear bounds for the arithmetic Hilbert depth of polynomials

[Paper](Arithmetic.pdf) · [LaTeX](Arithmetic.tex) · [中文证明与证书说明](Certificates.md) · [Main proof](Main.lean) · [Weights](Weights.lean)

## Statement and prior work

For a polynomial $h$ of degree at most $n$ with $h(0)>0$, call $d$ feasible when

$$\beta_i^d(h)=\sum_{j=0}^i (-1)^{i-j}\binom{d-j}{i-j} h(j)\ge 0\quad(0\le i\le d).$$

The maximum feasible $d$ is the arithmetic Hilbert depth. [Bălănescu and Cimpoeaş, Conjecture 1.2](https://arxiv.org/pdf/2402.01478#page=2) asks for a bound depending only on $n$ for integer polynomials taking nonnegative values on the natural numbers. The coefficient signs are unrestricted.

An [FNT 2024 abstract](https://imar.ro/~imar/2024/FNT/FNT-abstracts.pdf) states an exponential bound without specifying the signs. The [cited theorem](https://arxiv.org/pdf/2309.10521#page=11) assumes nonnegative coefficients. [trureturing issue 17631](https://github.com/the-omega-institute/trureturing/issues/17631) reports an all-degree argument giving $(n+1)(2^{n+1}+1)-1$ via a positive annihilating functional. We focus on linear bounds, extremizers and the growth rate.

## Results and evidence

| Claim | Verification |
| --- | --- |
| A maximum exists and is at most $6n+9$ over the rationals, assuming only $h(0)>0$ | Lean, `conjecture_1_2`, `linear_bound`, `prefix_bound` |
| Bounds 8 and 12 in degrees two and three, with matching polynomials | Lean, `quadratic_bound`, `cubic_bound`, `quad_witness`, `cube_witness` |
| $d+1<4.039(n+1)$ for real polynomials nonnegative at nonnegative integers | Paper, Section 3 and rational comparisons in [check.py](check.py) |
| Exact maximum $C_n$ in degrees 0 through 50 | Section 4, [integer certificates](certificates.json) and independent checker |
| $181/47\le\lim C_n/n\le4.039$ | Section 4, superadditivity and a degree-46 witness |

For $1\le n\le 50$, subtract from $4n$ the count of entries of $6,16,26,36,47$ at most $n$. The result is $C_n$. This is a finite table. We have no formula here for all degrees.

Run `python check.py` to check both sides of all fifty positive-degree certificates. The optional `python derive.py` reconstructs the data by exact elimination and compares it with the included JSON. The search is unnecessary for verification. No general termination claim is made for the pivot choices.

## Supplement on coefficient signs

[Supplementary paper](supplement/Positive.pdf) · [LaTeX](supplement/Positive.tex) · [Certificate data](supplement/positive.json) · [Checker](supplement/check.py)

Write $C_n^+$ for the extremum when every monomial coefficient must be nonnegative. The supplement bounds it by $cn+(c-1)/2+O(1/n)$, where $c\log c=c+1$ and $c=3.59112\ldots$. In particular the two classes of polynomials have a gap of more than $0.259n$ for all sufficiently large $n$. We give exact values of $C_n^+$ through degree 20, including $C_3^+=10$ compared with $C_3=12$.

The supplement is a written proof with separate integer certificates. No additional Lean formalization is claimed. The optional script `python supplement/derive.py` regenerates these certificates.

## Reproduction

Use Python 3.10 or later, Git and elan. The toolchain file selects Lean 4.36.0 and the manifest pins Mathlib.

```sh
python verify.py --fetch
```

With the dependencies and Mathlib cache already present, run `python verify.py`. The verification script builds the Lean code, checks the listed axiom reports against `propext`, `Classical.choice` and `Quot.sound`, then runs the independent Python checks. The Python checks require only the standard library.

OpenAI ChatGPT/Codex assisted with the mathematics, writing and code. This is a research draft for independent scrutiny, dated 27 December 2026. It has not undergone peer review. No priority claim is made.
