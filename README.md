# Exact Dilation Valuations for Colored Binary Partitions

[Palomar mechanical preflight](https://github.com/sarveshkapre/exact-dilation-valuations/actions/runs/46130785883) · [Paper and version history](https://sarveshkapre.com/papers/exact-dilation-valuations/) · [PDF](https://sarveshkapre.com/papers/exact-dilation-valuations/exact-dilation-valuations.pdf) · [Technical article](https://sarveshkapre.com/blogs/exact-dilation-valuations/) · [BibTeX](CITATION.bib)

**Sarvesh Kapre** · Independent Researcher · [ORCID](https://orcid.org/0009-0002-9326-9895) · [Author website](https://sarveshkapre.com)

This repository contains the paper, Lean proofs and exact computational certificates for two conjectures of Gawron, Miska and Ulas. Conjecture 5.5 follows from an exact valuation formula for every positive even number of colors. Three infinite seven-color families contradict Conjecture 5.6. The classical one-color obstruction is credited separately. [Read the manuscript](manuscript/dilation.pdf) · [Original conjectures, Section 5](https://doi.org/10.1007/s00605-017-1041-2)

## What the conjectures predict

Let $b_c(n)$ count partitions of $n$ into powers of two. Each part size has $c$ colors, and each color at each size can occur with any nonnegative multiplicity. The generating function is

$$
B_c(x)=\sum_{n\geq 0}b_c(n)x^n=\prod_{j\geq 0}(1-x^{2^j})^{-c}.
$$

Write $D_{c,k}(n)=b_c(2^{k+1}n)-b_c(2^{k-1}n)$ for the difference two scales apart. For integers $m\geq1$, $k\geq m+2$ and $n\geq0$, **Conjecture 5.5** predicts that $2^k$ divides $D_{2^m,k}(n)$. **Conjecture 5.6** instead uses $2^m-1$ colors and predicts divisibility by $2^{4\lfloor(k+1)/2\rfloor-2}$. The superscript on the color parameter matters in both statements. [Source-to-Lean comparison](AUDIT.md)

## The even-color theorem

Let $c=2^v u$ with $v\geq1$ and $u$ odd. Put $s=1+\lfloor\log_2 c\rfloor$, $d=\lfloor\log_2 u\rfloor$ and $L_{c,k}(n)=b_c(2^{k+1}n)-b_c(2^k n)$. For every $n>0$, the exact exponents of two are

$$
\nu_2(L_{c,k}(n))=k+1-d+\nu_2(n)\qquad(k\geq s),
$$

$$
\nu_2(D_{c,k}(n))=k-d+\nu_2(n)\qquad(k\geq s+1).
$$

At $c=2^m$ we have $d=0$ and $s=m+1$. The second identity proves the published 5.5 and identifies its exact exponent at every positive argument. The zero argument gives a zero difference, so the published divisibility holds there as well. Both starting scales are sharp for each fixed even $c$. At $n=1$, the difference one scale before each threshold is odd. The source paper's Lemma 4.4 already gives the first admissible divisibility bound. The exact exponent at every later scale and the dependence on the odd part of $c$ are what the general formula explains. [Uniform starting identity](UniversalSeed.lean) · [Valuation formulas](Dilation.lean) · [Threshold witnesses](StartArithmetic.lean)

## What happens with seven colors

For every odd positive argument, three exact powers contradict the corresponding prediction of 5.6 with $m=3$.

| Scale $k$ | Pair of indices compared | Predicted minimum exponent | Proven exact exponent |
|---:|---|---:|---:|
| 5 | $64n$ and $16n$ | 10 | 7 |
| 6 | $128n$ and $32n$ | 10 | 9 |
| 7 | $256n$ and $64n$ | 14 | 12 |

At $n=1$ and $k=5$, the two counts are **346,264,420,529,188** and **5,586,084**. Their difference leaves **896 modulo 1,024**, where the conjecture predicts zero. The proof gives more than this example. At each of the three scales it proves $D_{7,k}(n)\equiv 2^e n\pmod{2^{e+1}}$ for every natural $n$, where $e$ is the final column. Every odd $n$ therefore witnesses the corresponding failure. Other seven-color scales are outside this result. The older one-color counterexamples follow from the Churchhouse–Rødseth–Gupta theory. Historical priority for the even-color and seven-color formulas remains unconfirmed. [Seven-color certificates](Seven.lean) · [Quantified disproof](PublishedStatements.lean) · [Prior work](PRIOR_WORK.md)

## How the proof works

1. **Extract the even coefficients.** The operator $\Lambda(\sum a_n x^n)=\sum a_{2n}x^n$ advances one dyadic scale. The product identity $B_c(x)=(1-x)^{-c}B_c(x^2)$ turns its iteration into a polynomial recurrence in $y=(1-x)^{-1}$. [Partition-product bridge](PartitionSeries.lean) · [Section basis](SectionBasis.lean)
2. **Find the first surviving bit uniformly in $c$.** The early section states can contain negative powers of $y$. Coefficient estimates control these through the first polynomial stage. In the weighted basis $E_i=2^{i-1}(y^i-y)$, the normalized starting difference has odd $E_2$ coordinate and even higher coordinates. This is the Section 3 identity that covers all even colors at once. [Starting-identity proof](UniversalSeed.lean)
3. **Propagate and read off the exponent.** A further section contributes one power of two and preserves the normalized leading class. The residual series is $y^2-y=x/(1-x)^2$ modulo two, whose coefficient at $x^n$ has the parity of $n$. Writing $n=2^h q$ with $q$ odd recovers the extra $\nu_2(n)$. The two adjacent differences making up $D_{c,k}$ have distinct valuations, so the smaller one determines the sum. [Propagation](Propagation.lean) · [Final deductions](Dilation.lean)
4. **Use finite identities for seven colors.** Clearing denominators reduces each scale to a complete coefficient calculation in a polynomial of degree 35, 42 or 49. Each identity then gives a congruence of power series and hence a result at infinitely many arguments. [Polynomial identities](Seven.lean) · [Independent arithmetic](certificates/check.py)

## Formal verification and reproduction

The original cold build compiled all sixteen mathematical modules with Lean 4.36.0 and pinned mathlib. Lean replayed each module. A separately implemented Rust kernel, Nanoda, accepted the 20,887-declaration proof closure for thirty selected results. Their transitive axioms lie within propositional extensionality, classical choice and quotient soundness. The five-statement challenge and solution are also supplied. Its only placeholders are in the statement-only challenge template. The standalone Comparator CLI was unavailable for this release. [Verification record](verification/RESULTS.md) · [Statement interface](verification/statement-interface.md) · [Theorem map](formalization.yaml)

Run the following from a fresh checkout or an extracted reproducibility package. The Python checks require only the standard library.

~~~sh
python3 -B tools/verify_manifest.py
python3 -B certificates/check.py --check
python3 -B certificates/boundaries.py --check
~~~

With the pinned Lean toolchain installed, prepare a fresh directory and build from the bundled upstream sources.

~~~sh
python3 -B tools/prepare_offline.py ../dilation-proof-work
cd ../dilation-proof-work
make check
make independent
~~~

The two Python computations provide independent arithmetic evidence. The Lean theorems derive the counts from the finite colored partition product and use no Python outputs as assumptions. [Full reproduction instructions](REPRODUCE.md) · [Theorem-by-theorem audit](AUDIT.md)

## Credits and reuse

The author directed the project and reports using OpenAI Codex and GPT-6.2 Sol. The AI generated mathematical arguments, formalizations and computational checks and helped draft and audit the manuscript. This work has not received independent human peer review. The author is employed by OpenAI and conducted the research in a personal capacity. Computational support included complimentary Codex credits through general product access. No project-specific research funding or grants were received. [Research process, prompts and scoped usage](RESEARCH_PROCESS.md)

The manuscript and certificate tables are licensed under CC BY 4.0. The original code and Lean proofs are licensed under MIT. Upstream dependencies retain their own licenses. [License details](LICENSING.md) · [Citation metadata](CITATION.cff)
