# How the dilation results were found and checked

**Study.** *Exact Dilation Valuations for Colored Binary Partitions*, Sarvesh Kapre, Independent Researcher. Discovery and verification records below use Pacific Standard Time (UTC−08:00) on November 27, 2026. Disclosure and release preparation continued November 28. The public source basis is the defining partition product and the published statements in Section 5. [Manuscript](manuscript/dilation.pdf) · [Gawron, Miska and Ulas](https://doi.org/10.1007/s00605-017-1041-2)

## The question and who chose it

The initial goal covered a wider search. Its opening instruction was “Your primary goal is to make meaningful, original mathematical discoveries by fully proving or disproving established open conjectures. Maximize verified discoveries per compute-hour.” The author did not initially nominate either conjecture or the number seven.

<details>
<summary>Read the original user-authored research goal</summary>

- **Your primary goal is to make meaningful, original mathematical discoveries by fully proving or disproving established open conjectures. Maximize verified discoveries per compute-hour.**
- Work autonomously and persist until you have fully resolved at least one previously open mathematical conjecture through a rigorous, original proof or disproof. If a problem becomes intractable, pivot to a more promising candidate rather than settling for partial progress. Never claim a resolution without rigorous verification.
- Study recently solved conjectures, particularly AI-assisted discoveries. Understand what made them solvable, which techniques worked and where LLMs demonstrate novel capabilities.
- Identify neighboring open problems that share mathematical structures, proof techniques or dependencies with recent breakthroughs.
- Explore [https://lefttosolve.com/](https://lefttosolve.com/) and other credible mathematical sources. Rank problems by tractability, significance, novelty and probability of resolution.
- Prioritize complete, independently meaningful proofs or disproofs. Avoid side quests, trivial extensions, redundant verification and low-impact incremental results.
- Develop original approaches, leverage computational experimentation and pivot aggressively when progress stalls.
- Establish clear success criteria before pursuing each problem. Continuously reassess its viability against alternative opportunities.
- Rigorously challenge every discovery, check existing literature for novelty and produce machine-checkable Lean proofs wherever practical.
- Maintain a cumulative knowledge base of successful proof techniques, failed approaches, mathematical relationships and LLM capabilities. Use these learnings to improve future problem selection.
- Document and publish verified original discoveries with reproducible proofs, code and certificates.
- Work autonomously. Do not stop at recommendations, research plans or partial progress. Select, attempt, solve, verify and repeat.

</details>

This was the selection objective. The project did not measure a discovery rate or establish historical priority.

The AI chose the dilation problem after work with binary coefficient recurrences and a seventh power of the Thue–Morse series. An attempted proof of the observed period in Kurkov’s normalized sequence had stalled. Repeatedly extracting the even-indexed coefficients was a technique the two problems shared. The printed congruences could also be tested against small, exactly computable inputs. A broader shortlist included graph enumeration and sequence identities; no controlled comparison among these candidates was conducted. The record supports neither a total count of comparable failed trials nor a success probability.

## Discovery record

The times mark recorded messages or proof milestones, rounded to the minute. They are not estimates of uninterrupted model execution.

| Pacific time | Observation or change in direction | How to inspect it |
|---|---|---|
| 16:55 | The author started the broader conjecture-search goal. Other problems occupied the first several hours. | Selection brief above |
| 20:39–20:49 | The agent transferred even-index extraction to the partition congruences. It announced apparent five- and six-color counterexamples after misreading the exponents in extracted text. | The original parameters are visible in [the typeset paper](https://doi.org/10.1007/s00605-017-1041-2). |
| 20:56–21:01 | A comparison with the typeset source corrected the mistake. The parameters are **2 to the power m** and **2 to the power m minus 1**, respectively, with the subtraction outside the power. Five and six were inadmissible witnesses. Seven is admissible in 5.6 with m = 3. At n = 1 and k = 5 the measured remainder was 896 modulo 1,024. | [Original-statement audit](AUDIT.md) · [Seven-color calculation](certificates/check.py) |
| 21:02–21:07 | The AI derived a common starting identity first for powers of two, then for arbitrary even color counts. The same propagation argument then predicts an exact valuation at every later scale. | [Section 3 proof](manuscript/dilation.tex) · [Propagation](Propagation.lean) |
| 21:46–22:11 | The three seven-color families were linked to the colored partition product in Lean. The even-color formalization first worked conditionally on the starting identity, with instances at 2, 4, 6 and 8 colors. An odd difference at the immediately preceding scale established sharpness for each fixed color count. The literature check identified the classical one-color obstruction. | [Seven-color proof](Seven.lean) · [Finite instances](Seeds.lean) · [Sharpness](StartArithmetic.lean) · [Priority audit](PRIOR_WORK.md) |
| 22:19–22:32 | The author asked for a single Lean proof of the starting identity. Keeping the early negative powers in the coefficient calculation closed the quantifier gap. The final theorem then derived 5.5 for all permitted m, k and n. | [Universal identity](UniversalSeed.lean) · [Product-level corollary](Dilation.lean) |
| 22:48–23:35 | At the author's request the AI compared the proof with Ulas's complete 2019 author manuscript. The original paper's Lemma 4.4 already gives the starting divisibility bound. The package recorded a full cold build, independent kernel check, and formal negation of the exact quantified 5.6. | [Prior work](PRIOR_WORK.md) · [Quantified statement](PublishedStatements.lean) · [Kernel records](verification/RESULTS.md) |

The residue 896 disproves one prediction. To obtain a theorem for every odd input, the AI derived three finite polynomial identities. After clearing denominators, comparing coefficients proves that the three differences are respectively congruent to 128n, 512n and 4,096n modulo twice those multipliers. At odd n each congruence determines the exact power of two. For even colors the missing step was different: four numerical starting identities could not justify quantification over all colors. The proof bounds every coefficient of the first difference at its required precision and then propagates those bounds. The classical one-color contradiction had already followed from work of Churchhouse, Rødseth and Gupta. This project makes no claim to that discovery or to first discovery of the present formulas.

## Significant human prompts

These are selected author prompts. The short quotations reproduce the mathematical requests; descriptions identify the later instructions that shaped the evidence and publication claims.

- After the seven-color witness: “so for the seven-color counterexample to 5.6, has anyone already found it?” This triggered the separate literature comparison.
- After finite even-color instances and conditional propagation: “can we close that last Lean gap? let's prove the Section 3 identity for every even color count so 5.5 is verified end to end.”
- To test the closest later result: “can you get the full 2019 Ulas paper and check if any of its theorems already imply 5.5 or our stronger even-color formula?”
- For the release, the author requested an adversarial proof audit, an exact match to the printed quantifiers, a clean build and kernel checks, independent arithmetic certificates, and separate reporting of human and AI contributions. The author later instructed that the paper state the results without a claim to first discovery.

## Tools, time and computation

The author identifies **OpenAI Codex** as the research environment and **GPT-6.2 Sol** as a model used. OpenAI publicly announced that model name before these experiments. The attribution applies to the project. Individual requests cannot all be tied to a verified public model configuration. The exact snapshot, per-request routing, reasoning settings, sampling parameters and random seeds are unavailable for reproducible reporting. The deterministic proof and arithmetic checks can be repeated independently of the AI session. [OpenAI model release notes](https://help.openai.com/en/articles/9624314-model-release-notes) · [Build instructions](REPRODUCE.md)

Six paper-specific tasks had complete timing and usage records. The table sums each distinct recorded model response once and reconciles the counts to the final usage for its task. Input includes cached input. Repeated context is counted each time the product recorded it. Elapsed time includes tool use and waiting. These measures do not estimate hardware utilization.

| Task | Elapsed | Responses | Input tokens | Of which cached | Output tokens |
|---|---:|---:|---:|---:|---:|
| First manuscript, product bridge and initial audit | 39m 13s | 117 | 19,433,350 | 19,204,736 | 86,356 |
| Universal even-color identity in Lean | 12m 29s | 39 | 8,072,933 | 7,990,912 | 27,792 |
| Interpreting the conjecture resolution | 59s | 6 | 476,888 | 442,240 | 2,091 |
| Focused assessment of precedents | 2m 58s | 12 | 1,508,809 | 1,463,552 | 4,886 |
| Ulas 2019 comparison | 12m 41s | 43 | 8,372,637 | 8,295,808 | 22,745 |
| Final mathematical package and verification | 34m 41s | 112 | 17,666,112 | 17,526,272 | 72,475 |
| **Measured subtotal** | **1h 43m 02s** | **329** | **55,530,729** | **54,923,520** | **216,345** |

The subtotal uses the unrounded durations. It excludes the earlier multi-problem search, time between requests, and later publication preparation. About 2h 56m of calendar time separates the recorded turn toward these conjectures at 20:39 and the verification package at 23:35; other research overlapped. Neither interval is the total time spent solely on the theorems. The logged cold build completed 6,485 Lake build jobs. The independent Rust checker accepted 20,887 mathematical and supporting declarations.

No project-specific research funding or grants were received. OpenAI provided complimentary Codex credits through general product access. The research was conducted in a personal capacity. The actual credit value consumed, marginal dollar cost, GPU-hours and energy use were not itemized. A dollar estimate for this research is unavailable. Applying an API price to repeated Codex context would require a billing equivalence the records do not establish.

## Contributions and verification

| Participant | Contribution and evidentiary scope |
|---|---|
| Sarvesh Kapre | Set the goal and acceptance criteria, directed the scope of the formalization and literature checks, requested a correction-resistant comparison with the printed claims, and set the disclosure and attribution terms. The author is employed by OpenAI and undertook this research in a personal capacity. |
| AI in OpenAI Codex | Chose the particular problems, generated the mathematical discoveries and proof arguments, found the numerical witness, corrected the source misreading, developed the Lean proof and Python certificates, and drafted and audited the exposition. A second pass by AI within the same project is internal review. |
| Lean | Checked that the stated definitions and proof terms entail the formal theorems. The published-statements module and the complete product bridge fix the interpretation of the count. The only permitted transitive axioms are propositional extensionality, classical choice and quotient soundness. |
| Nanoda and independent integer checks | A separately implemented kernel accepted the exported proof closure for 30 selected declarations. Two deterministic Python programs independently recompute numerical evidence. No Python result is an axiom of the Lean proofs. |

No independent human peer review or proof of historical priority is claimed. The process disclosure follows the public-reporting principles in AGMAI's September recommendations for AI labs, adapted for a personal research project. The manuscript, theorem correspondence and numerical evidence give readers the mathematical argument; the selected prompts and corrected results document how it arose. [AGMAI recommendations](https://agmai.org/general-sep29/) · [Formalization metadata](formalization.yaml) · [Proof audit](AUDIT.md)

## All-scale extension in version 1.1.0

After inspecting the initial three scales, the author requested a proof that the exponent increases by exactly five every two scales for all k ≥ 5, including a Lean verification. Polynomial computations through scale 64 suggested the rule. Codex developed the alternating weighted coefficient classes, the induction and the formal proof. Factoring the argument into its odd part and a power of two extends the theorem to every positive input. The verification record covers the released sources. The earlier usage totals above cover the earlier investigation.
