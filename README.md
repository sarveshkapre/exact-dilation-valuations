# Exact Dilation Valuations for Colored Binary Partitions

Sarvesh Kapre · Independent Researcher · [ORCID](https://orcid.org/0009-0002-9326-9895) · [Author website](https://sarveshkapre.com)

For every positive even number of colors, this paper determines the exact exponent of two dividing the difference between counts of binary partitions at two successive scales and at scales two steps apart. Both starting scales are sharp for each color count. Specialization to powers of two proves Conjecture 5.5 of Gawron, Miska and Ulas. With seven colors, three infinite families of odd arguments contradict their Conjecture 5.6. The older one-color contradiction follows from classical work. Historical priority for the formulas presented here remains unconfirmed. [Manuscript (PDF)](manuscript/dilation.pdf) · [Original conjectures](https://doi.org/10.1007/s00605-017-1041-2)

| To examine | Start here |
|---|---|
| The statements in print and their formal counterparts | [Proof audit](AUDIT.md) · [Machine-readable correspondence](formalization.yaml) |
| The universal starting identity and the even-color theorem | [Starting identity](UniversalSeed.lean) · [Valuations and Conjecture 5.5](Dilation.lean) |
| The seven-color families and the quantified counterexample | [Residues](Seven.lean) · [Published statement 5.6](PublishedStatements.lean) |
| Precedents and the scope of the priority search | [Prior work](PRIOR_WORK.md) |
| Human direction, AI discovery, a corrected source reading and measured usage | [Research process](RESEARCH_PROCESS.md) |
| Repeating the integer calculations and kernel checks | [Reproduction instructions](REPRODUCE.md) · [Verified build and kernel records](verification/RESULTS.md) |
| Attribution and reuse | [Licenses](LICENSE.md) · [Citation](CITATION.cff) |

The formal proof starts with the finite colored-partition product. Lean checked all sixteen mathematical modules, and a separate Rust implementation checked the proof-term closure of thirty declarations. The accompanying Python checks use independent integer arithmetic. The author reports using OpenAI Codex and GPT-6.2 Sol in discovery, formalization and writing. The research was undertaken in a personal capacity. OpenAI provided complimentary general-product Codex credits and employs the author. No project-specific research funding or grants were received.
