# A lower bound for the no-three-in-line problem in the integer cube

> **Follow-up.** The [shifted-cell construction](cells/README.md) proves the stronger lower bound $113035/104544$ with a separate [Lean proof](cells/lean/Bound36.lean).

**Research note · 29 December 2026**  
Project direction and publication by Knut-Martin Rasmussen. AI systems developed the construction, wrote the proofs and prepared this note. [Full contribution statement](#contributions-and-ai-disclosure)

[Read the proof](PROOF.md) · [Inspect the Lean theorem](lean/CubeBound.lean) · [Reproduce the formal check](lean/README.md) · [Run the numerical tests](checks/README.md)

## Result

Let $a(n)$ be the largest size of a subset of $\lbrace 0,\ldots,n-1\rbrace^3$ containing no three distinct points on a straight line in real space. Lines in every direction count, including triples with unequal spacing. Then

$$
\liminf_{n\to\infty}\frac{a(n)}{n^2}\ \ge\ \frac{23983}{22308}
=\frac{43}{40}+\frac{19}{223080}
=1.075085171\ldots
$$

In particular, **every sufficiently large integer cube** admits at least $1.075\cdot n^2$ points. The proof leaves open the optimal constant, whether the ratio converges, and the exact maxima for large finite sides.

## How the construction gains points

[Umit Kaan Usta](https://github.com/umitkaanusta/no-three-in-cube/blob/b4c494acd79c509dd2a609fa3306aeddcf0b7a1f/learnings/latin/main.tex#L35-L51) described a quadratic surface over a finite field. [00sodj](https://github.com/00sodj/no-three-in-line-3d-lean/tree/f182762ef1ba942775bd124080d81f0613e5e878/CubeDensity) rescaled it and chose several integer copies of some residues, proving a lower bound of $103/96$ for the same lower limit. This proof uses that construction, its reflections, the basic count and the distribution argument.

For a large odd prime $p$, take $r=\lfloor p/11\rfloor$ and use a cube of side $p+2r+1$. There are two changes.

1. **Change which copies survive together.** For two types of graphs describing the small coordinates and their small differences, change the lists at related residues simultaneously. This allows four copies in place of three at certain residues. The gain is $4r^3/p+o(p^2)$.
2. **Remove one copy to make room for two.** In two boxes near $(p/4,p/4,3p/4)$ and $(3p/4,3p/4,p/4)$, deleting a point permits one extra copy at each of two other residues. The net gain is $r^3/(4p)+o(p^2)$.

The [last step of the proof](PROOF.md#5-passing-to-all-large-side-lengths) uses the prime number theorem to pass from these particular sides to every sufficiently large side length.

## What was checked

| Evidence | Scope |
|---|---|
| [Written proof](PROOF.md) | Includes the lift rules, exclusions, counts and limiting argument. Two AI reviews looked for errors. No independent human peer review is claimed. |
| [Lean 4 proof](lean/README.md) | `Cube.cube_bound` proves the displayed inequality without hypotheses. `Cube.cube_eventual` states the existence result with an arbitrary positive error. [The axiom report](lean/build-excerpt.txt) lists only `propext`, `Classical.choice` and `Quot.sound`. |
| [Finite computations](checks/README.md) | A separate C++ program checked all 39,325,997,876 triples across ten generated sets. It also detected the deliberately inserted collinear triple. The asymptotic proof is independent of these programs. |

The formal verification covers the Lean statements. The written proof, translations, test programs and historical attribution remain open to scrutiny. No claim of priority is made.

## Contributions and AI disclosure

**Knut-Martin Rasmussen** chose the problem and the numerical target, supplied the background and earlier experiments, and set the research and verification requirements. These included independent attempts, adversarial review, a deliberately bad test case, a Lean proof and explicit stopping conditions. He decided to publish the work. The mathematical construction, proof writing and formal verification are attributed below. No personal verification of the proof by Rasmussen is claimed.

**OpenAI Codex (GPT-6), including its subagents**, checked sources, explored candidate constructions and developed the two changes used in this proof. Codex derived the counts, wrote the programs and written proof, extended 00sodj’s Lean development, ran the checks and prepared the English text and repository files. A separate Codex agent tried to find errors in the written proof. Another checked the English presentation.

**Google Antigravity** was run separately with the model selection `gemini-4-neon-xhigh`. Given the problem and background without the Codex proposals, it independently identified the two quarter-point regions. Its estimate of about 1.0751 involved unchecked calculations. The proof derives the bound independently of that estimate. A separate Antigravity session then examined the written proof for errors.

**Anthropic Claude** prepared the background note used in these attempts and worked on earlier cube searches, including an [earlier calculation about lifting points](https://github.com/umitkaanusta/no-three-in-cube/issues/3#issuecomment-8001529070). That calculation is background only.

### Prior work and its own AI disclosures

* **Umit Kaan Usta**, [*Partial Latin squares with no three collinear points*](https://github.com/umitkaanusta/no-three-in-cube/blob/b4c494acd79c509dd2a609fa3306aeddcf0b7a1f/learnings/latin/main.tex), and [notes on the quadratic surface](https://github.com/umitkaanusta/no-three-in-cube/blob/1286649c8b69759567b7e69e3b6067cab9c7e2f4/a7/research/MULTIPLICATIVE.md#5-how-many-entries-must-be-missing-if-lines-wrap). Usta reports that Claude found the proofs in the manuscript and wrote it under his direction.
* **00sodj**, [*CubeDensity*](https://github.com/00sodj/no-three-in-line-3d-lean/tree/f182762ef1ba942775bd124080d81f0613e5e878/CubeDensity), revision `f182762`. The [repository description](https://github.com/00sodj/no-three-in-line-3d-lean/blob/f182762ef1ba942775bd124080d81f0613e5e878/README.en.md) credits OpenAI Codex with generating the formal developments and notes. The [Lean instructions](lean/README.md) identify which parts are reused or adapted.

These citations acknowledge the work this note builds on. They imply no involvement in preparing or endorsing this note. For general background see Pór and Wood, [*No-Three-in-Line-in-3D*](https://doi.org/10.1007/s00453-006-0158-9), and [OEIS A399138](https://oeis.org/A399138).

## Citing this note

*A lower bound for the no-three-in-line problem in the integer cube*. Research note, 29 December 2026. Project directed and published by Knut-Martin Rasmussen, with the mathematical work by OpenAI Codex and the AI contributions detailed above. Cite the [note](https://github.com/knutimon/no-three-in-line-cubes/tree/main/asymptotic) with the Git revision consulted. Please credit Usta and 00sodj directly when using their work.

The [v1.2.0 dataset](../README.md#finite-point-sets-for-sides-14-to-24) has its own citation and release history.
