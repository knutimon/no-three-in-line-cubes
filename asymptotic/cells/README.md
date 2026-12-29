# Shifted cells for the no-three-in-line problem in the integer cube

**Research note · 29 December 2026 · [Version 1.0.0](https://github.com/knutimon/no-three-in-line-cubes/releases/tag/cells-v1.0.0)**

**This work was produced primarily by AI (OpenAI Codex and Anthropic Claude) under the direction of Knut-Martin Rasmussen. It has not been peer reviewed.** [Contributions and prior work](#contributions-and-ai-disclosure)

[Read the proof](PROOF.md) · [PDF, 5 pages](shifted-cells.pdf) · [Lean statement](lean/Bound36.lean) · [Reproduce the proof](lean/README.md) · [Check the tables](checks/README.md)

## Result

Let $a(n)$ be the largest number of points in $\lbrace 0,\ldots,n-1\rbrace^3$ with no three distinct points on a straight line in real space. The condition includes every direction and any spacing. We prove

$$
\liminf_{n\to\infty}\frac{a(n)}{n^2}\ge \frac{113035}{104544}=1.0812193908\ldots
$$

In particular, for **every sufficiently large integer** $n$ there is a set of size at least $1.081219 n^2$. The proof does not specify a starting value for $n$. The optimal constant and the existence of a limit remain open in this work.

## How the construction works

Start with a quadratic surface modulo a prime $p$. Any three collinear integer points above it would include a pair with the same residue. Two copies of that residue determine a reflection that constrains where a third point can lie.

Divide the space into small tetrahedra. A table chooses which copies to keep. Positioning the grid relative to an exact centre lets us check the reflection on entire open tetrahedra. A common integer translation at the end places all the points inside the cube. The same finite check then works for arbitrarily large primes.

Each of the $N$ chosen cells contributes at least $p^2/(6M^3)-o(p^2)$ points. Here $M$ is the number of subdivisions per period in one coordinate and $L$ is the side in cell units. Taking $p/n$ close to $M/L$ gives the lower bound $N/(6ML^2)$.

| Subdivisions $M$ | Side $L$ | Chosen cells $N$ | Lower bound | Lean theorem |
|---:|---:|---:|---:|---|
| 20 | 24 | 74,661 | $24887/23040$ | [Cube.bound20](lean/Bound20.lean) |
| 36 | 44 | 452,140 | $113035/104544$ | [Cube.bound36](lean/Bound36.lean) |

The [earlier construction for 23983/22308](https://github.com/knutimon/no-three-in-line-cubes/tree/260b7f71338bb9a15eb6f82b688e728f1174c71f/asymptotic) is preserved separately. The cell proof builds directly on CubeDensity.

## What was verified

* **Lean 4.36.0** proves the finite checks, the exclusion of every collinear triple, the count and the passage to all large sides. The [general theorem](lean/TileTheorem.lean) applies to any table satisfying its stated conditions. The two explicit bounds require no additional hypotheses. The [axiom report](lean/build-excerpt.txt) lists only the standard axioms. A [second pass](lean/replay.txt) used the same Lean kernel to recheck CubeDensity and the 21 extension modules together.
* **Independent computation** checked the two tables using integer geometry. Both had zero conflicts. Deliberately changing the centres produced 1,480 and 10,772 conflicts. The [scripts](checks/README.md) also recover both tables byte for byte from the Lean numerals. The Lean results do not require trusting Python.
* **The kernel checks the formal statements.** The English exposition, credit assignments and historical context remain open to scrutiny. No claim of priority is made.

## Contributions and AI disclosure

**Knut-Martin Rasmussen** directed the project, set the objective and verification requirements, and authorized publication. No personal verification of the mathematics by Rasmussen is claimed.

**Anthropic Claude** developed the shifted centre and cell rules, produced the two tables and supplied the proof sketch and initial checking programs.

**OpenAI Codex (GPT-6) and its subagents** worked out the exact grid placement and final translation, wrote the computer-assisted proof, produced an independent checker, developed and ran the Lean formalization, and prepared the English note, PDF and release. A separate agent examined the written argument and independently checked the smaller table. Another reading compared the formal statements and the English account with the underlying problem and proof.

**Google Antigravity** with the model selection `gemini-4-neon-xhigh` separately reviewed the argument for $M=20$, conditional on the finite computation. Its feedback informed clarifications in the proof. The larger table was subsequently checked with the same general argument and its own Lean certificate.

### Mathematical sources

* **Umit Kaan Usta**, [*Partial Latin squares with no three collinear points*](https://github.com/umitkaanusta/no-three-in-cube/blob/b4c494acd79c509dd2a609fa3306aeddcf0b7a1f/learnings/latin/main.tex#L35-L51), for the finite-field surface. Usta credits Claude with finding the proofs in his manuscript and writing it under his direction.
* **00sodj**, [*CubeDensity*](https://github.com/00sodj/no-three-in-line-3d-lean/tree/f182762ef1ba942775bd124080d81f0613e5e878/CubeDensity), for the $103/96$ construction, scaling, lifts, reflections, distribution estimate and prime argument. We reuse the definitions and results in the pinned [Lean source](https://github.com/00sodj/no-three-in-line-3d-lean/blob/f182762ef1ba942775bd124080d81f0613e5e878/CubeDensity/CubeDensity.lean). The [upstream account](https://github.com/00sodj/no-three-in-line-3d-lean/blob/f182762ef1ba942775bd124080d81f0613e5e878/README.en.md) credits OpenAI Codex.

These references acknowledge prior work. They imply no endorsement of this note.

## Suggested citation

*Shifted cells for the no-three-in-line problem in the integer cube*. Research note, 29 December 2026, [cells-v1.0.0](https://github.com/knutimon/no-three-in-line-cubes/releases/tag/cells-v1.0.0). Directed by Knut-Martin Rasmussen. Produced primarily by OpenAI Codex and Anthropic Claude. Not peer reviewed. Please cite Usta and 00sodj directly when using their work. The repository's root citation concerns the separate finite dataset.
