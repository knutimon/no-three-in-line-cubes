# Checking the two cell tables

[Proof, Section 3](../PROOF.md#3-checking-the-finite-tables) · [Lean verification](../lean/README.md) · [Recorded output](checked.txt)

Use Python 3.9 or later with its standard library, a POSIX shell and `cmp`. From this directory run

```sh
sh check.sh
```

The script verifies both binary inputs by SHA-256. It computes the results with integer arithmetic and checks deliberately incorrect centres. Assertions must be enabled. A conflict here means that a candidate target cell is selected. This is a test of the sufficient cell criterion.

| Input | Bytes | Chosen cells | Pairs tested | In-range targets | Conflicts | Wrong centre | Conflicts there |
|---|---:|---:|---:|---:|---:|---|---:|
| [M = 20](tables/e_20_4.bin) | 48,000 | 74,661 | 5,376 | 9,099 | 0 | (2, 2, 2) | 1,480 |
| [M = 36](tables/e_36_8.bin) | 279,936 | 452,140 | 38,816 | 76,522 | 0 | (4, 4, 4) | 10,772 |

* [celler.py](celler.py) decodes the bits, enumerates pairs and projects the tetrahedra onto integer axes. [celler36.py](celler36.py) runs the same test with the second input. The byte index and bit order are specified in Section 3 of the proof.
* [decode.py](decode.py) reconstructs each input from its corresponding Lean numeral. Each reconstructed byte must match the supplied table.
* The [generators](generators) reproduce the two Lean numerals, offset lists and geometric coverage proof in `generated/`. The script compares the four generated files with the shipped Lean sources byte for byte. These scripts encode and check Claude's chosen tables. They do not search for tables.
* The [formal proof](../lean/README.md) checks the two numerals, geometry and implications in Lean. It can be built without running these Python programs.

The tables and initial construction are due to Anthropic Claude. OpenAI Codex and its subagents wrote this checker and the Lean extensions under Knut-Martin Rasmussen's direction. [Full credits and review status](../README.md#contributions-and-ai-disclosure).
