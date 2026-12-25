# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation script for Ryser's transversal manuscript. | not named in the text | 37 s |
| `paper/figures/make_figures.py` | Generate publication-quality 300-DPI figures for the manuscript. | not named in the text | 22 s |
| `paper/verifiers/__init__.py` | Self-contained exact combinatorial and polyhedral verifiers. | not named in the text | not run for this page |
| `paper/verifiers/ryser_certificates.py` | Self-contained zero-float certificates for Ryser's transversal problem. | Sections 2, 9 | 1 s |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy, verifiers.

## Which statement rests on which program

The classification of all Latin squares of orders 1 to 7 up to symmetry (Section 9 of the paper, with 147 main classes and 564 isotopy classes at order 7, and the numbers of classes without a transversal) rests on `verifiers/ryser_certificates.py`; `compute.py` calls it and writes the paper's numbers.

## What was run again

On 25 December 2026 both programs ran again, on two machines, and all numbers were equal to the recorded ones.

These files belong to the edition 2026-12-12-v5 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `fd5a7ff1555bcccd1b9e9485f222305eae8ae9393d546905a79f8c9fdde02022`; of this copy: `95548d8874fabb7a0e33877980efd54a395d7a40ffee386f438fd00353ac68cc`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
