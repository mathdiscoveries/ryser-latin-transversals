# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation script for Ryser's transversal manuscript. | not named in the text | 41 s |
| `paper/figures/make_figures.py` | Generate publication-quality 300-DPI figures for the manuscript. | not named in the text | 2 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |
| `paper/verifiers/__init__.py` | Self-contained exact combinatorial and polyhedral verifiers. | not named in the text | not run for this page |
| `paper/verifiers/ryser_certificates.py` | Self-contained zero-float certificates for Ryser's transversal problem. | Sections 2, 9 | used by `compute.py` |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| Exhaustive orbit–stabilizer classification of all `1, 1, 1, 2, 2, 12, 147` main classes and `1, 1, 1, 2, 2, 22, 564` isotopy classes for $1 \le n \le 7$, reproducing all `16,942,080` reduced order-7 Latin squares and the exact orbit sum `61,479,419,904,000` labeled order-7 squares (with `90` odd vs. `57` even $T$ and `93 / 147` bachelor classes at $n = 7$, and `6 / 12` transversal-free classes at $n = 6$), is verified in audited zero-float integer/rational Python (`certificates/m1_verify.py`, `certificates/m1_receipt.json` SHA-256 `ac62b223ba563034b5f9f5933f843e660803cce2c212990c85a4d8135c55b1d7`); no pure-kernel order-7 full-space generator/canonizer or decomposed certificate for all `16,942,080` reduced squares is implemented in this Lean package, while representative finite witnesses (Propositions 54–56) and isotopy / $S_3$ parastrophy invariance (Lemmas 51–53) are proved unconditionally in Lean 4. | Written proof. Unformalized at compute scale: generating and canonizing all 16,942,080 reduced order-7 Latin squares into 147 main classes (orbit sum 61,479,419,904,000 labeled squares) and computing their transversal spectra is not implemented as a pure-kernel generator or decomposed certificate in this Lean package. Verified in audited zero-float Python (certificates/m1_verify.py, certificates/m1_receipt.json SHA-256 ac62b223ba563034b5f9f5933f843e660803cce2c212990c85a4d8135c55b1d7). Lean proves representative witnesses (Propositions 54-56) and isotopy/parastrophy invariance (Lemmas 51-53). | `m1_verify.py`, not in this folder (Exact Python enumeration) |
| Large-order exact meet-in-the-middle dynamic programming transversal counts for the order-11 witness `LS11fewtrans` ($n = 11$, $T = 778$; upper bound recorded by R. Bean on OEIS A091323, Sep 2026, alongside the McKay–McLeod–Wanless transversal-data archive) and R. Bean’s Sep 2026 order-13 square ($T = 11{,}744$, OEIS A091323) are verified in audited zero-float Python (`certificates/m1_verify.py`, `certificates/m1_receipt.json` SHA-256 `ac62b223ba563034b5f9f5933f843e660803cce2c212990c85a4d8135c55b1d7`). Direct permutation enumeration spans $11! = 39{,}916{,}800$ permutations at $n = 11$ (5/6-row MITM split with up to `55,440` and `332,640` ordered partial column choices before symbol pruning) and $13! = 6{,}227{,}020{,}800$ permutations at $n = 13$ (6-row MITM boundary up to $\binom{13}{6}^2 = 2{,}944{,}656$ column/symbol mask pairs); this package’s direct backtracking counter (sharded at depth 2 for $n = 9$ in Proposition 46) has not been scaled or replaced by a verified MITM/decomposed kernel certificate at $n = 11$ or $n = 13$. The order-9 extremal witness `LS9fewtrans` ($T = 68$, Proposition 46), $\nu(\mathbb{Z}_8) = 7$ (Lemma 7 and Proposition 8), and all distance-9 $\mathbb{Z}_7$ trades (Proposition 44, accompanied by pure-kernel `Nodup` distinctness of all 66 reduced grids) are all proved unconditionally in pure-kernel Lean 4. | Written proof. Unformalized at compute scale: exact transversal counts at n = 11 (11! = 39,916,800 permutations; 5/6-row MITM split up to 55,440 / 332,640 choices) and n = 13 (13! = 6,227,020,800 permutations; 6-row MITM boundary up to 2,944,656 mask pairs) have not been scaled or replaced by a verified MITM/decomposed pure-kernel certificate here (no kernel benchmark at n = 11 or 13 has been run). Verified in audited zero-float Python (certificates/m1_receipt.json SHA-256 ac62b223ba563034b5f9f5933f843e660803cce2c212990c85a4d8135c55b1d7). Order-9 LS9fewtrans (T = 68, Proposition 46), nu(Z_8) = 7 (Lemma 7 and Proposition 8), and all d = 9 Z_7 trades (Proposition 44) are proved unconditionally in pure-kernel Lean 4. | `m1_verify.py`, not in this folder (Exact Python enumeration) |
| Exhaustive sweep over all `147` order-7 main-class representatives proving that only the `2` main classes represented by $W_{24}$ and $W_{16}$ achieve total sign-nullity $(S_{rc}, S_{rs}, S_{cs}) = (0, 0, 0)$ (plus `2` single-zero classes and `0` two-zero classes) is verified in `certificates/m1_verify.py` (`certificates/m1_receipt.json` SHA-256 `ac62b223ba563034b5f9f5933f843e660803cce2c212990c85a4d8135c55b1d7`) because completeness depends on Proposition 45’s partition of all `16,942,080` reduced order-7 squares into `147` main classes plus signed-transversal evaluation over `7! = 5,040` permutations per class (`740,880` permutations total) and no complete `147`-class kernel enumeration or decomposed uniqueness certificate is implemented in this package; both witnesses (Propositions 54–55) and the general Walsh–Hadamard $4 \mid T(L)$ theorem (Lemma 48, Theorem 49, and Corollary 50) are proved unconditionally in Lean 4. | Written proof. Unformalized at compute scale: uniqueness of the 2 total sign-null main classes depends on Proposition 45 complete 147-class partition of 16,942,080 reduced order-7 squares plus signed-transversal evaluation over 7! = 5,040 permutations per class (740,880 permutations total), with no complete 147-class kernel enumeration or decomposed uniqueness certificate implemented here. Verified in certificates/m1_verify.py (certificates/m1_receipt.json SHA-256 ac62b223ba563034b5f9f5933f843e660803cce2c212990c85a4d8135c55b1d7). Lean proves both witnesses (Propositions 54-55) and the 4 \| T(L) criterion (Lemma 48, Theorem 49, Corollary 50), not the uniqueness. | `m1_verify.py`, not in this folder (Exact Python enumeration) |

The paper lists these external checks.

- `m1_verify.py`, not in this folder checks the hypothesis Census through order 7, order-7 sign-null classes and counts for the two squares of orders 11 and 13.

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. The `numbers.json` that they gave is the copy here, not the original that Checksums names beside it. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
The timed runs used Python 3.11.2.
The Python import scan found matplotlib, numpy.

These files belong to the edition 2026-12-31-v7 of the paper.
<!-- One edition, two numbers: readers count the editions that were published, the folder below is numbered by draft. -->
<!-- edition folder 2026-12-31-v10 -->

## Checksums

`SHA256SUMS` covers the files that were laid into this folder and its subfolders for the paper, except this `README.md` and `SHA256SUMS` itself. A file here that it does not list comes with the Lean package. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `fd5a7ff1555bcccd1b9e9485f222305eae8ae9393d546905a79f8c9fdde02022`; of this copy: `95548d8874fabb7a0e33877980efd54a395d7a40ffee386f438fd00353ac68cc`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and where no path is given the output goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
