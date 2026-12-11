# Ryser's Odd-Order Latin Transversals: Mod-4 Z_2-Defect Dichotomy, Non-Abelian Group Mates, Order-7 Total-Sign-Nullity Wall, and Chvatal-Gomory LP Bound

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/ryser-latin-transversals
- **Repository:** https://github.com/mathdiscoveries/ryser-latin-transversals
- **License:** Apache-2.0

## Build and Check

`lake build` builds the default targets (`RyserTransversals`, `Challenge`, and `Solution`). To run the full advertised test and axiom audit suite (`Sanity.lean` and `Verify.lean`), also run the explicit module build and check commands below:

```bash
lake build
lake build RyserTransversals.Sanity RyserTransversals.Verify
lake env lean RyserTransversals/Verify.lean
```

## Prior Work and Antecedents

- **Herbert J. Ryser**, *"Neuere Probleme der Kombinatorik"* (Ryser (1967), Vortrage uber Kombinatorik, Oberwolfach, 69-91) — Formulated Ryser's Conjecture that every odd-order Latin square has a transversal, which remains open.
- **Leonhard Euler**, *"Recherches sur une nouvelle espece de quarres magiques"* (Euler (1782), Verh. Zeeuwsch Genootsch. Wetensch. Vlissingen 9, 85-239) — Classical obstruction to transversals on even cyclic Latin squares Z_{2k}, independently proved in cyclicSquare_even_no_transversal.
- **Lowell J. Paige**, *"A note on finite abelian groups"* (`doi:10.1090/s0002-9904-1947-08842-x`) — Bull. Amer. Math. Soc. 53 (1947), 590-593. Classical element-sum criterion for complete mappings in finite abelian groups; this package formalizes only the necessity/obstruction direction (the even-cyclic obstruction `cyclicSquare_even_no_transversal` and the general one-way zero-defect obstruction `delta_lemma_obstruction`), not the sufficiency converse for finite abelian groups.
- **Marshall Hall**, *"A combinatorial problem on abelian groups"* (`doi:10.1090/s0002-9939-1952-0050579-7`) — Proc. Amer. Math. Soc. 3 (1952), 584-587. Proved that a sequence $(a_1, \dots, a_n)$ in a finite abelian group $G$ of order $n$ satisfies $\sum_{i=1}^n a_i = 0$ if and only if there exist bijections $(b_1, \dots, b_n)$ and $(c_1, \dots, c_n)$ of $G$ realizing the prescribed differences $b_i - c_i = a_i$ for all $i$; specializing to $a_i = x_i$ (enumerating $G$) characterizes complete mappings / orthomorphisms when $\sum_{x \in G} x = 0$. This package formalizes only the necessity/obstruction direction (`cyclicSquare_even_no_transversal` and `delta_lemma_obstruction`), not Hall's general sufficiency theorem.
- **Marshall Hall Jr. and Lowell J. Paige**, *"Complete mappings of finite groups"* (`doi:10.2140/pjm.1955.5.541`) — Pacific J. Math. 5 (1955), 541-549. Established the complete-mapping (orthogonal-mate) theory for finite groups, including existence for all odd-order groups (abelian and non-abelian), and posed the Hall-Paige conjecture (later completed by Wilcox 2009, Evans 2009, and Bray-Cai-Cameron-Spiga-Zhang 2019); this formalization independently re-proves the odd-order group mate theorem in Lean and extends it with constructive heterogeneous block-extension and Frobenius-group witnesses.
- **Luis Goddyn and Kevin Halasz**, *"All group-based latin squares possess near transversals"* (`doi:10.1002/jcd.21701`, J. Combin. Des. 28(5) (2020), 358-365; arXiv:1905.07071) — Proved that every finite group Cayley table possesses a near transversal (a partial transversal of size $n - 1$). Combined with the classical even-cyclic obstruction $T(\mathbb{Z}_{2k}) = 0$, this determines $\nu(\mathbb{Z}_{2k}) = 2k - 1$ for every $k \ge 1$; this package certifies the even-cyclic upper bound $\nu(\mathbb{Z}_{2k}) \le 2k - 1$ (`C06`) and the concrete order-8 exact case $\nu(\mathbb{Z}_8) = 7$ (`C07`).
- **Henry B. Mann**, *"The Construction of Orthogonal Latin Squares"* (`doi:10.1214/aoms/1177731539`, Ann. Math. Statist. 13 (1942), 418-423) and *"On orthogonal Latin squares"* (`doi:10.1090/s0002-9904-1944-08127-5`, Bull. Amer. Math. Soc. 50 (1944), 249-257) — Classical subsquare, block, and congruence conditions on Latin square transversals, refined here to the exact odd-order mod-4 Z_2-defect dichotomy.
- **Ales Drapal and Tomas Kepka**, *"On a distance of groups and Latin squares"* (`Zbl 0697.05018`, Comment. Math. Univ. Carolin. 30 (1989), 621-626) — Early lower bounds on Hamming distances between distinct group tables and cyclic Latin squares.
- **Nicholas J. Cavenagh**, *"The size of the smallest Latin trade in a back circulant Latin square"* (`Zbl 1046.05015`, Bull. Inst. Combin. Appl. 38 (2003), 11-18) — Exact smallest Latin trade sizes on cyclic groups Z_5 (d = 8) and Z_7 (d = 9), re-certified in pure Lean kernel alongside the d < 2n translation reduction and cofactor-vanishing radii.
- **Brendan D. McKay, Jeanette C. McLeod, and Ian M. Wanless**, *"The number of transversals in a Latin square"* (`doi:10.1007/s10623-006-0012-8`) — Designs, Codes and Cryptography 40 (2006), 269-284. Exhaustive species classification and minimum transversal bounds up to order 9, including the order-9 few-transversal Latin square LS9fewtrans (whose exact count T = 68 is certified directly in pure-kernel Lean 4 here; class-wide order-9 minimality is cited from McKay-McLeod-Wanless 2006 and not proved in Lean).
- **Ian M. Wanless**, *"Transversals in latin squares: a survey"* (`doi:10.1017/cbo9781139004114.010`, Surveys in Combinatorics 2011, 403-437) — Survey of transversals in Latin squares, the Delta-lemma, Euler-Maillet obstructions, and Ryser's Conjecture.
- **Darcy Best and Ian M. Wanless**, *"Parity of transversals of Latin squares"* (`doi:10.5802/alco.103`, Algebraic Combinatorics 3(2) (2020), 539-557; arXiv:1912.11230) — Established the 4-type parity partition, the 4-point Walsh-Hadamard parastrophy signed-sum identity, and the 4 | T(L) total sign-nullity criterion, independently proved in pure-kernel Lean 4 here.
- **Judith Egan and Ian M. Wanless**, *"Latin squares with restricted transversals"* (`doi:10.1002/jcd.20297`, J. Combin. Des. 20(2) (2012), 124-141) — Contextual background on Latin squares with restricted transversals.
- **Richard H. Bruck**, *"Finite nets. II. Uniqueness and imbedding"* (`doi:10.2140/pjm.1963.13.421`, Pacific J. Math. 13 (1963), 421-457) — Conflict-structure bounds for partial transversals and finite nets.
- **Egon Balas and Matthew J. Saltzman**, *"Facets of the three-index assignment polytope"* (`doi:10.1016/0166-218x(89)90014-0`, Discrete Applied Mathematics 23 (1989), 201-229) and **George Appa, Dimitris Magos, and Ioannis Mourtos**, *"A new class of facets for the Latin square polytope"* (`doi:10.1016/j.dam.2005.09.014`, Discrete Applied Mathematics 154 (2006), 900-911) — Contextual polyhedral background motivating our independent rational Chvatal-Gomory multiplier certificates on Z_4.
- **Jon Lee**, *"The dimension of multi-index assignment polytopes and Latin-square transversal polytopes, via association schemes"* (`arXiv:2611.12780`, Nov 2026) — Contextual background on the dimension and affine tightness of multi-index assignment and Latin-square transversal polytopes.
- **Hyunwoo Lee**, *"Matching statistics in regular hypergraphs and applications"* (`arXiv:2611.17197`, Nov 2026) — Contextual background on partial transversal counts in Latin squares via regular hypergraph matching statistics.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts are reissued on each recertification, so their digests can differ from the printed ones.
