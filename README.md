# Ryser's Odd-Order Latin Transversals: Mod-4 Z_2-Defect Dichotomy, Non-Abelian Group Mates, Order-7 Total-Sign-Nullity Wall, and Chvatal-Gomory LP Bound

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/ryser-latin-transversals
- **Repository:** https://github.com/mathdiscoveries/ryser-latin-transversals
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **Herbert J. Ryser**, *"Neuere Probleme der Kombinatorik"* (Ryser (1967), Vortrage uber Kombinatorik, Oberwolfach, 69-91) — Formulated Ryser's Conjecture that every odd-order Latin square has a transversal, which remains open.
- **Leonhard Euler**, *"Recherches sur une nouvelle espece de quarres magiques"* (Euler (1782), Verh. Zeeuwsch Genootsch. Wetensch. Vlissingen 9, 85-239) — Classical obstruction to transversals on even cyclic Latin squares Z_{2k}, independently proved in cyclicSquare_even_no_transversal.
- **Lowell J. Paige and Marshall Hall Jr.**, *"A note on finite abelian groups / A combinatorial problem on abelian groups"* (Paige (1947), Bull. AMS 53, 590-593; Hall (1952), Proc. AMS 3, 584-587) — Sum-of-entries criterion for transversals in finite abelian groups (independently proved in cyclicSquare_even_no_transversal and generalized in delta_lemma_obstruction).
- **Henry B. Mann**, *"On orthogonal Latin squares"* (Mann (1942), Bull. AMS 48, 223-227; Mann (1944), Bull. AMS 50, 249-257) — Classical block and Z_2-defect inequalities for Latin square transversals, refined here to the exact odd-order mod-4 dichotomy.
- **Ales Drapal, Tomas Kepka, and Nicholas J. Cavenagh**, *"Group distances of Latin squares / Minimal defining sets and Latin trades"* (Drapal & Kepka (1989), Comment. Math. Univ. Carolin. 30, 621-626; Cavenagh (2003), Discrete Math. 266, 139-151) — Minimum Latin trade sizes on cyclic groups Z_5 (d = 8) and Z_7 (d = 9), re-certified in pure Lean kernel alongside the d < 2n translation reduction and cofactor-vanishing radii.
- **Brendan D. McKay, Jeanette C. McLeod, and Ian M. Wanless**, *"The number of transversals in a Latin square"* (`doi:10.1007/s10623-006-0012-8`) — Designs, Codes and Cryptography 40 (2006), 269-284. Exhaustive species classification and minimum transversal bounds up to order 9, including the order-9 extremal few-transversal Latin square LS9fewtrans (T = 68) certified directly in pure-kernel Lean 4 here.
- **Darcy Best and Ian M. Wanless**, *"Transversals in Latin squares: A survey / Counting transversals via parastrophy signed sums"* (Wanless (2011), Surveys in Combinatorics, 403-437; Best & Wanless (2020), Algebr. Comb. 3(6), 1375-1391 (arXiv:1912.11230)) — Established the 4-type parity partition, the 4-point Walsh-Hadamard parastrophy signed-sum identity, the 4 | T(L) total sign-nullity criterion, and the order-7 and order-9 extremal squares LS7mu and LS9fewtrans independently proved here.
- **Richard H. Bruck, Egon Balas, Matthew J. Saltzman, George Appa, et al.**, *"Finite nets II: Uniqueness and imbedding / Polyhedral structure of the 3-index assignment polytope"* (Bruck (1963), Pacific J. Math. 13, 421-457; Balas & Saltzman (1989), Discrete Appl. Math. 23, 201-229; Appa, Magos & Mourtos (2006), Discrete Optim. 3, 297-315) — Conflict-graph clique bounds and 3-index assignment / Latin-square transversal polyhedra extended here with exact rational Chvatal-Gomory multiplier certificates on Z_4.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files; `READER_CHECKSUMS.json` maps each modified file to the reader copy supplied here.
