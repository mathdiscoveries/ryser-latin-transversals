# Formalization Scope and Irreducible Barriers (`ryser-latin-transversals`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

All **5 of 5** structural theorem families in the companion claim ledger (`https://mathdiscoveries.org/results/ryser-latin-transversals`)
(universal odd-order $\Delta$-lemma no-go and mod-4 $\mathbb{Z}_2$-defect dichotomy; odd-order
group orthogonal mates and heterogeneous block extensions; intercalate turn law and exact
$\mathbb{Z}_5$/$\mathbb{Z}_7$ trade and cofactor radii; Best–Wanless Walsh–Hadamard
sign-nullity wall; and conflict-clique LP collapse and $\mathbb{Z}_4$ Chvátal–Gomory hierarchy)
together with foundational cyclic parity, $\nu(\mathbb{Z}_8) = 7$, all distance-$9$ $\mathbb{Z}_7$
trades ($T = 19$ with an internal zero-cofactor cell, backed by the exact pure-kernel census
of all 66 reduced distance-9 squares combining `fullTrade_mem_enumReducedTrades`,
`z7_enumReducedTrades_d9_count_and_no_cofactor00_vanish`, and `z7_enumReducedTrades_d9_sound`), exact Chvátal rank $2$ of $\sum_{S_9} x \le 2$ over
$P_{\mathrm{line}}(\mathbb{Z}_4)$ (violated at $27/13 > 2$ on full $\mathrm{CG}_1(P_{\mathrm{line}}(\mathbb{Z}_4))$
and valid on $\mathrm{CG}_2(P_{\mathrm{line}}(\mathbb{Z}_4))$), the concrete order-$9$ witness
`LS9fewtrans` (exact count $T = 68$; class-wide minimality cited from McKay–McLeod–Wanless 2006, not proved in Lean), and orthogonal-mate Hamming bounds are
completely proved in pure-kernel Lean 4 (`0` `sorry`, `0` `admit`, `0` `native_decide`,
standard axioms `{propext, Classical.choice, Quot.sound}` only) and exposed in
`Challenge.lean` / `comparator.json` (**70 compared theorems**, `70/73` total claims, all unconditional).

Within the 73-claim ledger (`70/73` proved in pure-kernel Lean 4), the three computational
censuses in Section 2 (`E1`–`E3`) are the only unformalized ledger entries (each classified as
`tier: written` and `outside_lean_class: external_compute_scale` in the companion preprint trust boundary, and supported by the bundled zero-float Python verifier `certificates/m1_verify.py`,
`certificates/charter_check.py`, and `certificates/m1_receipt.json` alongside the companion verifier at `https://mathdiscoveries.org/results/ryser-latin-transversals`). Section 1
records the open status of Ryser's Conjecture, and Section 3 records supplemental finite
computations and cited literature bounds mentioned alongside Lean-proved theorems that lie outside
the current Lean certificate.

---

## 1. Open Problem Context: Ryser's Conjecture (Odd-Order Transversal Existence)

- **Statement (conventional name: Ryser's Conjecture):** Every odd-order Latin square has at least
  one full transversal ($T(L) \ge 1$).
- **Historical note:** In his 1967 Oberwolfach paper (*Neuere Probleme der Kombinatorik*,
  translated in Best & Wanless, `arXiv:1801.02893`, 2018), Ryser stated this open odd-order
  existence conjecture; it is distinct from the stronger transversal-parity conjecture
  $T(L) \equiv n \pmod 2$ later attributed to that paper in parts of the literature
  (Balasubramanian 1990 proved that every Latin square of positive even order $n$ has an even
  number of transversals, and the odd half of the conjecture fails for orders $n \ge 7$, e.g.,
  `n7TotalNullWit24` with $T = 24$, `n7TotalNullWit16` with $T = 16$, and `n7EvenPos` with
  $T = 30$; Best & Wanless show that only the odd-order existence conjecture appears in
  Ryser 1967).
- **Status:** Open for general odd orders $n$ as of 2026 (known exhaustively for odd $n \le 9$;
  Montgomery, `arXiv:2310.19779`, 2023, proved that for all sufficiently large orders $n$ — even
  or odd — every $n \times n$ Latin square contains a partial transversal of size $n - 1$,
  settling the Ryser–Brualdi–Stein conjecture for large even $n$ while full transversals of size
  $n$ remain open for general odd $n$).
- **Role in this package:** Neither Ryser's Conjecture nor its negation is asserted, assumed,
  or proved. Every one of the `70` compared theorems in `Challenge.lean` is an unconditional
  structural theorem, barrier theorem, or certified finite witness.

---

## 2. `external_compute_scale` (`tier: written`): Exhaustive Computational Censuses

Supported by the zero-float integer/rational Python verifier bundled in this package
(`certificates/m1_verify.py` with sibling helper `certificates/charter_check.py` and deterministic
receipt `certificates/m1_receipt.json`, SHA-256
`ac62b223ba563034b5f9f5933f843e660803cce2c212990c85a4d8135c55b1d7`) alongside the companion verifier at `https://mathdiscoveries.org/results/ryser-latin-transversals` (classified
`written` / `external_compute_scale` in the companion preprint trust boundary; not re-executed in the
Lean kernel):

1. **Complete $1 \le n \le 7$ orbit–stabilizer enumeration (`Census 1`):**
   - Exhaustive classification of all `1, 1, 1, 2, 2, 12, 147` main classes and
     `1, 1, 1, 2, 2, 22, 564` isotopy classes for $1 \le n \le 7$, reproducing all
     `16,942,080` reduced order-7 squares and the exact orbit sum `61,479,419,904,000` labeled
     order-7 squares, plus transversal/bachelor statistics (`90` odd vs. `57` even $T$ and
     `93 / 147` bachelor classes at $n = 7$; `6 / 12` transversal-free classes at $n = 6$).
   - **What IS in pure-kernel Lean 4:** Representative finite benchmark witnesses
     (`kleinFourSquare`, `n5NonGroup`, `n7LS7mu`, `n7Flip1`, `n7EvenPos`) are certified directly
     in `finite_witnesses_le7_certified`, alongside exact isotopy and $S_3$ parastrophy
     invariance (`isotopy_preserves_transversalCount_and_abs_sums`,
     `transpose_preserves_transversalCount_and_swaps_sums`,
     `rowSymConj_preserves_transversalCount_and_swaps_sums`).
   - **Workload and current implementation boundary:** Exhaustively generating and canonizing all
     `16,942,080` reduced order-7 Latin squares into `147` main classes and computing
     automorphism stabilizers and full transversal spectra is a large finite enumeration workload
     not implemented in this Lean package (no pure-kernel order-7 full-space generator/canonizer
     or decomposed certificate has been built or benchmarked here), so Census 1 remains reported
     externally by the companion exact integer/rational Python verifier.

2. **Uniqueness across all 147 order-7 main classes for total sign-nullity (`Census 2`):**
   - Exhaustive sweep over all `147` order-7 main-class representatives proving that exactly `2`
     main classes achieve $(S_{rc}, S_{rs}, S_{cs}) = (0, 0, 0)$ (and `2` additional classes
     have a single vanishing signed sum).
   - **What IS in pure-kernel Lean 4:** Both total sign-nullity witnesses (`n7TotalNullWit24`
     with $T = 24$, $t = (6, 6, 6, 6)$, `0` bachelor cells, `15` intercalates; `n7TotalNullWit16`
     with $T = 16$, $t = (4, 4, 4, 4)$, `3` bachelor cells, `16` intercalates) and the general
     Walsh–Hadamard $4 \mid T(L)$ theorem (`best_wanless_walsh_hadamard`,
     `total_sign_null_dvd_four`) are proved unconditionally in pure kernel.
   - **Workload and current implementation boundary:** Uniqueness depends on Census 1's complete
     partition of all `16,942,080` reduced order-7 squares into `147` main classes plus
     signed-transversal evaluation over `7! = 5,040` column permutations per representative
     (`740,880` permutations total). Because no complete `147`-class kernel enumeration or
     decomposed uniqueness certificate is implemented in this package, Census 2 remains reported
     externally by the companion Python verifier.

3. **Large-order Meet-in-the-Middle DP certifications at $n = 11, 13$ (`Census 3`):**
   - Exact MITM DP transversal counts for the order-11 witness `LS11fewtrans` ($n = 11$, $T = 778$;
     upper bound $t_{\min}(11) \le 778$ recorded by R. Bean on OEIS A091323, Sep 2026, alongside the
     McKay–McLeod–Wanless transversal-data archive) and R. Bean's order-13 square ($n = 13$,
     $T = 11{,}744$, OEIS A091323, Sep 2026).
   - **What IS in pure-kernel Lean 4:** All three previously bundled smaller items are now proved
     unconditionally in pure-kernel Lean 4: (a) the concrete order-9 witness `LS9fewtrans`
     (exact count $T = 68$; class-wide minimality cited from McKay–McLeod–Wanless 2006, not proved in Lean; compared theorem `ls9FewTrans_transversalCount_eq_68`,
     proved via depth-2 sharded backtracking under default kernel limits with zero `set_option`),
     (b) for every $k \ge 1$,
     $T(\mathbb{Z}_{2k}) = 0$, $\nu(\mathbb{Z}_{2k}) \le 2k - 1$, and exact $\nu(\mathbb{Z}_8) = 7$
     (`cyclicSquare_even_no_transversal`, `cyclicSquare_even_partialTransversal_card_le`,
     `cyclicSquare8_nu_eq_seven`), and (c) $T(L) = 19$ together with an internal changed
     zero-cofactor cell $S_{cs}^{(r,c)}(L) = 0$ (hence $7 \mid S_{cs}^{(r,c)}(L)$)
     for every order-7 Latin square $L$ at Hamming distance $9$ from $\mathbb{Z}_7$
     (proved in Lean via three affine $\mathbb{Z}_7$-autotopism orbit representatives; compared
     theorems `z7_perturbation_and_cofactor_radii` and
     `z7_d9_all_t19_and_internal_cofactor_zero`, backed by verified internal library theorem
     `z7_enumReducedTrades_d9_count_and_no_cofactor00_vanish` certifying all `66` pairwise
     distinct reduced distance-9 trade grids (`((enumReducedTrades 7 9).map (applyTrade 7)).Nodup`)
     and $7 \nmid S_{cs}^{(0,0)}$ on every entry directly in pure kernel).
   - **Workload and current implementation boundary:** Direct permutation enumeration spans
     $11! = 39{,}916{,}800$ permutations at $n = 11$ (a `5`/`6`-row MITM split has up to
     `55,440` and `332,640` ordered partial column choices before symbol pruning) and
     $13! = 6{,}227{,}020{,}800$ permutations at $n = 13$ (a `6`-row MITM boundary has up to
     $\binom{13}{6}^2 = 2{,}944{,}656$ column/symbol mask pairs). This package's direct
     backtracking counter (`enumTransAux` / `countTransFn`, sharded at depth 2 for $n = 9$ in
     `C70`) has not been scaled or replaced by a verified MITM/decomposed pure-kernel certificate
     at $n = 11$ or $n = 13$ (no kernel resource benchmark for a decomposed $n = 11$ or $n = 13$
     certificate has been run here), so these two larger counts remain reported externally by
     exact integer MITM DP in the companion Python verifier.

---

## 3. Supplemental Computations and Literature Bounds Outside the Current Lean Certificate

In addition to the three unformalized ledger entries `E1`–`E3` above, two narrower
supplemental facts cited alongside Lean-proved theorems are not certified by Lean declarations
in this package:

1. **Order-7 distance-9 affine-orbit disjointness and cardinalities (alongside `C67`):**
   Pure-kernel Lean 4 certifies the exact census of `66` reduced distance-9 order-7 Latin squares
   around $\mathbb{Z}_7$ by combining completeness (`fullTrade_mem_enumReducedTrades`), length `66` /
   pairwise distinct reconstructed grids / $7 \nmid S_{cs}^{(0,0)}$
   (`z7_enumReducedTrades_d9_count_and_no_cofactor00_vanish`), and soundness
   (`z7_enumReducedTrades_d9_sound`, proving every generated grid in `enumReducedTrades 7 9`
   reconstructs a genuine reduced order-7 Latin square at exact Hamming distance `9`),
   together with `z7_d9_all_t19_and_internal_cofactor_zero` (mapping each reduced grid via an
   explicit affine $\mathbb{Z}_7$-autotopism witness to one of three representatives `L7_d9_red`,
   `L7_d9_orb1`, `L7_d9_orb2` to prove $T(L) = 19$ and an internal changed zero-cofactor cell
   across all distance-9 $\mathbb{Z}_7$ trades). Pairwise disjointness of those three affine
   orbits, their full affine orbit sizes of `98` grids each (`294` distinct distance-9 squares
   total), and the reduced-grid split of `24`, `24`, and `18` are supplemental finite
   enumerations outside the current Lean certificate.
2. **Class-wide order-9 minimality of `LS9fewtrans` (alongside `C70`):**
   Pure-kernel Lean 4 certifies the exact count `transversalCount ls9FewTrans = 68` for
   Wanless's concrete order-9 square; class-wide minimality across all order-9 Latin squares is
   cited from McKay–McLeod–Wanless (2006) and is not proved in Lean.
