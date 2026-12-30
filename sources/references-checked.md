# Places that quote the theorems of Hall (1952) and Mann (1944)

Two original papers were not read:

- M. Hall, *A combinatorial problem on abelian groups*, Proc. Amer. Math. Soc. 3 (1952), 584–587 (`hall1952`).
  Its theorem is taken from Theorem 2.1 of Chapelier-Laget, Gerber, Jacon and Lecouvey, where Γ is a finite
  abelian group of order n.
- H. B. Mann, *On orthogonal Latin squares*, Bull. Amer. Math. Soc. 50 (1944), 249–257 (`mann1944`). Its
  theorem is taken from Theorem 1 of Parker and Somer, whose Lemma 2 gives the parity of the number of special
  cells on a transversal.

```json
{
  "standard": "cited-places v1",
  "places": [
    {
      "key": "chapelierlaget2026",
      "place": "Theorem 2.1",
      "opened": "https://arxiv.org/abs/2603.22256",
      "edition": "Nathan Chapelier-Laget, Thomas Gerber, Nicolas Jacon and Cédric Lecouvey, Entropy of affine permutations and universality of affine atomic lengths, arXiv:2603.22256v1, p. 10",
      "words": "Theorem 2.1 ([Hal52]). Let d_1, d_2, . . . , d_n ∈ Γ (not necessarily all distinct). The following two statements are equivalent: 1. There exists a permutation of Γ σ = (a_1 a_2 . . . a_n; b_1 b_2 . . . b_n) such that b_i − a_i = d_i for all i = 1, 2, . . . , n. The vector d = (d_1, d_2, . . . , d_n) is called the D-vector of σ. 2. ∑_{i=1}^n d_i = 0."
    },
    {
      "key": "parkersomer1988",
      "place": "Theorem 1",
      "opened": "https://doi.org/10.4153/CMB-1988-059-7",
      "edition": "E. T. Parker and Lawrence Somer, A partial generalization of Mann's theorem concerning orthogonal Latin squares, Canad. Math. Bull. 31(4) (1988), p. 410",
      "words": "THEOREM 1 (Mann). Let t ≧ 2 and let L be a Latin square of order 4t + 2 with a square subarray consisting of 2t + 1 rows and 2t + 1 columns in which all entries are from a set of 2t + 1 elements except for t or less of the cells. Then there is no Latin square orthogonal to L."
    },
    {
      "key": "parkersomer1988",
      "place": "Lemma 2",
      "opened": "https://doi.org/10.4153/CMB-1988-059-7",
      "edition": "E. T. Parker and Lawrence Somer, A partial generalization of Mann's theorem concerning orthogonal Latin squares, Canad. Math. Bull. 31(4) (1988), p. 411",
      "words": "LEMMA 2. Let L, S_1, S_2, S_3, and S_4 be defined as in Lemma 1. Let a_1, a_2, . . . , a_{2t+1}, b_1, b_2, . . . , b_{2t+1} be a permutation of the elements 1, 2, . . . , 4t + 2. Suppose S_1 and S_4 both have k special cells with respect to the elements a_1, a_2, . . . , a_{2t+1}, and S_2 and S_3 both have k special cells with respect to the elements b_1, b_2, . . . , b_{2t+1}. Let T be a transversal of L. Then T contains an odd number of special cells."
    }
  ]
}
```
