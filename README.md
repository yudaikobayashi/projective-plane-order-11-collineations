# Planes of order 11 with a collineation of order 5 or 19, and a rank condition for cyclic homology groups of prime order

**Theorem 1.** Let Π be a projective plane of order 11 with a collineation σ of order 5 whose fixed points are exactly the three vertices of a triangle. Then Π is Desarguesian.

**Corollary 1.** A projective plane of order 11 with a collineation of order 5 is Desarguesian.

This combines Theorem 1 with two known results: by Ho and Moorhouse (1985), a collineation of order 5 of a plane of order 11 is either triangular or a homology; by Matulić-Bedenić (1985, Theorem A), a plane of order 11 with a homology of order 5 is Desarguesian. §5.1 gives an independent recomputation of the homology case.

**Theorem 2.** A projective plane of order 11 with a collineation of order 19 is Desarguesian.

**Theorem 3.** Let p be a prime and Π a projective plane of order p. Suppose that Π has a cyclic group H of order p − 1 of homologies with centre O and axis ℓ∞ (O ∉ ℓ∞). Define the codes R_j of length p + 1 as in §4. If R_j is an MDS code for some j with gcd(j, p − 1) = 1, then Π is Desarguesian.

**Corollary 3.** In a non-Desarguesian plane as in Theorem 3, some set of at most (p + 1)/2 parallel classes of the affine plane Π ∖ ℓ∞ carries a non-trivial relation over F_p.

**Status.**

- Theorem 1: computer proof. Two programs were written independently, with different searches. Both find 4 completions, and all of them are Desarguesian.
- Theorem 2: computer proof. One program lists the orbit matrices. A second program (a SAT solver) lifts them to planes. Controls: small cases with a known answer, and order 9 with a collineation of order 13, where the method finds both the Desarguesian plane and the Hughes plane. An earlier, invalid attempt is described in §3.4.
- Theorem 3: proof by hand (§4). It uses a theorem of Ball (2012). The formulas used in the proof were also checked by computer: on all nets of this kind of orders 5 and 7, and on those of order 11 with at most 6 classes.

Not peer reviewed, not formalised. Derivations and programs were made by AI (Claude, Anthropic) under the author's direction.

We do not claim that the theorems are new. See §8. The results do not decide whether a non-Desarguesian plane of order 11 exists.

§5 and §6 contain computations whose results are known or follow from known results (§5), and examples of nets of order 11 (§6). §7 lists the approaches that did not work.

## 1. Collineations of prime order of a plane of order 11

Let σ be a collineation of prime order q of a projective plane Π of order 11 (133 points). The following cases can occur. The arguments are standard counting arguments: the fixed points and fixed lines form a closed configuration, and on a fixed line the number of fixed points is ≡ 12 (mod q).

- q ≥ 13. If σ fixes a point P, then it fixes all 12 lines through P, so σ is a perspectivity. Its order then divides 10 (homology) or 11 (elation), which is impossible. So σ has no fixed point, and q divides 133 = 7 · 19. Hence **q = 19**, acting without fixed points; the primes 13, 17, 23, … do not occur.
- q = 2. 11 is not a square, so σ is not a Baer involution. An elation of order 2 needs 2 | 11. So σ is a homology.
- q = 3. σ fixes a Fano subplane, or exactly one point and one line not through it (an antiflag).
- q = 5. Counting leaves three cases. Ho and Moorhouse (1985, review) exclude one, so σ is *triangular* (it fixes exactly the vertices of a triangle) or a homology.
- q = 7. σ has no fixed point (19 point orbits).
- q = 11. σ is an elation, or it fixes exactly one point P and one line ℓ ∋ P (a *flag* collineation).

| q | type | status |
|---|---|---|
| 2 | homology | Desarguesian (Matulić-Bedenić 1985, *Rad. Mat.* 1; review only, §8) |
| 3 | Fano subplane, antiflag | open here |
| 5 | homology | Desarguesian (Matulić-Bedenić 1985, Theorem A; recomputed in §5.1) |
| 5 | triangular | **Desarguesian, Theorem 1** |
| 7 | no fixed point | open here |
| 11 | elation | Desarguesian (Evans–McFarland 1984; review only) |
| 11 | flag | open here (§7) |
| 19 | no fixed point | **Desarguesian, Theorem 2** |

So, if the result on involutions holds, every prime divisor of |Aut Π| is 3, 7 or 11 when Π is non-Desarguesian. Every element of order 11 is then a flag collineation. This does not decide whether Π exists.

## 2. Theorem 1: a triangular collineation of order 5

Let σ fix exactly the vertices A, B, C of a triangle. Then its fixed lines are exactly the three sides.

**The frame.** Each of A, B, C lies on 10 lines other than the two sides through it. Index the rows by the lines through A, the columns by the lines through B, and the symbols by the lines through C. Write L(r, c) = s if the three lines meet in one point off the sides. Each of the 100 such points determines one cell, so L is a Latin square of order 10.

σ has no fixed line through A other than the sides. (Such a line would contain 12 ≡ 2 (mod 5) fixed points, but A is its only fixed point.) So σ acts on rows, columns and symbols with two 5-cycles each. Label each of the three sets as {0, 1} × Z_5 so that σ acts as (i, x) ↦ (i, x + 1). Then L(r + 1, c + 1) = L(r, c) + 1.

**Computation.**

1. There are exactly **20,820,000** labelled Latin squares of order 10 with this property.
2. They are reduced modulo a group of order 3,000,000. The group consists of the relabellings that commute with σ (permutation of the two blocks, a translation in each block, a common multiplier of Z_5) and the 6 permutations of the roles of A, B, C. Each element extends to a permutation of the points that normalises ⟨σ⟩, so one frame per orbit is enough. This gives **62** classes, and the orbit sizes add up to 20,820,000.
3. The other lines meet none of A, B, C. There are 133 − 3 − 30 = 100 of them, in 20 orbits of σ. Each one meets the three sides in one point each, and its other 9 points form a partial transversal of L. For each class of frames, all candidate representatives are listed, about 10^4 per class (9,648 to 10,094). An exact cover of the σ-orbits of the point pairs not yet joined then finds all ways to complete the plane.
4. **4 completions**, all for class 35 (orbit size 3,750). All 4 are Desarguesian: the planar ternary ring of a quadrangle is a field and T(x, m, b) = xm + b, and the 11-rank is 67.

The first program builds the frame and the candidate lines in a different way. It finds the same 20,820,000 frames and 62 classes, and 4 completions in class 35. It tests the Desargues configuration on 2,000 random triangles of each completion, and no test fails. The second program (`triangle-search.cpp`) was written without reading the first one. Its planes were checked with a separate checker (`verify-plane.py`).

**Control.** Order 7, q = 3: 648 frames, 2 classes, 2 completions, both Desarguesian (7-rank 29).

**Proof of Corollary 1.** By Ho–Moorhouse (§1), a collineation of order 5 is triangular or a homology. Theorem 1 covers the triangular case and Matulić-Bedenić (1985, Theorem A) the homology case; §5.1 recomputes it.

## 3. Theorem 2: a collineation of order 19

### 3.1 Orbit matrices

By §1, σ has no fixed point. So there are 7 point orbits and 7 line orbits, each of size 19. Let a_jk be the number of points of orbit k on a line of orbit j. Then every row and column sum is 12, and AᵀA = AAᵀ = 11I + 19J. The first identity counts pairs of points, the second pairs of lines. Up to permutations of rows and columns there are exactly **two** such matrices:

```
A0 = 0022233 0412212 2122410 2223030 2240112 3113103 3200232
A1 = 0111333 1133013 1313130 1331301 3013311 3130131 3301113
```

(rows written as digit strings). A1 is the orbit matrix of the Singer subgroup of order 19 of PGL(3, 11).

### 3.2 Lifting

Write the points as (k, x) with k an orbit and x ∈ Z_19. A line orbit j is given by subsets D_jk ⊂ Z_19 with |D_jk| = a_jk. The structure is a projective plane if and only if the following holds:

- for each k, the differences x − y (x ≠ y in the same D_jk, over all j) cover Z_19 ∖ {0} exactly once;
- for each k < l, the differences D_jl − D_jk (over all j) cover Z_19 exactly once.

The dual conditions hold in every plane, and they are added as constraints. Translations of rows and columns let us assume that the cells of a spanning tree of the support graph contain 0. The constraints are encoded for the SAT solver CaDiCaL 1.9.5 through PySAT. All solutions are listed by adding blocking clauses. The search is split into cubes by the value of one cell.

| matrix | cubes | solutions | time (1 thread) |
|---|---|---|---|
| A0 | 1,140 | 0 | 1,480 s |
| A1 | 798 | 18 | 1,207 s |

All 18 solutions are Desarguesian (field, 11-rank 67). They form a single orbit under the multipliers x ↦ ux, u ∈ Z_19^*. ∎

### 3.3 Controls

- Fixed-point-free collineations of order q for (n, q) = (2, 7), (3, 13), (5, 31): the numbers of solutions are 6, 16, 60. These are the numbers of planar difference sets that contain 0 in the normal form.
- (n, q) = (4, 7): 18 solutions; (7, 19): 54. The DFS of `orbit-matrices.cpp` and the SAT program agree.
- **Order 9, q = 13.** There are 5 orbit matrices. For A1 = 0012223 0312220 1141111 2210032 2210302 2213002 3012220 there are 96 solutions, all non-Desarguesian (the Hughes plane, which has a collineation of order 13). For A4 (of the form J + 3P) there are 1,440 solutions, all Desarguesian. The other three matrices give no plane. So the method finds both the Desarguesian plane and the Hughes plane.

### 3.4 An earlier attempt that was invalid

The first program for q = 19 (and for the flag case of q = 11) pruned the search with the rule "every line orbit covers at least (q − 1)/2 of the differences inside a single point orbit". This is true on average over the line orbits, but not for every line orbit. Its result "all planes are Desarguesian" was therefore void. The computation in §3.1–3.2 was then written again from the beginning, without this rule and without reading the first program.

## 4. Theorem 3 and its proof

### 4.1 Setting

Let p be a prime and Π a projective plane of order p with a cyclic group H ≅ Z_{p−1} of (O, ℓ∞)-homologies, O ∉ ℓ∞. Work in the affine plane Π ∖ ℓ∞. It has p + 1 parallel classes m (the points of ℓ∞) and p + 1 lines s through O.

- H acts regularly on the p − 1 points ≠ O of each line s through O, and on the p − 1 lines of each class m that do not pass through O.
- Fix an isomorphism H → F_p^*, t ↦ h_t. In each class m, give the line through O the label 0 and the other lines labels in F_p^* such that h_t maps the line labelled x to the line labelled tx.
- Choose a point P_s ≠ O on each line s through O. The points ≠ O are then the points t·P_s := h_t(P_s), t ∈ F_p^*. Let a_s(m) be the label of the line of class m through P_s. The line of class m through t·P_s then has the label t·a_s(m).

Let z(s) be the class of the line s. Then a_s(z(s)) = 0, and all other entries of the (p + 1) × (p + 1) matrix A = (a_s(m)) are non-zero. Each row and each column contains exactly one 0. We use two facts.

- **(C) Columns.** For m ≠ m′, the map s ↦ a_s(m)/a_s(m′) is a bijection from the p − 1 rows with both entries non-zero onto F_p^*. (Two lines of different classes, not through O, with labels x and y meet in exactly one point t·P_s. That point is determined by a_s(m)/a_s(m′) = x/y.)
- **(R) Rows.** For s ≠ s′, the map m ↦ a_s(m)/a_{s′}(m) is a bijection from the p − 1 columns with both entries non-zero onto F_p^*. (Two points t·P_s and t′·P_{s′} lie on exactly one line. It is not a line through O, and its class m satisfies a_s(m)/a_{s′}(m) = t′/t.)

The matrix A is a BGW(p + 1, p, p − 1) matrix over Z_{p−1} in the sense of Jungnickel–Kharaghani (2004, Theorem 2.4).

**Changes of labels.** Each of the following changes gives a matrix with the same properties for the same plane: multiplying a column by a constant (relabelling the lines of one class), multiplying a row by a constant (another choice of P_s), and replacing every entry a by a^e for some e with gcd(e, p − 1) = 1 (another isomorphism H → F_p^*). We call the last one a *twist*.

### 4.2 The codes R_j

For j ∈ Z, let W_j be the matrix with entries a_s(m)^j, where 0 is mapped to 0 and a^{−j} = a^{p−1−j}. Let R_j ⊂ F_p^{p+1} be the row space of W_j and r_j = rank W_j. The coordinates of F_p^{p+1} are indexed by the classes m. Changes of labels replace R_j by a monomially equivalent code. In particular, whether R_j is MDS does not depend on the choices.

**Lemma 1.** For 1 ≤ j ≤ p − 2:

(a) W_jᵀ W_{−j} = 0 and W_j W_{−j}ᵀ = 0 over F_p;
(b) r_j + r_{−j} = p + 1 and R_{−j} = R_j^⊥.

*Proof.* Let ω: F_p^* → Z_p^* be the Teichmüller lift and W̃_j = (ω(a_s(m))^j) over the p-adic integers, with 0 for the zero entries. By (C), the entry (m, m′) of W̃_jᵀ W̃_{−j} for m ≠ m′ is Σ_{x ∈ F_p^*} ω(x)^j = 0, the sum of the j-th powers of all (p − 1)-th roots of unity. For m = m′ it is the number of non-zero entries of column m, which is p. So W̃_jᵀ W̃_{−j} = pI. These are square matrices over the field Q_p, so W̃_{−j} W̃_jᵀ = pI as well. Reducing mod p gives (a).

Since W̃_jᵀ W̃_{−j} = pI, every elementary divisor of W̃_j divides p. The number of elementary divisors equal to 1 is r_j. W̃_{−j} = p (W̃_jᵀ)^{−1} has the elementary divisors p/d_i, so r_{−j} = p + 1 − r_j. By (a), R_{−j} ⊂ R_j^⊥, and the dimensions agree. ∎

Note that the second identity of (a) uses that A is square, i.e. that all p + 1 classes are present. From the axioms of a net alone (any subset of the classes) one gets only the first identity, for the columns. An earlier version of the argument said that R_{−1} ⊂ R_1^⊥ follows from the net axioms mod p; that was imprecise, and the proof above is the corrected form.

**Relations.** For a set K of classes, a vector c ∈ F_p^{p+1} supported on K with W_j c = 0 gives the relation Σ_{m ∈ K} c_m x_m^j = 0, where x_m is the label of the line of class m through the point. This holds at every point t·P_s (multiply by t^j) and at O. For 1 ≤ j ≤ p − 2 and c ≠ 0 it is a non-trivial relation in the usual sense: the functions x ↦ c_m x^j are not all constant. The kernel of W_j is R_j^⊥ = R_{−j}. So a non-zero word of weight w in R_{−j} gives a non-trivial relation on w classes.

### 4.3 Proof of Theorem 3

After a twist by j we may assume j = 1. Write r = r_1. Two rows of A are not proportional, because their zeros are in different columns, so r ≥ 2. The same holds for W_{−1}, so r_{−1} ≥ 2, and by Lemma 1, r ≤ p − 1.

Let G be an r × (p + 1) matrix whose rows form a basis of R_1. Since R_1 is an MDS code of length p + 1 and dimension r, every r columns of G form a basis of F_p^r. Since r ≤ p, Ball (2012, Theorem 1.8) applies: a set of q + 1 vectors of F_q^k with this property, k ≤ p, is equivalent to the normal rational curve (Example 1.1 there). So the columns of G are λ_m M ν(α_m), where M is invertible, λ_m ∈ F_p^*, ν(x, y) = (x^{r−1}, x^{r−2}y, …, y^{r−1}), and the α_m ∈ F_p^2 represent the p + 1 points of PG(1, p). Every row of W_1 is a combination of the rows of G. After multiplying column m by λ_m^{−1} (a change of labels) there are therefore binary forms f_s ≠ 0 of degree r − 1 such that

a_s(m) = f_s(α_m) for all s, m.

*The dual code.* If F is a binary form of degree p − 1, then F(λα) = F(α) for λ ≠ 0. For a monomial X^a Y^b with a + b = p − 1, the sum over the representatives (1, t), t ∈ F_p, and (0, 1) is 0. Hence Σ_m f(α_m) h(α_m) = 0 for deg f = r − 1 and deg h = p − r. A non-zero form of degree ≤ p − 2 cannot vanish at all p + 1 points, so the evaluation codes have dimensions r and p + 1 − r. Therefore

R_1^⊥ = {(h(α_m))_m : h a binary form of degree p − r}.

*Rows.* Fix s. The vector (a_s(m)^{−1})_m, with 0 in column z(s), is a row of W_{−1}, so it lies in R_{−1} = R_1^⊥ by Lemma 1. Hence there is a form h_s of degree p − r with h_s(α_m) = a_s(m)^{−1} for m ≠ z(s) and h_s(α_{z(s)}) = 0. The form f_s h_s has degree p − 1. It takes the value 1 at the p points α_m, m ≠ z(s), and the value 0 at α_{z(s)}. Let L_s be a linear form that vanishes at α_{z(s)}. Then L_s^{p−1} has the same values, and the difference is a form of degree p − 1 with p + 1 zeros. So

f_s h_s = L_s^{p−1}.

By unique factorisation in F_p[X, Y], f_s = c_s L_s^{r−1} with c_s ∈ F_p^*.

*The exponent.* Let s ≠ s′. For the p − 1 points α ≠ α_{z(s)}, α_{z(s′)}, the ratio L_s(α)/L_{s′}(α) runs through F_p^* bijectively. By (R), the map m ↦ (c_s/c_{s′}) (L_s(α_m)/L_{s′}(α_m))^{r−1} is a bijection onto F_p^* as well. So x ↦ x^{r−1} is a bijection of F_p^*, i.e. gcd(r − 1, p − 1) = 1. Choose e with e(r − 1) ≡ 1 (mod p − 1) and twist by e. The new matrix is a_s(m) = ℓ_s(α_m) with linear forms ℓ_s = c_s^e L_s.

*The plane.* Write ℓ_s(w) = det(v_s, w) with v_s ∈ F_p^2 ∖ {0}. Then v_s is a multiple of α_{z(s)}, so the v_s represent the p + 1 points of PG(1, p). The map O ↦ 0, t·P_s ↦ t v_s is therefore a bijection onto F_p^2. The line of class m with label x is mapped to {w : det(w, α_m) = x}, a line of AG(2, p) with direction α_m. So Π ∖ ℓ∞ is AG(2, p). ∎

### 4.4 Proof of Corollary 3 and remarks

**Corollary 3.** Suppose Π is not Desarguesian. By Theorem 3, neither R_1 nor R_{−1} = R_1^⊥ is MDS. A code of length p + 1 and dimension k that is not MDS has a non-zero word of weight ≤ p + 1 − k. Hence R_{−1} has a word of weight ≤ r_1, and R_1 has a word of weight ≤ p + 1 − r_1. One of the two numbers is ≤ (p + 1)/2. By §4.2 (with j = 1 or j = −1), some set of at most (p + 1)/2 classes carries a non-trivial relation. ∎

For p = 11 and p = 13, all planes as in Theorem 3 are Desarguesian. This was computed (§5.2, §5.3), and it also follows from the results of Matulić-Bedenić on involutions (1985 for p = 11, 1991 for p = 13; we have seen only the review of the 1985 paper, §8), because Z_{p−1} contains an involution. So Theorem 3 goes beyond these computations only for p ≥ 17.

**Remark 1 (alternating form).** Index the lines through O so that z(s) = s, and take three rows 1, 2, 3. By (R) and Wilson's theorem, Π_{m ∉ {2,3}} a_2(m)/a_3(m) = Π_{x ∈ F_p^*} x = −1, and similarly for the pairs (3, 1) and (1, 2). Multiplying the three products, all factors with m ∉ {1, 2, 3} cancel, and

a_2(1) a_3(2) a_1(3) = − a_3(1) a_1(2) a_2(3).

Consequently, after multiplying column m by β_m = −a_m(1)/a_1(m) (β_1 = 1), A is alternating. For odd j, W_j is then alternating, so r_j is even. This is contained in Glynn (1994, Theorem 4): for a cyclic homology group of order q − 1, the rank of the representation is even and there is a symplectic polarity.

**Remark 2 (all p + 1 classes are needed).** The proof uses all p + 1 classes twice: for the length p + 1 in Ball's theorem, and for the row identity in Lemma 1. For subnets the statement fails. Among the non-Desarguesian nets of this kind with 5 classes of order 11 (§5.2), there are some (768, counted with repetitions) for which W_j restricted to the 5 columns, gcd(j, 10) = 1, spans a [5, 4] MDS code.

**Computer check.** `cone/check-theorem-m.cpp` checks the following: on the Desarguesian plane for p = 5, 7, 11, 13, and on all nets of this kind for p = 5 and 7 and with 3 to 6 classes for p = 11. The identity V0 = Σ_j ν_j, where ν_j(K) = |K| − rank(W_j restricted to K) and V0 is the dimension of the non-trivial relations computed directly; ν_j + ν_{−j} ≥ 2|K| − (p + 1); r_j + r_{−j} = p + 1, R_{−j} = R_j^⊥ and ν_j(K) − ν_{−j}(K^c) = |K| − r_j (planes); the alternating form of Remark 1 on the zero rows; and even rank for odd j. There were no violations.

## 5. Homology groups: known results, recomputed

The results of this section are known, or follow from known results (Matulić-Bedenić 1985, 1985, 1991; see §8). We include them as independent checks, with the controls that show the programs can find non-Desarguesian planes.

### 5.1 Order 11 with a homology group of order 5

**Statement (known: Matulić-Bedenić 1985, Theorem A).** An affine plane of order 11 with a group of order 5 of (O, ℓ∞)-homologies, O affine, is Desarguesian.

The homology group with centre O and axis ℓ∞ has order dividing 10, so this also covers groups of order 10 (Z_10 and D_5).

**First program** (`first-search.cpp`). The points ≠ O are (ρ, h), where ρ is a half-line (one of the two H-orbits on a line through O minus O) and h ∈ Z_5. A class x is a column: for each half-line ρ not on the line x it gives an orbit b ∈ {0, 1} of lines and a shift a ∈ Z_5. Two columns are compatible if the triples (b_x, b_y, a_y − a_x) over the 20 half-lines off both zero lines are distinct. The two classes 0, 1 are put in normal form: 14,400 normal-form 2-nets, in **33** isomorphism types. For each type, all compatible columns are generated (about 1.4 × 10^5 in all), and all cliques (one column per line through O) are traversed. At each node the candidates of all remaining lines are filtered, so the program also finds the *maximal* nets: the nets with the given H and the given lines through O that do not extend.

| classes k | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| nodes | 33 | 4,554,224 | 99,354 | 968 | 940 | 1,008 | 840 | 480 | 180 | 40 | 4 |
| maximal | 0 | 4,412,490 | 98,310 | 88 | 100 | 0 | 0 | 0 | 0 | 0 | 4 |

(The numbers count nets with repetitions from the choice of classes 0 and 1.) All nodes with 7 or more classes are subnets of the Desarguesian plane. Their numbers are 4 · C(10, k − 2), as expected. The 4 complete nets are one plane up to isomorphism, and all its 220 3-subnets are cyclic, so it is Desarguesian. The maximal nets fall into these isomorphism classes:

- 5 classes: 3 classes. Two of them have no relation on 3 or 4 classes, V0 = 2 on all 5 classes (so t = 5) and 49 common transversals. The third has the same values of V0 as a Desarguesian 5-net and 319 common transversals.
- 6 classes: 1 class. It has no relation on 5 or fewer classes, V0 = 2 (t = 6) and 6 common transversals. These are the invariants of the net B of §6.

With one thread, the timer in the log gives about 39 minutes for order 11 (and about 16 minutes for the control of order 9 below).

**Second program** (`recheck-lift.cpp`, written without reading the first one or its outputs). It first lists the quotient P: the entry (i, j) is the H-orbit (0 or 1, written as ±1) in which a fixed line of class i meets the line j through O, and the diagonal is empty. The net axioms say that distinct rows of P are orthogonal, so for k = 12 classes P is a conference matrix of order 12. The quotients are listed up to equivalence, and each one is lifted to values in Z_5 by a complete search. This program treats k = 5, 6, 7 and 12 directly. For k < 12 it also tries all extensions by further classes.

- k = 12: 4 solutions after normalisation, one isomorphism class, Desarguesian. If the Desarguesian plane is the only one, the predicted number is 5 · 4 · 2640 / 13200 = 4.
- k = 7: 2 types, both extend to the Desarguesian plane.
- k = 6: one class does not extend (no relation on ≤ 5 classes, V0 = 2, 6 common transversals); the others extend.
- k = 5: the non-extending classes are as above (49 and 319 common transversals).

Time: about 2 minutes.

**Controls.**

| order, H | first program | second program (predicted / found) |
|---|---|---|
| 5, Z_2 | Desarguesian only | 1 / 1 |
| 7, Z_3 | Desarguesian only (also predicted by a separate count from AG(2, 7)) | 2 / 2 |
| 9, Z_4 | Desarguesian, Hall, dual Hall; no Hughes | 42 / 42 = 2 + 20 + 20 |
| 9, Z_2 | all four planes: Desarguesian, Hall, dual Hall, Hughes | 1288 / 1288 = 24 + 960 + 152 + 152 |

The Hughes plane has no homology of order 4, so it must not appear for Z_4; this agrees with a direct computation of the homology groups of the four planes of order 9. The planes are identified by the 3-rank and the numbers of Fano subplanes through the points and lines (Hughes: 33,696; Hall: 51,840).

### 5.2 Order 11 with a homology group of order 10; order 9

**Statement (follows from §5.1, and from Matulić-Bedenić 1985).** An affine plane of order 11 with a group of order 10 of (O, ℓ∞)-homologies is Desarguesian.

We call such nets *cone nets*: the points are O and the multiples t·g of 12 generators g, as in §4. `cone/cone-nets.cpp` lists all cone 4-nets in normal form for a given group H of order n − 1 and extends them to complete planes in all possible ways.

| order | H | cone 4-nets | largest extension (number of 4-nets) | planes |
|---|---|---|---|---|
| 11 | Z_10 | 24,960 | 4 classes: 23,328; 5: 384; 6: 960; 7 to 11: 0; 12: 288 | 288, all Desarguesian |
| 11 | D_5 | 11,520 | 4 classes: all | 0 |
| 9 | Q_8 | 3,360 | 4: 72; 10: 3,288 | 3,360 = 1,680 Hall + 1,680 dual Hall |
| 9 | Z_8 | 1,680 | 4: 1,272; 5: 144; 6: 180; 10: 84 | 84, Desarguesian |
| 9 | D_4 | 1,440 | 5: all | 0 |
| 9 | Z_4 × Z_2, Z_2^3 | 0 | | 0 |

For order 11, Z_10, an earlier independent program found the same numbers, except that it reported 959 nets of 6 classes instead of 960 (and 22,655 instead of 22,656 4-nets without a relation). We use the numbers of the later program. The program for Z_5 (§5.1) applied to the 24,960 cone 4-nets reproduces the numbers of classes reached in the last column exactly.

### 5.3 Order 13 with a cyclic homology group of order 12

**Statement (follows from Matulić-Bedenić 1991).** An affine plane of order 13 with a cyclic group of order 12 of (O, ℓ∞)-homologies is Desarguesian.

`cone/cyclic-planes.cpp` searches all such planes in a normal form: 4 planes, each with a twist whose label matrix has F_13-rank 2 (so AG(2, 13), by the last step of §4.3). 9.8 × 10^6 nodes, 12 seconds. For p = 5, 7, 11 it finds 2, 2, 4 planes, all Desarguesian. A second derivation was made: the quadratic characters of the entries of A form a conference matrix of order 14, and these are all of Paley type (Haemers–Parsaei, §2, quoting the tables of Bussemaker–Mathon–Seidel). The lifts mod 6 and then mod 12 were computed and give only the twists of the Desarguesian plane. That derivation depends on the cited classification, and its programs are not included here.

### 5.4 From order 5 to order 10 by linear equations

In the setting of §5.1 (order 11, H = Z_5), the following holds.

**Observation.** If an affine plane of order 11 has a group of order 5 of (O, ℓ∞)-homologies, then it has one of order 10. The proof uses only linear equations, once the quotient is known.

The quotient P (§5.1) is a conference matrix of order 12. Up to equivalence it is the Paley matrix. Normalised matrices (row 0 and column 0 equal to +1, zero diagonal): 725,760 in all, and 2 · 12!/1320 = 725,760, where 1320 is the order of the automorphism group of the Paley matrix (monomial with signs, up to ±1). This is the mass formula with a free action. Two compatible classes give, for each pair of orbit labels, a set of differences a_y − a_x that runs once through Z_5, so its sum is 0 + 1 + 2 + 3 + 4 ≡ 0 (mod 5). The same holds dually for two lines through O. These are 528 linear equations mod 5 in 264 unknowns (the 264 equations from pairs of classes alone already give the same solution space). The solution space has dimension 60. Its component D (the differences of the labels on the two half-lines of the same line) has dimension 24. This is equal to the D-component of the relabellings. So after a relabelling D ≡ 0, and then (r, e, h) ↦ (r, 1 − e, h) is a homology of order 2 that commutes with H.

The step from the quotient to the equations is checked directly for all 240 conference matrices of order 8 (order 7, Z_3) and, for order 12, for the Paley matrix and an evenly spaced sample of 301 normalised matrices. The property is invariant under equivalence, and there is only one class. Controls: order 7, Z_3 → Z_6: forced. Order 13, Z_6 → Z_12: not forced (mod 2: D-component of dimension 41, relabellings 27). Order 9, Z_4 → Z_8: not forced (20 against 19); this agrees with the Hall plane, which has Q_8 ⊃ Z_4 but not Z_8. Order 23, Z_11 → Z_22: forced if the quotient is the Paley matrix (we did not check whether the conference matrix of order 24 is unique).

This is essentially the method of Matulić-Bedenić (1985, Theorem A), pp. 40–42: there the uniqueness of the quotient (24 "big" orbits) is shown by computer, and the relation "c3 − a2 + c5 − a4 + c9 − a7 + c10 − a8 = 0 (mod 5)" is derived from the same sum and solved. The only point we add is that the linear equations alone, without a non-linear step, give the involution.

## 6. Nets of order 11: three examples

The nets below are *cone nets* (§5.2): the points are the 121 multiples t·g, t ∈ F_11, of the 12 listed generators g ∈ F_11^k. Coordinate i of a point is the label of the line of class i through it. `cone/check-printed-nets.py` checks everything stated here in plain Python, in under a second.

**A 4-net without a relation and with 122 common transversals.**

```
(0,1,9,10) (1,0,4,7) (1,1,1,1) (1,2,0,3) (1,3,2,4) (1,4,9,5)
(1,5,6,8) (1,6,3,10) (1,7,5,0) (1,8,10,2) (1,9,7,6) (1,10,8,9)
```

The 11-rank is 41, so there is no non-trivial relation. Each 3-subnet has 11-rank 31, so none of them is cyclic. There are 122 common transversals (72 through O), and exactly one way to choose 11 disjoint ones (a fifth class). For comparison, in the proof of Theorem 2 of the repository [projective-plane-order-11-cyclic-3-net](https://github.com/yudaikobayashi/projective-plane-order-11-cyclic-3-net), the 4-nets with a relation and without a cyclic 3-subnet have 6, 8, 38, 42 or 88 common transversals. So a large number of common transversals does not force a relation. Among the 24,960 cone 4-nets of §5.2, 384 have this property with 122 transversals.

**t = 5: a 5-net with relations only on all five classes.**

```
(0,1,2,8,5) (1,0,10,2,9) (1,1,1,1,1) (1,2,8,7,6) (1,3,7,9,5) (1,4,3,6,8)
(1,5,4,10,2) (1,6,0,8,4) (1,7,5,4,0) (1,8,9,0,3) (1,9,2,3,10) (1,10,6,5,7)
```

The 3- and 4-subnets have 11-ranks 31 and 41 (no relations), and the 5-net has rank 49 (V0 = 2). The relations are

7x_1 + 6x_2 + 7x_3 + x_4 + x_5 = 0 and 6x_1^7 + 8x_2^7 + 6x_3^7 + x_4^7 + x_5^7 = 0.

All five functions are bijections. There are 49 common transversals and no sixth class.

**t = 6: a 6-net with relations only on all six classes.**

```
(0,1,4,8,1,1) (1,0,3,9,3,2) (1,1,1,1,10,6) (1,2,0,3,5,4) (1,3,4,0,6,5) (1,4,7,2,2,7)
(1,5,8,10,9,3) (1,6,10,5,7,9) (1,7,5,6,8,1) (1,8,2,7,0,10) (1,9,6,4,1,0) (1,10,9,8,4,8)
```

The 3-, 4- and 5-subnets have the largest possible 11-ranks 31, 41 and 51, and the 6-net has rank 59 (V0 = 2). The relations are

2x_1² + 4x_2² + 9x_3² + 7x_4² + 8x_5² + x_6² = 0 and 7x_1⁴ + 5x_2⁴ + 4x_3⁴ + 6x_4⁴ + 2x_5⁴ + x_6⁴ = 0.

The only common transversals are the 6 remaining lines through O, so there is no seventh class.

**What the examples show.** In a non-Desarguesian plane of order 11, no 3-subnet is cyclic, and no set of at most 4 classes carries a relation (the repository cited above). So the smallest number t of classes with a relation is 5, 6 or 7. The last two examples show that these rank conditions alone give no contradiction for 5 or for 6 classes: both cases occur in actual nets. But these nets are not subnets of a plane. A 5-subnet of a plane of order 11 has the 77 lines of the other 7 classes as common transversals, and a 6-subnet has 66; the examples have 49 and 6. So the method of the repository cited above (list the nets with a relation of a given type, then count the common transversals) is not ruled out in principle for t = 5 and t = 6. The obstacle there is the size of the enumeration (§7).

In the 6-net, after a twist, on the 6 lines through O that are zero lines of its classes, the label matrix is that of the Desarguesian plane (an alternating block of rank 2; the 6 points of PG(1, 11) form an orbit of a cyclic group of order 6). On the other 6 lines it is twisted by a square factor with 3 values. We do not know whether these nets belong to an infinite family.

## 7. Approaches that did not work

- **Classifying all planes of order 11.** Lam–Kolesova–Thiel (1991) classified the planes of order 9 by starting from a triangle and a Latin square of order n − 1. For order 11 the starting points are the 3.48 × 10^16 main classes of Latin squares of order 10 (McKay–Meynert–Myrvold 2007). With 1 ms for each extension this is already about 10^6 CPU years. We estimated the extension trees with Knuth's method (with controls at orders 7 and 9): 1.4 × 10^9 to 1.6 × 10^10 nodes per Latin square, i.e. 10^12 to 10^16 CPU years. Starting from 3-nets (2.04 × 10^24 main classes of order 11) is worse. The known theorems on nets of order 11 apply only after a whole parallel class is fixed, and the trees are largest at depth 5 to 7, so they do not help.
- **Equalities and congruences for the types of relations.** For a relation on 5 classes, the array W of the numbers of points with given values of the five functions is a non-negative integer array with prescribed two-dimensional marginals. The lattice spanned by the marginal conditions has elementary divisors p (5p − 5 times) and p² (once), for p = 5, 7, 11. A type lies in the lattice if and only if all class sums are 0 and Σ_i Σ_ℓ f_i(ℓ)² = 0 in F_p. This was proved to be necessary by hand, and found to be sufficient for all 122 types of p = 5. The first condition is Moorhouse (2010, Theorem 3.4). The second is the self-orthogonality of the relation code, which also holds in algebraic pseudo-models. So equalities and congruences give nothing beyond these two conditions. The remaining infeasibility of types is combinatorial, and the number of types (about 10^13 to 10^14 for five classes) stays of the same order.
- **A norm inequality P and a rigidity statement R.** P: lift a relation on a set K of classes to integer functions x_k with exact sum 0 on each class, and put c(P) = (1/p) Σ_k x_k(L_k P). Then Σ_k ‖x_k‖² = p Σ_P c_P², and Σ_k ‖x_k‖² ≥ 2p(p + 1 − |K|) if c is integral, or ≥ p r(p − r) if c ∈ Z + r/p. R: if no relation lives on the classes outside J, and a point set U meets every line of every class of J in λ points, then U is the union of λ parallel lines of one class outside J. Both were proved and checked by an independent second derivation. They are not strong enough. P removes about 8% of random types on 5 classes and none on 6 or 7 classes. R with λ = 1 and |J| ≥ 8 is contained in Bruck (1963, Theorem 3.1). The case r = 0 of P is an integer version of the bound of Inamdar (2001, Theorem 1).
- **Semidefinite conditions and higher moments.** The Delsarte LP and the 3- and 4-point SDP bounds of the point code cannot see t, because AG(2, 11) is a feasible solution and the 4-point statistics have only one free parameter. The moments E[Π_{i∈K} |S_i|²] equal 11^{|K|} in every plane, for |K| ≤ 11. The higher moments introduce new unknowns at each step.
- **Hill climbing on the number of common transversals.** Moves re-partition the union of j lines of one class into j transversals of the other three. This has no detecting power at order 11. Starting from the Desarguesian 4-net broken by one move, 30,000 to 100,000 steps never returned to 88 common transversals (the maximum reached was 10). At order 7 the method works.
- **Homology groups of order 2.** The design of §5.1 for H = Z_2 would need at least about 2 × 10^5 CPU years (by Knuth estimates: at least 2.4 × 10^7 types of 2-nets, and about 3 × 10^5 seconds per type just to generate the columns). The quotient is no longer a conference matrix, and the argument of §5.4 has no unique quotient to start from.
- **The remaining collineations** (§1). q = 11, flag type: a formulation by a sequence of permutations π_0, …, π_10 with sharply transitive difference sets was made and checked at p = 5 and 7, where only the Desarguesian plane appears. For p = 11, a Knuth estimate for one part of one of the two cases gives about 2 × 10^9 nodes; with our implementation this part alone takes more than 10^5 seconds, and the other parts have different candidate sets. SAT runs of 11 and 4 minutes found no solution and finished no type (a partial attempt, not a fair test). q = 7 (no fixed point) and q = 3 (Fano subplane or antiflag): with the method of §3 the number of candidate line orbits is about 10^13, which is out of reach.

## 8. Relation to known results

We do not claim that the theorems are new. Several sources that may contain them were not available to us; they are listed below.

### 8.1 Collineations of planes of order 11

**Read:**

- I. Matulić-Bedenić, *Projective planes of order 11 with a collineation group of order 5*, Rad JAZU 413, Mat. Znan. 4 (1985) 39–43, Theorem A: a homology of order 5 implies Desarguesian. The paper is a 5-page sketch. The uniqueness is "proved with help of the computer"; no numbers are given. The method is that of §5.4. The triangular case is not treated.
- I. Matulić-Bedenić, Rad HAZU 456, Mat. Znan. 10 (1991) 9–13: order 13 with an involution. The uniqueness of a semi-biplane with 84 points is obtained by computer; no method or numbers are given.
- C. Y. Ho, *Finite projective planes that admit a strongly irreducible collineation group*, Canad. J. Math. 37 (1985) 579–611, §4 (order 11). Lemma 4.1: |G| divides 2^4 · 3^2 · 5^2 · 7 · 11^3 · 19 (for the groups considered there). Lemma 4.2 describes the elements of orders 3, 5, 7, 9 and 11. Neither collineations of order 19 nor triangular collineations of order 5 are excluded there.
- G. E. Moorhouse, Europ. J. Combin. 11 (1990) 589–600, §4, and *Reconstructing projective planes from semibiplanes* (1990), §2: they cite the involution result of Matulić-Bedenić for order 11 (the semibiplane is unique and lifts uniquely).

**Only the zbMATH review:**

- I. Matulić-Bedenić, *The classification of projective planes of order 11 which possess an involution*, Rad. Mat. (Sarajevo) 1 (1985) 149–157 (Zbl 0592.51007): the only plane of order 11 with an involutory collineation is the Desarguesian one. We could not find the text, so we could not check how the involution case (by our estimate 2 × 10^5 CPU years with the design of §5.1) was carried out.
- C. Y. Ho, G. E. Moorhouse, Algebras Groups Geom. 2 (1985) 428–435 (Zbl 0602.51005): A_4 implies Desarguesian; a collineation of order 5 is triangular or a homology. We found no classification of the triangular case.
- A. B. Evans, R. L. McFarland, Congr. Numer. 44 (1984) 41–46 (Zbl 0575.51005): elations (translations) at order 11.
- A. B. Evans, J. Geom. 34 (1989): a translation and a homology of order (p − 1)/2 with axis ℓ∞ imply Desarguesian.
- C. Y. Ho, J. Combin. Theory Ser. A 41 (1986) 189–220 (the ScienceDirect page with the text did not open): orders 11, 13, 17 with certain irreducible groups or non-abelian simple groups. No result for order 19 alone.
- K. Horvatić-Baldasar, E. Kramer, I. Matulić-Bedenić, Rad. Mat. 6 (1990) 71–76: the Frobenius group of order 21. S. Ademaj, Glas. Mat. 19 (1984) 217–224: groups of order 63. C. Y. Ho, A. Goncalves, Geom. Dedicata 20 (1986). Y. Hiramine (1989), D. Gluck (1990): transitive groups.
- Y. J. Ionin, Europ. J. Combin. 28 (2007) 1943–1954: an abelian group of n − 1 homologies of odd order n contains exactly one involution.

We did not find a statement of Theorem 1 or of Theorem 2 in what we read or saw in reviews. A zbMATH search for planes of order 11 with a collineation of order 19 found nothing.

### 8.2 Theorem 3

**Read:**

- S. Ball, *On sets of vectors of a finite vector space in which every subset of basis size is a basis*, J. Eur. Math. Soc. 14 (2012) 733–748, Theorem 1.8 (used in §4.3).
- D. G. Glynn, *A geometrical representation theory for orthogonal arrays*, Bull. Austral. Math. Soc. 49 (1994) 311–324. Theorem 3: an (O, ℓ)-transitive plane whose group is the multiplicative group of a field is represented by a curve and its dual curve. Theorem 4: for a cyclic group of homologies of order q − 1 the rank is even and there is a symplectic polarity (Remark 1 above; the proof by Wilson's product is the same). pp. 321–322: the case q = 2^h with a (q + 1)-arc gives PG(2, q), a forerunner of Theorem 3 in even order.
- D. Jungnickel, H. Kharaghani, *Balanced generalized weighing matrices and their applications*, Le Matematiche 59 (2004) 225–261. Theorem 2.4: BGW(n + 1, n, n − 1) over G is equivalent to a plane with G as the full group of homologies. Theorem 5.3: a BGW matrix with classical parameters of q-rank d is monomially equivalent to that of a simplex code; d = 2 is the last step of §4.3 (rank 2 implies Desarguesian). Theorem 5.4: the q-ranks of the twists of the Desarguesian matrix (r_j = j + 1 for prime q).
- R. S. Coulter, arXiv:1609.01337: coordinatisation of ((0), [0])-transitive planes; it states that the existence of planes of Lenz–Barlotti type I.2 is open. No result for prime order.
- D. Gibbons, R. Mathon, J. Austral. Math. Soc. A 42 (1987) 5–30 (tables read via OCR; the visible enumerations have k + 1 ≤ 6), and Australas. J. Combin. 11 (1995) 79–104 (a different case).
- arXiv:2611.20974 (2026): an abelian collineation group of order n(n − 1) implies Desarguesian. Its hypothesis is stronger than that of §5.2.

The ingredients of the proof of Theorem 3 (Glynn, Theorems 3–4; Jungnickel–Kharaghani, Theorem 5.3; Ball, Theorem 1.8) are known. We did not find the statement of Theorem 3, or a use of Ball's theorem for the classification of planes, in what we read. For p = 11 and 13 the conclusion follows from the results of Matulić-Bedenić on involutions (§4.4).

### 8.3 Homology groups and nets

- §5.1 and §5.2 at order 11 are contained in Matulić-Bedenić (1985, Theorem A, read; and 1985, *Rad. Mat.* 1, review only). §5.3 follows from Matulić-Bedenić (1991, read, without the details of the computation). §5.4 is essentially the method of the 1985 paper (Theorem A).
- W. H. Haemers, A. Parsaei, arXiv:2004.05829, §2 (read): all conference matrices of orders 6, 10, 14, 18 are of Paley type (from the tables of Bussemaker–Mathon–Seidel, not read).
- The nets of §6: G. E. Moorhouse's web page *Nets and Latin Squares of Order 11* (2006, marked as unfinished) lists 4-, 5- and 6-nets of order 11. The 4-nets listed there all carry a relation, so the 4-net of §6 is not among them. We did not compare the 5- and 6-nets of §6 with those listed there in detail. We did not find these nets elsewhere. Constructions of MOLS of the form "Z_10 plus one point" are old, so similar nets may be known.

### 8.4 Used in §7

- C. W. H. Lam, G. Kolesova, L. Thiel, *A computer search for finite projective planes of order 9*, Discrete Math. 92 (1991) 187–195 (read).
- B. D. McKay, A. Meynert, W. Myrvold, *Small Latin squares, quasigroups and loops*, J. Combin. Des. 15 (2007), Table 2 (read); A. Hulpke, P. Kaski, P. R. J. Östergård, *The number of Latin squares of order 11*, Math. Comp. (2011), Theorem 1 (read).
- R. H. Bruck, *Finite nets II*, Pacific J. Math. 13 (1963), Theorem 3.1 and its proof (read).
- S. P. Inamdar, *Rigidity theorems for partial linear spaces*, J. Combin. Theory Ser. A 96 (2001) 388–395, Theorem 1 (pp. 388–389 read).
- G. E. Moorhouse, *Codes of nets and projective planes*, Contemp. Math. 523 (2010) 207–216, Theorem 3.4.

**Not read, and results may be there:** the text of Matulić-Bedenić (1985, Rad. Mat. 1); the texts of Ho–Moorhouse (1985), Evans–McFarland (1984), Evans (1989), Ho (1986); R. B. Killgrove, E. T. Parker, E. Milne, *Low order projective planes*, Congr. Numer. 17 (1976) 365–390; R. B. Killgrove et al., Congr. Numer. 97 (1993) 137–141 and 127 (1997) 57–66; N. S. Mendelsohn, B. Wolk (1985); D. Jungnickel, on Lenz–Barlotti class at least I.3 (2003); the books of Dembowski, Kallaher, Lüneburg and Hsu.

A later result on triangles whose net is a group (Z_10 or D_5; no collineation assumed): [projective-plane-order-11-group-triangle-net](https://github.com/yudaikobayashi/projective-plane-order-11-group-triangle-net).

If you know a reference for one of the results, please open an issue.

## 9. Programs

All programs use one thread. C++ needs GCC or Clang (`triangle-search.cpp` uses `unsigned __int128`). Python 3; `sat-lift.py` needs PySAT (`python-sat`, with CaDiCaL 1.9.5), and the programs in `ladder/` need NumPy. Times are for one thread on a desktop PC. The original runs were not repeated in this location; the files `*.log` and `*.txt` are their outputs, except where stated.

```
g++ -O2 -std=c++17 -o NAME NAME.cpp          # for every .cpp file, in its folder
```

### 9.1 Theorem 1 (`code/order-5-triangular`)

```
./triangle-search 11 5 triangle-planes-11.txt       # 4 minutes; appends the planes to the file
./triangle-search 7 3 triangle-planes-7.txt         # control, under a second
python verify-plane.py lines 11 triangle-planes-11.txt   # axioms, Desargues test, 11-rank; a second

./first-frames                                       # first program: writes first-frames.txt (62 classes)
./first-triangle                                     # reads first-frames.txt; 7 seconds
```

- `triangle-search.cpp`, `triangle-search-11.log`, `triangle-planes-11.txt`, `triangle-planes-7.txt`: the second program and its outputs.
- `first-frames.cpp`, `first-triangle.cpp`, `first-gen.h`, `first-frames.txt`, `first-triangle-11.log`: the first program. `first-gen.h` also contains code for other searches; the pruning rule of §3.4 is switched off in this version (`need = 0`).
- `verify-plane.py`: checker for the planes (axioms; the planar ternary ring of one quadrangle is a field and linear; p-rank).

### 9.2 Theorem 2 (`code/order-19`)

```
./orbit-matrices 11 19 "" 99        # lists the orbit matrices only: canonicalA=2; a few seconds
python sat-lift.py 11 19 0022233,0412212,2122410,2223030,2240112,3113103,3200232 sat-a0-cubes.txt 1   # 25 minutes
python sat-lift.py 11 19 0111333,1133013,1313130,1331301,3013311,3130131,3301113 sat-a1-cubes.txt 1   # 20 minutes
python verify-plane.py free 11 19 planes-a1.txt     # 18 planes, all (Desarguesian, rank 67)
python verify-plane.py free 9 13 control-order-9-a1.txt   # 96 planes, all non-Desarguesian
```

- `sat-lift.py` writes one line `S …` per solution and a line `DONE i` per finished cube. A run can be stopped and restarted with the same command; finished cubes are skipped. Delete the output file before a fresh run.
- `sat-a0.log`, `sat-a1.log`, `sat-a0-cubes.txt`, `sat-a1-cubes.txt`: the runs. `planes-a1.txt`: the 18 solutions (the `S` lines).
- `orbit-matrices.cpp` with an output file as third argument also lifts by DFS; this is used for the small controls of §3.3 (`./orbit-matrices 4 7 out.txt`, …). `control-order-9-a1.txt`: the 96 solutions for order 9, A1 (from the SAT program). The 1,440 solutions for A4 are not included (240 kB).

### 9.3 Theorem 3, §5.2, §5.3, §6 (`code/cone`)

```
./check-theorem-m 11 1          # seconds; check-theorem-m-11.log
./check-theorem-m 5 1           # under a second; check-theorem-m-5.log (run here); also 7
./check-theorem-m 13            # Desarguesian plane only; check-theorem-m-13.log (run here)
./cone-nets Z10 11 1            # 2 minutes; cone-nets-11-z10.log (with transversal counts)
./cone-nets D5 11 0             # cone-nets-11-d5.log
./cone-nets Q8 3 0              # order 9; also Z8, D4, C4xC2, E8; seconds each
./cyclic-planes 13              # 12 seconds; cyclic-planes-13.log
./cyclic-planes 11              # under a second (also 5, 7)
python check-printed-nets.py    # the three nets of section 6; check-printed-nets.log (run here)
```

- `cone-nets.cpp`: all cone 4-nets in normal form for a group of order n − 1 (arguments: group, prime for the ranks, 1 to count transversals), and all extensions. Labels are written as elements of the abstract group (for Z_10: discrete logarithms, 10 for the zero label). `rc.h`: common tools (net axioms, ranks, transversals).
- `check-theorem-m.cpp`: the checks of §4.4. It includes `cone-nets.cpp`.
- `cyclic-planes.cpp`: the search of §5.3; the Desargues test is the rank 2 of a twist (`twist-ranks` contains 2).

### 9.4 §5.1 (`code/order-5-homology`)

First program:

```
./first-search 11 5 types > types-11-5.txt            # 2-net types; 74 seconds (included)
./first-search 9 2 uftypes > types-9-2.txt            # 6.5 minutes (included)
HOMNOCANON=1 HOMMINK=10 ./first-search 9 2 full 0 357 first-9-2.txt    # control, about 16 minutes
./first-search 11 5 full 0 33 first-11.txt            # about 39 minutes
./first-invariants 11 5 nets-first-11.txt             # V0, cyclic 3-subnets, transversals of the saved nets
python first-check-net.py 11 5 first-classes-11.txt   # separate check of the axioms
python first-desargues-count.py 11 5                  # 25 normal-form 2-nets from AG(2,11), 4 completions each
```

The arguments `0 33` are a range of types, so a run can be split. Finished types are appended to the output file (one line each: nodes by k, then maximal nets by k, then planes) and skipped when the command is repeated. Nets with at least 5 classes go to `nets-<output>`. `first-run.log`: the original run of both commands. `first-classes-11.txt`: one representative of each isomorphism class of maximal nets and planes.

Second program:

```
./recheck-lift 11 12 recheck-solutions-11-12.txt     # 14 seconds
./recheck-lift 11 7 recheck-solutions-11-7.txt       # 23 seconds
./recheck-lift 11 6 recheck-solutions-11-6.txt       # 64 seconds
./recheck-lift 11 5 recheck-solutions-11-5.txt       # 27 seconds
python recheck-verify.py recheck-solutions-11-12.txt 11
./recheck-lift 5 6;  ./recheck-lift 7 5;  ./recheck-lift 7 8 recheck-solutions-7-8.txt     # controls, seconds
./recheck-lift 9 5;  ./recheck-lift 9 10 recheck-solutions-9-10.txt
./recheck-order-9-z2                                 # order 9, H = Z_2; seconds
```

The logs are `recheck-11-*.log` and `recheck-control-*.log`.

### 9.5 §5.4 (`code/ladder`)

```
python ladder.py 11                               # the linear system for order 11; a second (also 7, 9, 13; 23 takes 20 seconds)
python primal-only.py 11 5                        # the same with the equations of the lines only
python conference-enum.py 8 conference-8.txt      # 240 matrices; 0.2 seconds
python conference-check.py 7 3 conference-8.txt   # all 240 forced; 3 seconds
python conference-enum.py 12 conference-12.txt    # 725,760 matrices (96 MB, not included); minutes
python conference-check.py 11 5 conference-12-sample.txt   # the sample of 301; minutes
python conference-aut.py 11                       # |Aut| of the Paley matrix: 1320
```

## License

Text: CC BY 4.0. Code: MIT (`code/LICENSE`). See `LICENSE`.
