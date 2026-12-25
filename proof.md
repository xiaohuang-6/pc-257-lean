# Proof Summary: `primeSquareAnnularCMI` (PC-000257)

This document explains the complete Lean 4 proof of `primeSquareAnnularCMI` in [`submission/Solution.lean`](submission/Solution.lean) against the registered `PC-000257` V1 challenge (`Challenge.lean`, Lean `v4.35.0` + Mathlib + Physlib).

## Theorem statement

For any prime $p$, integers $1 \le r \le L$ and $q \ge 1$, and any `code : LocalCSS (p ^ 2) L q r` with check groups $X = \text{code.xChecks}$ and $Z = \text{code.zChecks}$ on the finite open square lattice `Site L q = Fin (6 * L) × Fin (6 * L) × Fin q`:

1. **Exact finite CMI transfer identity:**
   $$\mathcal I(S) = \mathcal I(S_1) + \mathcal I(S_2) + \mathcal I(D_X + D_Z),$$
   where
   - $S(R) = |R|\log(p^2) - \log|X_R| - \log|Z_R|$,
   - $S_1(R) = |R|\log p - \log|(X^{\rm res})_R| - \log|(Z^{\rm tor})_R|$,
   - $S_2(R) = |R|\log p - \log|(X^{\rm tor})_R| - \log|(Z^{\rm res})_R|$,
   - $D_G(R) = \log|(G^{\rm res})_R| - \log|\pi(G_R)|$,
   - $\mathcal I(f) = f(AB) + f(BC) - f(B) - f(ABC)$.

2. **Additivity under independent lift obstructions:**
   If both `independentLiftObstructions X` and `independentLiftObstructions Z` hold, then
   $$\mathcal I(S) = \mathcal I(S_1) + \mathcal I(S_2).$$

## Proof architecture

All auxiliary results are proved as `private` lemmas in `namespace PC000257` so the exported declarations match `Challenge.lean` declaration by declaration.

### Part 1: Short exact sequence of localized check groups

Let $\pi : (\mathbb Z/p^2\mathbb Z)^V \to (\mathbb Z/p\mathbb Z)^V$ be `reduce p L q` (slotwise reduction mod $p$) and $\iota : (\mathbb Z/p\mathbb Z)^V \to (\mathbb Z/p^2\mathbb Z)^V$ be `includeTorsion p L q` (slotwise `torsionDigit p`, $a \mapsto pa \bmod p^2$).

1. **Injectivity of $\iota$** (`torsionDigit_injective`, `includeTorsion_injective`):
   For prime $p$ and $a \in \mathbb Z/p\mathbb Z$ with canonical representative $a.\mathrm{val} < p$, we have $\mathrm{torsionDigit}_p(a) = (p \cdot a.\mathrm{val} \bmod p^2)$. If $p^2 \mid p \cdot a.\mathrm{val}$, canceling $p \ne 0$ gives $p \mid a.\mathrm{val}$, forcing $a.\mathrm{val} = 0$ and $a = 0$.

2. **Exactness at $(\mathbb Z/p^2\mathbb Z)^V$** (`castHom_eq_zero_iff_mem_range_torsionDigit`, `reduce_eq_zero_iff_mem_range_includeTorsion`):
   An element $x \in \mathbb Z/p^2\mathbb Z$ reduces to $0 \pmod p$ iff $p \mid x.\mathrm{val}$, iff $x = p k \bmod p^2 = \mathrm{torsionDigit}_p(k \bmod p)$ for some $k \in \mathbb N$. Applying this slotwise gives $\ker(\pi) = \operatorname{im}(\iota)$.

3. **Cardinality factorization on every region $R$** (`card_localized_eq_card_liftable_mul_card_localized_torsion`):
   Restrict $\pi$ to $\varphi : G_R \to (\mathbb Z/p\mathbb Z)^V$.
   - Its image is $\operatorname{im}(\varphi) = \pi(G_R) = \mathrm{liftable}\;G\;R$ by definition.
   - Its kernel consists of $a \in G_R$ with $\pi(a) = 0$. By exactness, $a = \iota(b)$ for a unique $b \in (\mathbb Z/p\mathbb Z)^V$. Then $a \in G \iff b \in \iota^{-1}(G) = G^{\rm tor}$, and since $\mathrm{torsionDigit}_p$ is injective and sends $0 \mapsto 0$, $a$ vanishes outside $R$ iff $b$ vanishes outside $R$. Thus $\ker(\varphi) \cong (G^{\rm tor})_R$.
   - By the first isomorphism theorem and Lagrange's theorem on the finite group $G_R$ (finite because $p$ is prime, so $p, p^2 > 0$, and $V$ is finite),
     $$|G_R| = |\mathrm{liftable}\;G\;R| \cdot |(G^{\rm tor})_R|.$$

4. **Pointwise entropy identity** (`logCount_localized_eq`, `cssEntropy_primeSquare_decomp`):
   All subgroup cardinalities are strictly positive (each contains $0$). Taking logarithms gives
   $$\log|G_R| = \log|\mathrm{liftable}\;G\;R| + \log|(G^{\rm tor})_R|.$$
   Using $\log(p^2) = \log p + \log p$ and $D_G(R) = \log|(G^{\rm res})_R| - \log|\mathrm{liftable}\;G\;R|$ yields, for every region $R$,
   $$S(R) = S_1(R) + S_2(R) + D_X(R) + D_Z(R).$$
   Applying the linear operator `annularCMI` proves Part 1.

*(Remark: Part 1 holds pointwise for every pair of additive subgroups $X, Z \le (\mathbb Z/p^2\mathbb Z)^V$ and every region $R \subseteq V$; it does not require `commutes`, `complete`, `localX`, `localZ`, or the size inequalities $1 \le r \le L$, $q > 0$, which are kept verbatim in the theorem signature to match `Challenge.lean`.)*

### Part 2: Vanishing of the defect CMI from exactness of obstructions

Fix an additive subgroup $G \le (\mathbb Z/p^2\mathbb Z)^V$ satisfying `independentLiftObstructions G`.

1. **Obstruction quotient groups** (`liftable_le_localized_residue`, `residueLiftDefect_eq_log_card_obstruction`):
   Since $\pi$ preserves vanishing outside $R$, $\mathrm{liftable}\;G\;R \le (G^{\rm res})_R$. Define the finite abelian quotient
   $$O_R(G) = (G^{\rm res})_R \big/ \bigl(\mathrm{liftable}\;G\;R \text{ viewed inside } (G^{\rm res})_R\bigr).$$
   By Lagrange's theorem and the bijection between $\mathrm{liftable}\;G\;R$ and its copy inside $(G^{\rm res})_R$,
   $$D_G(R) = \log|(G^{\rm res})_R| - \log|\mathrm{liftable}\;G\;R| = \log|O_R(G)|.$$

2. **Functorial inclusions** (`supportedIn_mono`, `localized_mono`, `liftable_mono`, `obstructionIncl`, `obstructionIncl_comp`):
   For $R_1 \subseteq R_2$, both $(G^{\rm res})_{R_1} \le (G^{\rm res})_{R_2}$ and $\mathrm{liftable}\;G\;R_1 \le \mathrm{liftable}\;G\;R_2$, inducing homomorphisms $O_{R_1}(G) \to O_{R_2}(G)$ that compose strictly. On the annulus regions, `Finset.subset_union_*` gives $B \subseteq AB$, $B \subseteq BC$, $AB \subseteq ABC$, and $BC \subseteq ABC$.

3. **Short exact sequence and cardinality identity** (`annularCMI_residueLiftDefect_eq_zero`):
   Define
   $$f : O_B \to O_{AB} \oplus O_{BC}, \quad [b] \mapsto ([b], [-b]),$$
   $$g : O_{AB} \oplus O_{BC} \to O_{ABC}, \quad ([a], [c]) \mapsto [a + c].$$
   The three clauses of `independentLiftObstructions G` directly yield:
   - $\ker(f) = 0$ (injectivity of $f$),
   - $\operatorname{im}(f) = \ker(g)$ (exactness in the middle; the inclusion $\operatorname{im}(f) \le \ker(g)$ uses functoriality and $x + (-x) = 0$),
   - $\operatorname{im}(g) = O_{ABC}$ (surjectivity of $g$).

   By the first isomorphism theorem and Lagrange's theorem on the finite group $O_{AB} \oplus O_{BC}$,
   $$|O_{AB}| \cdot |O_{BC}| = |O_{AB} \oplus O_{BC}| = |\operatorname{im}(g)| \cdot |\ker(g)| = |O_{ABC}| \cdot |O_B|.$$
   Taking $\log$ (all factors positive) gives $\mathcal I(D_G) = 0$.

4. Applying this to $X$ and $Z$ and using linearity $\mathcal I(D_X + D_Z) = \mathcal I(D_X) + \mathcal I(D_Z) = 0$ yields $\mathcal I(S) = \mathcal I(S_1) + \mathcal I(S_2)$.

## Scope and limitations

- The proof establishes exactly the registered finite V1 theorem `primeSquareAnnularCMI`.
- It does not identify $\mathcal I(S_1), \mathcal I(S_2)$ with $2\log\mathcal D$ for the parent anyon theory, does not prove uniform large-annulus bounds, and does not cover arbitrary composite dimensions $d$ or non-CSS / non-stabilizer gapped states.
- Standard Lean axioms used (verified via `#print axioms primeSquareAnnularCMI`): `[propext, Classical.choice, Quot.sound]`.
