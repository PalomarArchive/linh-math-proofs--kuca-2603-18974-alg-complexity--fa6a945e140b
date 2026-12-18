module

public import Defs
public import HermiteHasse
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# WeightedBound: Weighted Top-Monomial Bound (Lemma 4)

Formalizes Section 2, Lemma 4 (the weighted top-monomial bound for univariate shifted polynomial
sums `S(y, n) = ∑_{j ∈ I} Q_j(y + a_j(n))` represented in `Polynomial (Polynomial K)` where the
outer indeterminate is `y` and the inner indeterminate is `n`).

## Main Declarations
- `Kuca2603AlgComplexity.bivSupp`: finite support of `(k, a)` pairs with `[n^a y^k] F ≠ 0`.
- `Kuca2603AlgComplexity.wt`: weighted degree `wt_λ(F) = max { a + k * λ : [n^a y^k] F ≠ 0 }`.
- `Kuca2603AlgComplexity.shiftPoly`: bivariate shifted polynomial `Q(y + a(n))`.
- `Kuca2603AlgComplexity.weighted_top_monomial_bound`: Lemma 4, proved by induction on
  `D = max_j deg_n(a_j)` using Lemma 3 (`hermite_hasse_shifted_sum_bound`).
-/

namespace Kuca2603AlgComplexity

open Polynomial

/-! ## Bivariate Support and Weighted Degree -/

/-- Support of `F ∈ K[n][y]` as pairs `(k, a)` where `[n^a y^k] F ≠ 0`. -/
noncomputable def bivSupp {K : Type*} [Semiring K] (F : Polynomial (Polynomial K)) :
    Finset (ℕ × ℕ) :=
  letI := Classical.decEq K
  F.support.biUnion (fun k => (F.coeff k).support.image (fun a => (k, a)))

lemma mem_bivSupp {K : Type*} [Semiring K] {F : Polynomial (Polynomial K)} {k a : ℕ} :
    (k, a) ∈ bivSupp F ↔ (F.coeff k).coeff a ≠ 0 := by
  classical
  simp only [bivSupp, Finset.mem_biUnion, Finset.mem_image, Polynomial.mem_support_iff]
  constructor
  · rintro ⟨k', _, a', ha', hpair⟩
    have hk : k' = k := congrArg Prod.fst hpair
    have ha : a' = a := congrArg Prod.snd hpair
    subst hk; subst ha; exact ha'
  · intro hne
    refine ⟨k, ?_, a, hne, rfl⟩
    intro h0
    rw [h0, Polynomial.coeff_zero] at hne
    exact hne rfl

lemma bivSupp_nonempty_iff {K : Type*} [Semiring K] {F : Polynomial (Polynomial K)} :
    (bivSupp F).Nonempty ↔ F ≠ 0 := by
  constructor
  · rintro ⟨⟨k, a⟩, hmem⟩ h0
    rw [mem_bivSupp, h0, Polynomial.coeff_zero, Polynomial.coeff_zero] at hmem
    exact hmem rfl
  · intro hne
    have hsupp : F.support.Nonempty := Polynomial.support_nonempty.mpr hne
    obtain ⟨k, hk⟩ := hsupp
    have hck : F.coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk
    obtain ⟨a, ha⟩ := Polynomial.support_nonempty.mpr hck
    exact ⟨(k, a), mem_bivSupp.mpr (Polynomial.mem_support_iff.mp ha)⟩

/-- Weighted degree `wt_λ(F) = sup { a + k * λ : [n^a y^k] F ≠ 0 }` (0 if `F = 0`). -/
noncomputable def wt {K : Type*} [Semiring K] (lam : ℕ) (F : Polynomial (Polynomial K)) : ℕ :=
  (bivSupp F).sup (fun p => p.2 + p.1 * lam)

lemma le_wt_of_coeff_ne_zero {K : Type*} [Semiring K] {F : Polynomial (Polynomial K)}
    {lam k a : ℕ} (h : (F.coeff k).coeff a ≠ 0) :
    a + k * lam ≤ wt lam F :=
  Finset.le_sup (f := fun p : ℕ × ℕ => p.2 + p.1 * lam) (mem_bivSupp.mpr h)

lemma coeff_eq_zero_of_wt_lt {K : Type*} [Semiring K] {F : Polynomial (Polynomial K)}
    {lam k a : ℕ} (h : wt lam F < a + k * lam) :
    (F.coeff k).coeff a = 0 := by
  by_contra hne
  exact absurd (le_wt_of_coeff_ne_zero (lam := lam) hne) (Nat.not_le.mpr h)

lemma exists_eq_wt_of_ne_zero {K : Type*} [Semiring K] {F : Polynomial (Polynomial K)}
    (lam : ℕ) (hF : F ≠ 0) :
    ∃ k a : ℕ, (F.coeff k).coeff a ≠ 0 ∧ a + k * lam = wt lam F := by
  obtain ⟨⟨k, a⟩, hmem, heq⟩ :=
    Finset.exists_mem_eq_sup (bivSupp F) (bivSupp_nonempty_iff.mpr hF)
      (fun p : ℕ × ℕ => p.2 + p.1 * lam)
  exact ⟨k, a, mem_bivSupp.mp hmem, heq.symm⟩

lemma wt_sum_le {K : Type*} [Semiring K] {ι : Type*} (s : Finset ι)
    (F : ι → Polynomial (Polynomial K)) (lam : ℕ) :
    wt lam (∑ i ∈ s, F i) ≤ s.sup (fun i => wt lam (F i)) := by
  unfold wt
  rw [Finset.sup_le_iff]
  rintro ⟨k, a⟩ hmem
  rw [mem_bivSupp] at hmem
  have hcoeff : ((∑ i ∈ s, F i).coeff k).coeff a = ∑ i ∈ s, ((F i).coeff k).coeff a := by
    have h1 : (∑ i ∈ s, F i).coeff k = ∑ i ∈ s, (F i).coeff k := by
      rw [← Polynomial.lcoeff_apply, map_sum]; rfl
    rw [h1, ← Polynomial.lcoeff_apply, map_sum]; rfl
  rw [hcoeff] at hmem
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmem
  exact (le_wt_of_coeff_ne_zero (lam := lam) hne).trans (Finset.le_sup (f := fun i => wt lam (F i)) hi)

/-! ## Shifted Polynomials and Top-Weight Extraction -/

/-- The bivariate polynomial `Q(y + a(n)) ∈ K[n][y]`. -/
noncomputable def shiftPoly {K : Type*} [CommRing K] (Q a : Polynomial K) :
    Polynomial (Polynomial K) :=
  Polynomial.taylor a (Q.map Polynomial.C)

lemma taylor_taylor {R : Type*} [CommSemiring R] (a b : R) (P : Polynomial R) :
    Polynomial.taylor b (Polynomial.taylor a P) = Polynomial.taylor (a + b) P := by
  simp only [Polynomial.taylor_apply, Polynomial.comp_assoc, Polynomial.add_comp,
    Polynomial.X_comp, Polynomial.C_comp, map_add]
  congr 1
  ring

lemma taylor_shiftPoly {K : Type*} [CommRing K] (Q a b : Polynomial K) :
    Polynomial.taylor b (shiftPoly Q a) = shiftPoly Q (a + b) :=
  taylor_taylor a b (Q.map Polynomial.C)

/-- `wt_D(Q(y + a(n))) ≤ M * D` whenever `deg Q ≤ M` and `deg_n a ≤ D`. -/
lemma wt_shiftPoly_le {K : Type*} [CommRing K] (Q a : Polynomial K) {M D : ℕ}
    (hQ : Q.natDegree ≤ M) (ha : a.natDegree ≤ D) :
    wt D (shiftPoly Q a) ≤ M * D := by
  unfold wt
  rw [Finset.sup_le_iff]
  rintro ⟨b, e⟩ hmem
  rw [mem_bivSupp] at hmem
  dsimp only [shiftPoly] at hmem
  rw [Polynomial.taylor_coeff] at hmem
  have hexpand : ((Polynomial.hasseDeriv b (Q.map Polynomial.C)).eval a).coeff e =
      ∑ k ∈ Finset.range (M + 1),
        (Polynomial.C (((k.choose b : ℕ) : K) * Q.coeff k) * a ^ (k - b)).coeff e := by
    have hQm : (Q.map Polynomial.C).natDegree ≤ M :=
      (Polynomial.natDegree_map_le (f := Polynomial.C) (p := Q)).trans hQ
    conv_lhs => rw [Polynomial.as_sum_range' (Q.map Polynomial.C) (M + 1) (Nat.lt_succ_of_le hQm)]
    rw [map_sum, ← Polynomial.coe_evalRingHom, map_sum, ← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coe_evalRingHom, Polynomial.hasseDeriv_monomial,
      Polynomial.eval_monomial, Polynomial.coeff_map, map_mul, map_natCast]
  rw [hexpand] at hmem
  obtain ⟨k, hk_mem, hk_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmem
  have hk_le : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
  have hbk : b ≤ k := by
    by_contra hlt
    have hch : k.choose b = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hlt)
    simp [hch] at hk_ne
  rw [Polynomial.coeff_C_mul] at hk_ne
  have ha_ne : (a ^ (k - b)).coeff e ≠ 0 := right_ne_zero_of_mul hk_ne
  have he_le : e ≤ (a ^ (k - b)).natDegree := Polynomial.le_natDegree_of_ne_zero ha_ne
  have hpow_le : (a ^ (k - b)).natDegree ≤ (k - b) * D :=
    (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left (k - b) ha)
  have hcomb : (k - b) * D + b * D = k * D := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hbk]
  calc e + b * D ≤ (k - b) * D + b * D := Nat.add_le_add_right (he_le.trans hpow_le) (b * D)
    _ = k * D := hcomb
    _ ≤ M * D := Nat.mul_le_mul_right D hk_le

/-- The univariate polynomial extracting the weight-`W` slice of `F` at weight `D`. -/
noncomputable def topPoly {K : Type*} [Semiring K] (D W : ℕ) (F : Polynomial (Polynomial K)) :
    Polynomial K :=
  ∑ k ∈ Finset.range (W / D + 1), Polynomial.monomial k ((F.coeff k).coeff (W - k * D))

lemma coeff_topPoly {K : Type*} [Semiring K] {D : ℕ} (hD : 0 < D) (W : ℕ)
    (F : Polynomial (Polynomial K)) (k : ℕ) :
    (topPoly D W F).coeff k = if k * D ≤ W then (F.coeff k).coeff (W - k * D) else 0 := by
  unfold topPoly
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hD]

lemma natDegree_topPoly_le {K : Type*} [Semiring K] (D W : ℕ) (F : Polynomial (Polynomial K)) :
    (topPoly D W F).natDegree ≤ W / D := by
  unfold topPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  exact ⟨Nat.zero_le _, fun k hk => by
    simp only [Function.comp_apply]
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))⟩

lemma topPoly_ne_zero_of_wt_eq {K : Type*} [Semiring K] {D W : ℕ} (hD : 0 < D)
    {F : Polynomial (Polynomial K)} (hF : F ≠ 0) (hW : wt D F = W) :
    topPoly D W F ≠ 0 := by
  obtain ⟨k, a, hne, heq⟩ := exists_eq_wt_of_ne_zero D hF
  rw [hW] at heq
  intro h0
  have hc := congrArg (fun p : Polynomial K => p.coeff k) h0
  rw [Polynomial.coeff_zero, coeff_topPoly hD W F k] at hc
  have hkD : k * D ≤ W := by omega
  simp only [hkD, ↓reduceIte] at hc
  have hsub : W - k * D = a := by omega
  rw [hsub] at hc
  exact hne hc

lemma topPoly_eq_zero_of_wt_lt {K : Type*} [Semiring K] {D W : ℕ} (hD : 0 < D)
    {F : Polynomial (Polynomial K)} (hW : F = 0 ∨ wt D F < W) :
    topPoly D W F = 0 := by
  ext k
  rw [Polynomial.coeff_zero, coeff_topPoly hD W F k]
  split_ifs with hk
  · rcases hW with rfl | hlt
    · simp
    · exact coeff_eq_zero_of_wt_lt (lam := D) (by omega)
  · rfl

/-- Exact coefficient formula for `F(y + α n^D, n)`. -/
private lemma coeff_taylor_monomial {K : Type*} [CommRing K] (F : Polynomial (Polynomial K))
    (D : ℕ) (α : K) (b a : ℕ) :
    ((Polynomial.taylor (Polynomial.monomial D α) F).coeff b).coeff a =
      ∑ k ∈ F.support,
        if (k - b) * D ≤ a then
          ((k.choose b : ℕ) : K) * α ^ (k - b) * (F.coeff k).coeff (a - (k - b) * D)
        else 0 := by
  rw [Polynomial.taylor_coeff]
  conv_lhs => rw [Polynomial.as_sum_support F]
  rw [map_sum, ← Polynomial.coe_evalRingHom, map_sum, ← Polynomial.lcoeff_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.lcoeff_apply, Polynomial.coe_evalRingHom, Polynomial.hasseDeriv_monomial,
    Polynomial.eval_monomial]
  have hpow : (Polynomial.monomial D α) ^ (k - b) =
      Polynomial.C (α ^ (k - b)) * X ^ ((k - b) * D) := by
    rw [Polynomial.monomial_pow, mul_comm D (k - b), Polynomial.C_mul_X_pow_eq_monomial]
  rw [hpow]
  have hrew : ((k.choose b : ℕ) : Polynomial K) * F.coeff k *
      (Polynomial.C (α ^ (k - b)) * X ^ ((k - b) * D)) =
      (Polynomial.C (((k.choose b : ℕ) : K) * α ^ (k - b)) * F.coeff k) *
        X ^ ((k - b) * D) := by
    rw [map_mul, map_natCast]
    ring
  rw [hrew, Polynomial.coeff_mul_X_pow', Polynomial.coeff_C_mul]

/-- The shift `y ↦ y + α n^D` does not increase `wt_D`. -/
lemma wt_taylor_monomial_le {K : Type*} [CommRing K] (F : Polynomial (Polynomial K))
    (D : ℕ) (α : K) :
    wt D (Polynomial.taylor (Polynomial.monomial D α) F) ≤ wt D F := by
  unfold wt
  rw [Finset.sup_le_iff]
  rintro ⟨b, a⟩ hmem
  rw [mem_bivSupp, coeff_taylor_monomial] at hmem
  obtain ⟨k, _, hk_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmem
  split_ifs at hk_ne with hle
  · have hbk : b ≤ k := by
      by_contra hlt
      have hch : k.choose b = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hlt)
      simp [hch] at hk_ne
    have hcoeff_ne : (F.coeff k).coeff (a - (k - b) * D) ≠ 0 := right_ne_zero_of_mul hk_ne
    have hle_wt := le_wt_of_coeff_ne_zero (lam := D) hcoeff_ne
    have heq : (a - (k - b) * D) + k * D = a + b * D := by
      have hmul : (k - b) * D + b * D = k * D := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hbk]
      omega
    rw [heq] at hle_wt
    exact hle_wt
  · exact absurd rfl hk_ne

/-- On the top weight slice `W`, substituting `y ↦ y + α n^D` acts by `Polynomial.taylor α`
on `topPoly D W F`. -/
lemma coeff_taylor_monomial_top {K : Type*} [CommRing K] {D W : ℕ} (hD : 0 < D)
    (F : Polynomial (Polynomial K)) (α : K) {b : ℕ} (hb : b * D ≤ W) :
    ((Polynomial.taylor (Polynomial.monomial D α) F).coeff b).coeff (W - b * D) =
      (Polynomial.taylor α (topPoly D W F)).coeff b := by
  rw [coeff_taylor_monomial]
  have hrhs : (Polynomial.taylor α (topPoly D W F)).coeff b =
      ∑ k ∈ Finset.range (W / D + 1),
        ((k.choose b : ℕ) : K) * α ^ (k - b) * (F.coeff k).coeff (W - k * D) := by
    unfold topPoly
    rw [map_sum, ← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.lcoeff_apply, Polynomial.taylor_coeff, Polynomial.hasseDeriv_monomial,
      Polynomial.eval_monomial]
    ring
  rw [hrhs]
  let _ := Classical.decEq ℕ
  let S := F.support ∪ Finset.range (W / D + 1)
  have h1 : ∑ k ∈ F.support,
      (if (k - b) * D ≤ W - b * D then
        ((k.choose b : ℕ) : K) * α ^ (k - b) * (F.coeff k).coeff (W - b * D - (k - b) * D)
      else 0) =
      ∑ k ∈ S,
      (if (k - b) * D ≤ W - b * D then
        ((k.choose b : ℕ) : K) * α ^ (k - b) * (F.coeff k).coeff (W - b * D - (k - b) * D)
      else 0) := by
    refine Finset.sum_subset Finset.subset_union_left fun k _ hnk => ?_
    have hfk : F.coeff k = 0 := Polynomial.notMem_support_iff.mp hnk
    simp [hfk]
  have h2 : ∑ k ∈ Finset.range (W / D + 1),
      ((k.choose b : ℕ) : K) * α ^ (k - b) * (F.coeff k).coeff (W - k * D) =
      ∑ k ∈ S,
      (if k * D ≤ W then
        ((k.choose b : ℕ) : K) * α ^ (k - b) * (F.coeff k).coeff (W - k * D)
      else 0) := by
    trans ∑ k ∈ Finset.range (W / D + 1),
      (if k * D ≤ W then
        ((k.choose b : ℕ) : K) * α ^ (k - b) * (F.coeff k).coeff (W - k * D)
      else 0)
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hle : k * D ≤ W :=
        (Nat.le_div_iff_mul_le hD).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      simp [hle]
    · refine Finset.sum_subset Finset.subset_union_right fun k _ hnk => ?_
      have hgt : ¬ k * D ≤ W := by
        rw [← Nat.le_div_iff_mul_le hD]
        intro hle
        exact hnk (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      simp [hgt]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hbk : b ≤ k
  · have hmul : (k - b) * D + b * D = k * D := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hbk]
    have hiff : (k - b) * D ≤ W - b * D ↔ k * D ≤ W := by omega
    by_cases hkW : k * D ≤ W
    · have hsub : W - b * D - (k - b) * D = W - k * D := by omega
      simp [hiff.mpr hkW, hkW, hsub]
    · simp [mt hiff.mp hkW, hkW]
  · have hch : k.choose b = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hbk)
    simp [hch]

/-! ## Lemma 4: Weighted Top-Monomial Bound -/

/-- **Lemma 4 (Weighted Top-Monomial Bound, Section 2).**
Let `a_j ∈ K[n]` (`j ∈ I`, `I` nonempty) be pairwise distinct with `a_j(0) = 0` and
`deg_n a_j ≤ D`, and let `Q_j ∈ K[y] \ {0}` have maximum degree `M` over a field `K` where
`C(q, k) ≠ 0` for all `0 ≤ k ≤ q ≤ M`. For `S(y, n) = ∑_{j ∈ I} Q_j(y + a_j(n))`:
1. If `S = 0`, then `M + 2 ≤ |I|`.
2. If `S ≠ 0`, then for every `λ > D`, every monomial `n^{a'} y^k` of `S` attaining `wt_λ(S)`
   satisfies `M + 1 ≤ k + |I|`. -/
theorem weighted_top_monomial_bound
    {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
    (D : ℕ) :
    ∀ (I : Finset ι) (a Q : ι → Polynomial K) (M : ℕ),
      I.Nonempty →
      (∀ j ∈ I, (a j).eval 0 = 0) →
      (∀ j ∈ I, (a j).natDegree ≤ D) →
      Set.InjOn a I →
      (∀ j ∈ I, Q j ≠ 0) →
      (∀ j ∈ I, (Q j).natDegree ≤ M) →
      (∃ j ∈ I, (Q j).natDegree = M) →
      (∀ q ≤ M, ∀ k ≤ q, ((q.choose k : ℕ) : K) ≠ 0) →
      let S := ∑ j ∈ I, shiftPoly (Q j) (a j)
      (S = 0 → M + 2 ≤ I.card) ∧
      (S ≠ 0 → ∀ lam > D, ∀ k a', (S.coeff k).coeff a' ≠ 0 →
        a' + k * lam = wt lam S → M + 1 ≤ k + I.card) := by
  classical
  induction D with
  | zero =>
    intro I a Q M hI ha0 haD ha_inj hQ_ne hQ_le hQ_eq _ S
    have ha_zero : ∀ j ∈ I, a j = 0 := by
      intro j hj
      have hdeg0 : (a j).natDegree = 0 := Nat.eq_zero_of_le_zero (haD j hj)
      have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hev := ha0 j hj
      rw [hC, Polynomial.eval_C] at hev
      rw [hC, hev, map_zero]
    obtain ⟨j₀, hj₀⟩ := hI
    have hI_eq : I = {j₀} := by
      ext j
      simp only [Finset.mem_singleton]
      exact ⟨fun hj => ha_inj hj hj₀ ((ha_zero j hj).trans (ha_zero j₀ hj₀).symm),
        fun h => h ▸ hj₀⟩
    have hM_eq : (Q j₀).natDegree = M := by
      obtain ⟨j₁, hj₁, hdeg⟩ := hQ_eq
      rw [hI_eq, Finset.mem_singleton] at hj₁
      rwa [hj₁] at hdeg
    have hS_eq : S = (Q j₀).map Polynomial.C := by
      dsimp only [S]
      rw [hI_eq, Finset.sum_singleton, ha_zero j₀ hj₀]
      simp [shiftPoly]
    have hS_ne : S ≠ 0 := by
      rw [hS_eq]
      intro h0
      have hQ0 : Q j₀ = 0 := Polynomial.map_injective Polynomial.C Polynomial.C_injective
        (by rw [h0, Polynomial.map_zero])
      exact hQ_ne j₀ hj₀ hQ0
    refine ⟨fun hS0 => absurd hS0 hS_ne, fun _ lam hlam k a' hne hwt => ?_⟩
    have hlead : (S.coeff M).coeff 0 ≠ 0 := by
      rw [hS_eq, Polynomial.coeff_map, Polynomial.coeff_C_zero, ← hM_eq]
      exact Polynomial.leadingCoeff_ne_zero.mpr (hQ_ne j₀ hj₀)
    have hM_le : M * lam ≤ wt lam S := by
      simpa [zero_add] using le_wt_of_coeff_ne_zero (lam := lam) hlead
    have ha'_zero : a' = 0 := by
      rw [hS_eq, Polynomial.coeff_map] at hne
      by_contra ha'0
      simp [Polynomial.coeff_C, ha'0] at hne
    rw [ha'_zero, zero_add] at hwt
    have hMk : M ≤ k := by
      have : M * lam ≤ k * lam := hwt ▸ hM_le
      exact Nat.le_of_mul_le_mul_right this hlam
    rw [hI_eq, Finset.card_singleton]
    omega
  | succ D' ih =>
    intro I a Q M hI ha0 haD ha_inj hQ_ne hQ_le hQ_eq hchar S
    let D : ℕ := D' + 1
    have hD_pos : 0 < D := Nat.succ_pos D'
    -- Partition I by the leading degree-D coefficient α = [n^D] a_j(n).
    let A : Finset K := I.image (fun j => (a j).coeff D)
    let C : K → Finset ι := fun α => I.filter (fun j => (a j).coeff D = α)
    let aSub : K → ι → Polynomial K := fun α j => a j - Polynomial.monomial D α
    let MSub : K → ℕ := fun α => (C α).sup (fun j => (Q j).natDegree)
    let SSub : K → Polynomial (Polynomial K) := fun α => ∑ j ∈ C α, shiftPoly (Q j) (aSub α j)
    have hC_ne : ∀ α ∈ A, (C α).Nonempty := by
      intro α hα
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hα
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
    have hC_sub : ∀ α, C α ⊆ I := fun _ => Finset.filter_subset _ _
    have hcard_sum : ∑ α ∈ A, (C α).card = I.card :=
      Finset.card_eq_sum_card_fiberwise (f := fun j => (a j).coeff D)
        (fun j hj => Finset.mem_image_of_mem _ hj) |>.symm
    have hS_decomp : S = ∑ α ∈ A, Polynomial.taylor (Polynomial.monomial D α) (SSub α) := by
      dsimp only [S, SSub]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun j => (a j).coeff D)
        (fun j hj => Finset.mem_image_of_mem _ hj)]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [taylor_shiftPoly]
      dsimp only [aSub]
      rw [sub_add_cancel]
    have hMSub_le : ∀ α ∈ A, MSub α ≤ M := by
      intro α _
      rw [Finset.sup_le_iff]
      intro j hj
      exact hQ_le j (hC_sub α hj)
    -- Apply the induction hypothesis to every cluster C α.
    have hIH : ∀ α ∈ A,
        (SSub α = 0 → MSub α + 2 ≤ (C α).card) ∧
        (SSub α ≠ 0 → ∀ lam > D', ∀ k a', ((SSub α).coeff k).coeff a' ≠ 0 →
          a' + k * lam = wt lam (SSub α) → MSub α + 1 ≤ k + (C α).card) := by
      intro α hα
      have hne := hC_ne α hα
      obtain ⟨j_max, hj_max, hM_att⟩ :=
        Finset.exists_mem_eq_sup (C α) hne (fun j => (Q j).natDegree)
      refine ih (C α) (aSub α) Q (MSub α) hne ?_ ?_ ?_ ?_ ?_ ⟨j_max, hj_max, hM_att.symm⟩ ?_
      · intro j hj
        dsimp only [aSub]
        rw [Polynomial.eval_sub, ha0 j (hC_sub α hj), Polynomial.eval_monomial,
          zero_pow hD_pos.ne', mul_zero, sub_zero]
      · intro j hj
        have hjI : j ∈ I := hC_sub α hj
        have hcoeffD : (a j).coeff D = α := (Finset.mem_filter.mp hj).2
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro n hn
        dsimp only [aSub]
        rw [Polynomial.coeff_sub, Polynomial.coeff_monomial, Finsupp.single_apply]
        by_cases hnD : n = D
        · subst hnD; simp [hcoeffD]
        · simp only [Ne.symm hnD, ↓reduceIte, sub_zero]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt ((haD j hjI).trans_lt (by omega))
      · intro j₁ hj₁ j₂ hj₂ heq
        dsimp only [aSub] at heq
        exact ha_inj (hC_sub α hj₁) (hC_sub α hj₂) (sub_left_inj.mp heq)
      · intro j hj; exact hQ_ne j (hC_sub α hj)
      · intro j hj; exact Finset.le_sup (f := fun j => (Q j).natDegree) hj
      · intro q hq k hk; exact hchar q (hq.trans (hMSub_le α hα)) k hk
    -- Pick α₀ containing a polynomial of maximum degree M.
    obtain ⟨j₀, hj₀, hdeg_j₀⟩ := hQ_eq
    let α₀ : K := (a j₀).coeff D
    have hα₀_mem : α₀ ∈ A := Finset.mem_image_of_mem _ hj₀
    have hj₀_C : j₀ ∈ C α₀ := Finset.mem_filter.mpr ⟨hj₀, rfl⟩
    have hMSub_α₀ : MSub α₀ = M :=
      le_antisymm (hMSub_le α₀ hα₀_mem)
        (hdeg_j₀ ▸ Finset.le_sup (f := fun j => (Q j).natDegree) hj₀_C)
    -- Bound wt_D(SSub α) ≤ MSub α * D for all α ∈ A.
    have hwt_Sub_le : ∀ α ∈ A, wt D (SSub α) ≤ MSub α * D := by
      intro α hα
      refine (wt_sum_le (C α) (fun j => shiftPoly (Q j) (aSub α j)) D).trans ?_
      rw [Finset.sup_le_iff]
      intro j hj
      have ha_sub_deg : (aSub α j).natDegree ≤ D := by
        have hcoeffD : (a j).coeff D = α := (Finset.mem_filter.mp hj).2
        refine (Polynomial.natDegree_sub_le _ _).trans ?_
        exact max_le (haD j (hC_sub α hj)) (Polynomial.natDegree_monomial_le _)
      exact wt_shiftPoly_le (Q j) (aSub α j)
        (Finset.le_sup (f := fun j => (Q j).natDegree) hj) ha_sub_deg
    -- Split on whether any cluster SSub α is nonzero.
    let U_nz : Finset K := A.filter (fun α => SSub α ≠ 0)
    by_cases hUnz : U_nz.Nonempty
    · -- Nonempty nonzero clusters: extract top weight Wstar and apply Lemma 3.
      let Wstar : ℕ := U_nz.sup (fun α => wt D (SSub α))
      let Ustar : Finset K := U_nz.filter (fun α => wt D (SSub α) = Wstar)
      have hU_star_ne : Ustar.Nonempty := by
        obtain ⟨α, hα, heq⟩ := Finset.exists_mem_eq_sup U_nz hUnz (fun α => wt D (SSub α))
        exact ⟨α, Finset.mem_filter.mpr ⟨hα, heq.symm⟩⟩
      let q : ℕ := Wstar / D
      have hU_star_sub_nz : Ustar ⊆ U_nz := Finset.filter_subset _ _
      have hU_nz_sub_A : U_nz ⊆ A := Finset.filter_subset _ _
      have hU_star_sub_A : Ustar ⊆ A := hU_star_sub_nz.trans hU_nz_sub_A
      have hq_le_MSub : ∀ α ∈ Ustar, q ≤ MSub α := by
        intro α hα
        have hW_eq : wt D (SSub α) = Wstar := (Finset.mem_filter.mp hα).2
        have hW_le : Wstar ≤ MSub α * D := hW_eq ▸ hwt_Sub_le α (hU_star_sub_A hα)
        exact Nat.div_le_of_le_mul (by rw [mul_comm]; exact hW_le)
      have hq_le_M : q ≤ M := by
        obtain ⟨α, hα⟩ := hU_star_ne
        exact (hq_le_MSub α hα).trans (hMSub_le α (hU_star_sub_A hα))
      let R : K → Polynomial K := fun α => topPoly D Wstar (SSub α)
      have hR_ne : ∀ α ∈ Ustar, R α ≠ 0 := fun α hα =>
        topPoly_ne_zero_of_wt_eq hD_pos (Finset.mem_filter.mp (hU_star_sub_nz hα)).2
          (Finset.mem_filter.mp hα).2
      have hR_deg : ∀ α ∈ Ustar, (R α).natDegree ≤ q := fun α _ => natDegree_topPoly_le D Wstar _
      let p : K → ℕ := fun α =>
        if h : (R α).support.Nonempty then (R α).support.min' h else 0
      have hp_mem : ∀ α ∈ Ustar, p α ∈ (R α).support := by
        intro α hα
        have hsupp : (R α).support.Nonempty := Polynomial.support_nonempty.mpr (hR_ne α hα)
        dsimp only [p]
        simp only [hsupp, ↓reduceDIte]
        exact Finset.min'_mem _ hsupp
      have hp_nz : ∀ α ∈ Ustar, (R α).coeff (p α) ≠ 0 :=
        fun α hα => Polynomial.mem_support_iff.mp (hp_mem α hα)
      have hp_le : ∀ α ∈ Ustar, p α ≤ q := fun α hα =>
        (Polynomial.le_natDegree_of_ne_zero (hp_nz α hα)).trans (hR_deg α hα)
      have hp_min : ∀ α ∈ Ustar, ∀ k < p α, (R α).coeff k = 0 := by
        intro α hα k hk
        by_contra hne
        have hk_mem : k ∈ (R α).support := Polynomial.mem_support_iff.mpr hne
        have hsupp : (R α).support.Nonempty := Polynomial.support_nonempty.mpr (hR_ne α hα)
        have hle : p α ≤ k := by
          dsimp only [p]; simp only [hsupp, ↓reduceDIte]; exact Finset.min'_le _ k hk_mem
        omega
      -- Clusterwise bound from IH(2) at λ = D > D'.
      have hcluster_bound : ∀ α ∈ Ustar, (q - p α + 1) + (MSub α - q) ≤ (C α).card := by
        intro α hα
        have hR_coeff := hp_nz α hα
        rw [coeff_topPoly hD_pos Wstar (SSub α) (p α)] at hR_coeff
        have hpD_le : p α * D ≤ Wstar := by
          by_contra hgt
          simp [hgt] at hR_coeff
        simp only [hpD_le, ↓reduceIte] at hR_coeff
        have hW_eq : wt D (SSub α) = Wstar := (Finset.mem_filter.mp hα).2
        have hSub_ne : SSub α ≠ 0 := (Finset.mem_filter.mp (hU_star_sub_nz hα)).2
        have hstep := (hIH α (hU_star_sub_A hα)).2 hSub_ne D (Nat.lt_succ_self D')
          (p α) (Wstar - p α * D) hR_coeff (by omega)
        have h1 := hp_le α hα
        have h2 := hq_le_MSub α hα
        omega
      -- Aggregate counting bound: ∑_{α ∈ Ustar} (q - p α + 1) + (M - q) ≤ |I|.
      have hcount_bound : (∑ α ∈ Ustar, (q - p α + 1)) + (M - q) ≤ I.card := by
        by_cases hα₀_in : α₀ ∈ Ustar
        · have hsum_split : (∑ α ∈ Ustar, (q - p α + 1)) + (M - q) =
              ((q - p α₀ + 1) + (MSub α₀ - q)) +
                ∑ α ∈ Ustar.erase α₀, (q - p α + 1) := by
            rw [hMSub_α₀, ← Finset.add_sum_erase _ _ hα₀_in]
            omega
          rw [hsum_split]
          have h1 := hcluster_bound α₀ hα₀_in
          have h2 : ∑ α ∈ Ustar.erase α₀, (q - p α + 1) ≤ ∑ α ∈ Ustar.erase α₀, (C α).card := by
            refine Finset.sum_le_sum fun α hα => ?_
            have := hcluster_bound α (Finset.mem_of_mem_erase hα)
            omega
          have h3 : (C α₀).card + ∑ α ∈ Ustar.erase α₀, (C α).card = ∑ α ∈ Ustar, (C α).card :=
            Finset.add_sum_erase Ustar (fun α => (C α).card) hα₀_in
          have h4 : ∑ α ∈ Ustar, (C α).card ≤ ∑ α ∈ A, (C α).card :=
            Finset.sum_le_sum_of_subset hU_star_sub_A
          omega
        · have hU_bound : ∑ α ∈ Ustar, (q - p α + 1) ≤ ∑ α ∈ Ustar, (C α).card := by
            refine Finset.sum_le_sum fun α hα => ?_
            have := hcluster_bound α hα
            omega
          have hα₀_bound : M - q ≤ (C α₀).card := by
            by_cases hS0 : SSub α₀ = 0
            · have hcard0 := (hIH α₀ hα₀_mem).1 hS0
              rw [hMSub_α₀] at hcard0
              exact (Nat.sub_le M q).trans (by omega)
            · have hα₀_nz : α₀ ∈ U_nz := Finset.mem_filter.mpr ⟨hα₀_mem, hS0⟩
              have hwt_le : wt D (SSub α₀) ≤ Wstar :=
                Finset.le_sup (f := fun α => wt D (SSub α)) hα₀_nz
              obtain ⟨k₀, a₀, hne₀, hwt₀⟩ := exists_eq_wt_of_ne_zero D hS0
              have hstep := (hIH α₀ hα₀_mem).2 hS0 D (Nat.lt_succ_self D') k₀ a₀ hne₀ hwt₀
              rw [hMSub_α₀] at hstep
              have hk₀_le_q : k₀ ≤ q := (Nat.le_div_iff_mul_le hD_pos).mpr (by omega)
              dsimp only [q] at hk₀_le_q ⊢
              omega
          have hdisj : (∑ α ∈ Ustar, (C α).card) + (C α₀).card ≤ ∑ α ∈ A, (C α).card := by
            have hsub : insert α₀ Ustar ⊆ A := Finset.insert_subset hα₀_mem hU_star_sub_A
            have hsum_ins := Finset.sum_le_sum_of_subset (f := fun α => (C α).card) hsub
            rw [Finset.sum_insert hα₀_in] at hsum_ins
            omega
          omega
      -- Relate top slice of S to R_top := ∑_{α ∈ Ustar} taylor α (R α).
      let R_top : Polynomial K := ∑ α ∈ Ustar, Polynomial.taylor α (R α)
      have hwt_S_le : wt D S ≤ Wstar := by
        rw [hS_decomp]
        refine (wt_sum_le A (fun α => Polynomial.taylor (Polynomial.monomial D α) (SSub α)) D).trans ?_
        rw [Finset.sup_le_iff]
        intro α hα
        refine (wt_taylor_monomial_le (SSub α) D α).trans ?_
        by_cases hS0 : SSub α = 0
        · simp [hS0, wt, bivSupp]
        · exact Finset.le_sup (f := fun α => wt D (SSub α)) (Finset.mem_filter.mpr ⟨hα, hS0⟩)
      have htop_slice : ∀ b, b * D ≤ Wstar → ((S.coeff b).coeff (Wstar - b * D)) = R_top.coeff b := by
        intro b hb
        rw [hS_decomp]
        have hsum_coeff : ((∑ α ∈ A, Polynomial.taylor (Polynomial.monomial D α) (SSub α)).coeff b).coeff
            (Wstar - b * D) =
            ∑ α ∈ A, ((Polynomial.taylor (Polynomial.monomial D α) (SSub α)).coeff b).coeff
              (Wstar - b * D) := by
          have h1 : (∑ α ∈ A, Polynomial.taylor (Polynomial.monomial D α) (SSub α)).coeff b =
              ∑ α ∈ A, (Polynomial.taylor (Polynomial.monomial D α) (SSub α)).coeff b := by
            rw [← Polynomial.lcoeff_apply, map_sum]; rfl
          rw [h1, ← Polynomial.lcoeff_apply, map_sum]; rfl
        rw [hsum_coeff]
        have hRtop_coeff : R_top.coeff b = ∑ α ∈ Ustar, (Polynomial.taylor α (R α)).coeff b := by
          dsimp only [R_top]
          rw [← Polynomial.lcoeff_apply, map_sum]
          rfl
        rw [hRtop_coeff]
        symm
        refine (Finset.sum_subset hU_star_sub_A ?_).trans (Finset.sum_congr rfl fun α _ => ?_)
        · intro α hα hnot
          have hlt : SSub α = 0 ∨ wt D (SSub α) < Wstar := by
            by_cases hS0 : SSub α = 0
            · exact Or.inl hS0
            · right
              have hnz : α ∈ U_nz := Finset.mem_filter.mpr ⟨hα, hS0⟩
              have hle : wt D (SSub α) ≤ Wstar := Finset.le_sup (f := fun α => wt D (SSub α)) hnz
              have hne : wt D (SSub α) ≠ Wstar := fun heq =>
                hnot (Finset.mem_filter.mpr ⟨hnz, heq⟩)
              omega
          have hR0 : R α = 0 := topPoly_eq_zero_of_wt_lt hD_pos hlt
          rw [hR0, map_zero, Polynomial.coeff_zero]
        · exact (coeff_taylor_monomial_top hD_pos (SSub α) α hb).symm
      -- Apply Lemma 3 (Hermite-Hasse shifted-sum bound) to R_top at ceiling q ≤ M.
      have hL3 := hermite_hasse_shifted_sum_bound Ustar hU_star_ne q
        (fun k hk => hchar q hq_le_M k hk) id (Set.injOn_id _) R hR_deg p hp_le hp_nz hp_min
      dsimp only [id] at hL3
      change (R_top = 0 → q + 2 ≤ ∑ α ∈ Ustar, (q - p α + 1)) ∧
        (R_top ≠ 0 → q + 1 ≤ R_top.natDegree + ∑ α ∈ Ustar, (q - p α + 1)) at hL3
      refine ⟨fun hS0 => ?_, fun _ lam hlam k a' hne hwt => ?_⟩
      · have hRtop0 : R_top = 0 := by
          have hRtop_deg : R_top.natDegree ≤ q := by
            refine (Polynomial.natDegree_sum_le Ustar _).trans ?_
            rw [Finset.fold_max_le]
            exact ⟨Nat.zero_le q, fun α hα => by
              simp only [Function.comp_apply, Polynomial.natDegree_taylor]
              exact hR_deg α hα⟩
          ext b
          rw [Polynomial.coeff_zero]
          by_cases hbq : b ≤ q
          · have hbD : b * D ≤ Wstar := (Nat.le_div_iff_mul_le hD_pos).mp hbq
            rw [← htop_slice b hbD, hS0, Polynomial.coeff_zero, Polynomial.coeff_zero]
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hbound := hL3.1 hRtop0
        omega
      · by_cases hRtop0 : R_top = 0
        · have hbound := hL3.1 hRtop0
          omega
        · have hbound := hL3.2 hRtop0
          let k₀ : ℕ := R_top.natDegree
          have hk₀_le_q : k₀ ≤ q := by
            refine (Polynomial.natDegree_sum_le Ustar _).trans ?_
            rw [Finset.fold_max_le]
            exact ⟨Nat.zero_le q, fun α hα => by
              simp only [Function.comp_apply, Polynomial.natDegree_taylor]
              exact hR_deg α hα⟩
          have hk₀D : k₀ * D ≤ Wstar := (Nat.le_div_iff_mul_le hD_pos).mp hk₀_le_q
          have hk₀_ne : (S.coeff k₀).coeff (Wstar - k₀ * D) ≠ 0 := by
            rw [htop_slice k₀ hk₀D]
            exact Polynomial.leadingCoeff_ne_zero.mpr hRtop0
          have hwt_lam_ge : (Wstar - k₀ * D) + k₀ * lam ≤ a' + k * lam := by
            rw [hwt]
            exact le_wt_of_coeff_ne_zero (lam := lam) hk₀_ne
          have hwt_D_le : a' + k * D ≤ Wstar :=
            (le_wt_of_coeff_ne_zero (lam := D) hne).trans hwt_S_le
          have hk₀_le_k : k₀ ≤ k := by
            have h1 : Wstar + k₀ * (lam - D) = (Wstar - k₀ * D) + k₀ * lam := by
              have hmul : k₀ * (lam - D) + k₀ * D = k₀ * lam := by
                rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hlam)]
              omega
            have h2 : a' + k * lam = (a' + k * D) + k * (lam - D) := by
              have hmul : k * D + k * (lam - D) = k * lam := by
                rw [← Nat.mul_add, Nat.add_sub_cancel' (Nat.le_of_lt hlam)]
              omega
            have h3 : k₀ * (lam - D) ≤ k * (lam - D) := by omega
            exact Nat.le_of_mul_le_mul_right h3 (Nat.sub_pos_of_lt hlam)
          omega
    · -- All clusters SSub α vanish, so S = 0 and IH(1) on C α₀ yields M + 2 ≤ |C α₀| ≤ |I|.
      have hSub0 : ∀ α ∈ A, SSub α = 0 := by
        intro α hα
        by_contra hne
        exact hUnz ⟨α, Finset.mem_filter.mpr ⟨hα, hne⟩⟩
      have hS0 : S = 0 := by
        rw [hS_decomp]
        refine Finset.sum_eq_zero fun α hα => ?_
        rw [hSub0 α hα, map_zero]
      refine ⟨fun _ => ?_, fun hSne => absurd hS0 hSne⟩
      have hstep := (hIH α₀ hα₀_mem).1 (hSub0 α₀ hα₀_mem)
      rw [hMSub_α₀] at hstep
      have hcard_le : (C α₀).card ≤ I.card := Finset.card_le_card (hC_sub α₀)
      omega

end Kuca2603AlgComplexity

end
