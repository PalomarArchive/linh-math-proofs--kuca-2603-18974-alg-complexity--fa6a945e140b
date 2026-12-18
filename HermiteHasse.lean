module

public import Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# HermiteHasse: Unconditional Hermite–Hasse Shifted-Sum Degree Bound (Lemma 3)

Formalizes Section 2, Lemma 3 (the unconditional Hermite–Hasse shifted-sum degree bound):
given pairwise distinct shifts `α_u ∈ K` and nonzero polynomials `P_u ∈ K[T]` of degree at most `q`
with minimum nonzero exponent `p_u` over a field `K` in which `C(q, k) ≠ 0` for all `0 ≤ k ≤ q`,
the shifted sum `S(T) = ∑_{u ∈ U} P_u(T + α_u)` satisfies
* `q + 2 ≤ ∑_{u ∈ U} (q - p_u + 1)` if `S = 0`, and
* `q + 1 ≤ S.natDegree + ∑_{u ∈ U} (q - p_u + 1)` if `S ≠ 0`.

## Main Declarations
- `Kuca2603AlgComplexity.hermite_hasse_vanishing_bound`: if the top `L` coefficients
  `[T^{q - t}] S(T)` vanish (`0 ≤ t < L ≤ q + 1`), then `L + 1 ≤ ∑_{u ∈ U} (q - p_u + 1)`.
- `Kuca2603AlgComplexity.hermite_hasse_shifted_sum_bound`: Lemma 3 in both `S = 0` and `S ≠ 0`
  forms.
-/

namespace Kuca2603AlgComplexity

open Polynomial

private lemma trinomial_choose {q k t s : ℕ} (ht : t ≤ q) (hs : s ≤ t) (hks : k + s = q) :
    q.choose k * k.choose (q - t) = q.choose (q - t) * t.choose s := by
  have hqt : q - t ≤ k := by omega
  have h1 := Nat.choose_mul (n := q) (k := k) (s := q - t) hqt
  have h2 : q - (q - t) = t := by omega
  have h3 : k - (q - t) = t - s := by omega
  rw [h2, h3, Nat.choose_symm hs] at h1
  exact h1

private lemma coeff_taylor_eq_sum {K : Type*} [CommRing K] (α : K) (P : Polynomial K)
    (q m : ℕ) (hdeg : P.natDegree ≤ q) :
    (Polynomial.taylor α P).coeff m =
      ∑ k ∈ Finset.range (q + 1), ((k.choose m : ℕ) : K) * P.coeff k * α ^ (k - m) := by
  rw [Polynomial.taylor_coeff]
  conv_lhs => rw [Polynomial.as_sum_range' P (q + 1) (Nat.lt_succ_of_le hdeg)]
  rw [map_sum, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.hasseDeriv_monomial, Polynomial.eval_monomial]

private lemma coeff_taylor_X_pow {K : Type*} [CommRing K] (α : K) (t s : ℕ) :
    (Polynomial.taylor α (X ^ t : Polynomial K)).coeff s =
      ((t.choose s : ℕ) : K) * α ^ (t - s) := by
  rw [Polynomial.taylor_coeff, ← Polynomial.monomial_one_right_eq_X_pow,
    Polynomial.hasseDeriv_monomial, Polynomial.eval_monomial]
  ring

private lemma taylor_pow {K : Type*} [CommRing K] (α : K) (p : Polynomial K) (n : ℕ) :
    Polynomial.taylor α (p ^ n) = (Polynomial.taylor α p) ^ n := by
  induction n with
  | zero => simp [Polynomial.taylor_one]
  | succ n ih => rw [pow_succ, pow_succ, Polynomial.taylor_mul, ih]

private lemma taylor_prod {K : Type*} [CommRing K] {ι : Type*} (α : K) (s : Finset ι)
    (f : ι → Polynomial K) :
    Polynomial.taylor α (∏ i ∈ s, f i) = ∏ i ∈ s, Polynomial.taylor α (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.taylor_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.taylor_mul, ih]

private lemma monic_prod_X_sub_C_pow {K : Type*} [CommRing K] {ι : Type*} (s : Finset ι)
    (α : ι → K) (e : ι → ℕ) :
    (∏ v ∈ s, (X - C (α v)) ^ (e v)).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun v _ => (Polynomial.monic_X_sub_C (α v)).pow (e v)

private lemma natDegree_prod_X_sub_C_pow {K : Type*} [Field K] {ι : Type*} (s : Finset ι)
    (α : ι → K) (e : ι → ℕ) :
    (∏ v ∈ s, (X - C (α v)) ^ (e v)).natDegree = ∑ v ∈ s, e v := by
  rw [Polynomial.natDegree_prod_of_monic _ _ fun v _ =>
    (Polynomial.monic_X_sub_C (α v)).pow (e v)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]

/-- Core vanishing form of Lemma 3 (Section 2): if the top `L` coefficients `[T^{q - t}] S(T)`
(`0 ≤ t < L ≤ q + 1`) of `S(T) = ∑_{u ∈ U} P_u(T + α_u)` vanish, then
`L + 1 ≤ ∑_{u ∈ U} (q - p_u + 1)`. -/
theorem hermite_hasse_vanishing_bound
    {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
    (U : Finset ι) (hU : U.Nonempty)
    (q : ℕ) (hchar : ∀ k ≤ q, ((q.choose k : ℕ) : K) ≠ 0)
    (α : ι → K) (hα : Set.InjOn α U)
    (P : ι → Polynomial K) (hP_deg : ∀ u ∈ U, (P u).natDegree ≤ q)
    (p : ι → ℕ) (hp_le : ∀ u ∈ U, p u ≤ q)
    (hp_nz : ∀ u ∈ U, (P u).coeff (p u) ≠ 0)
    (hp_min : ∀ u ∈ U, ∀ k < p u, (P u).coeff k = 0)
    (L : ℕ) (hL : L ≤ q + 1)
    (hvanish : ∀ t < L, (∑ u ∈ U, Polynomial.taylor (α u) (P u)).coeff (q - t) = 0) :
    L + 1 ≤ ∑ u ∈ U, (q - p u + 1) := by
  by_cases hL0 : L = 0
  · subst hL0
    obtain ⟨u₀, hu₀⟩ := hU
    have h1 : 1 ≤ q - p u₀ + 1 := Nat.succ_le_succ (Nat.zero_le _)
    exact h1.trans (Finset.single_le_sum (f := fun u => q - p u + 1) (fun u _ => Nat.zero_le _) hu₀)
  let d : ι → ℕ := fun u => q - p u
  let γ : ι → ℕ → K := fun u s => ((q.choose (q - s) : ℕ) : K)⁻¹ * (P u).coeff (q - s)
  let Λ : Polynomial K → K := fun f =>
    ∑ u ∈ U, ∑ s ∈ Finset.range (d u + 1), γ u s * (Polynomial.taylor (α u) f).coeff s
  have hΛ_expand : ∀ f : Polynomial K,
      Λ f = ∑ t ∈ Finset.range (f.natDegree + 1), f.coeff t * Λ (X ^ t) := by
    intro f
    have hstep : ∀ u s, (Polynomial.taylor (α u) f).coeff s =
        ∑ t ∈ Finset.range (f.natDegree + 1), f.coeff t * (Polynomial.taylor (α u) (X ^ t)).coeff s := by
      intro u s
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow f]
      rw [map_sum, ← Polynomial.lcoeff_apply, map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Polynomial.lcoeff_apply, Polynomial.taylor_mul, Polynomial.taylor_C, Polynomial.coeff_C_mul]
    simp only [Λ, hstep]
    trans ∑ u ∈ U, ∑ s ∈ Finset.range (d u + 1),
        ∑ t ∈ Finset.range (f.natDegree + 1),
          f.coeff t * (γ u s * (Polynomial.taylor (α u) (X ^ t)).coeff s)
    · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    · trans ∑ u ∈ U, ∑ t ∈ Finset.range (f.natDegree + 1),
          ∑ s ∈ Finset.range (d u + 1),
            f.coeff t * (γ u s * (Polynomial.taylor (α u) (X ^ t)).coeff s)
      · refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
  -- Step 1: Λ vanishes on X^t for all t < L.
  have hΛ_X_pow : ∀ t < L, Λ (X ^ t) = 0 := by
    intro t ht
    have htq : t ≤ q := by omega
    have hcoeff0 : (∑ u ∈ U, Polynomial.taylor (α u) (P u)).coeff (q - t) = 0 := hvanish t ht
    rw [← Polynomial.lcoeff_apply, map_sum] at hcoeff0
    simp only [Polynomial.lcoeff_apply] at hcoeff0
    have hsum_eq : ∑ u ∈ U, (Polynomial.taylor (α u) (P u)).coeff (q - t) =
        ((q.choose (q - t) : ℕ) : K) * Λ (X ^ t) := by
      simp only [Λ]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [coeff_taylor_eq_sum (α u) (P u) q (q - t) (hP_deg u hu)]
      rw [← Finset.sum_range_reflect
        (fun k => ((k.choose (q - t) : ℕ) : K) * (P u).coeff k * (α u) ^ (k - (q - t))) (q + 1)]
      have hsub : Finset.range (d u + 1) ⊆ Finset.range (q + 1) := by
        apply Finset.range_mono
        have := hp_le u hu
        dsimp [d]; omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs_le : s ≤ d u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        have hsq : s ≤ q := by have := hp_le u hu; dsimp [d] at hs_le; omega
        have hq_succ : q + 1 - 1 - s = q - s := by omega
        rw [hq_succ, coeff_taylor_X_pow]
        dsimp [γ]
        by_cases hst : s ≤ t
        · have htri : ((q.choose (q - s) : ℕ) : K) * (((q - s).choose (q - t) : ℕ) : K) =
              ((q.choose (q - t) : ℕ) : K) * ((t.choose s : ℕ) : K) := by
            have hnat := trinomial_choose (q := q) (k := q - s) (t := t) (s := s)
              htq hst (by omega)
            simpa only [Nat.cast_mul] using congrArg (Nat.cast (R := K)) hnat
          have hch : ((q.choose (q - s) : ℕ) : K) ≠ 0 := hchar (q - s) (Nat.sub_le q s)
          have hexp : q - s - (q - t) = t - s := by omega
          rw [hexp]
          have hdiv : (((q - s).choose (q - t) : ℕ) : K) =
              ((q.choose (q - t) : ℕ) : K) * ((q.choose (q - s) : ℕ) : K)⁻¹ *
                ((t.choose s : ℕ) : K) := by
            apply mul_left_cancel₀ hch
            calc ((q.choose (q - s) : ℕ) : K) * (((q - s).choose (q - t) : ℕ) : K)
                = ((q.choose (q - t) : ℕ) : K) * ((t.choose s : ℕ) : K) := htri
              _ = ((q.choose (q - s) : ℕ) : K) * (((q.choose (q - t) : ℕ) : K) *
                    ((q.choose (q - s) : ℕ) : K)⁻¹ * ((t.choose s : ℕ) : K)) := by
                  field_simp [hch]
          rw [hdiv]; ring
        · have hts : t < s := Nat.lt_of_not_ge hst
          have hc1 : (q - s).choose (q - t) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have hc2 : t.choose s = 0 := Nat.choose_eq_zero_of_lt hts
          simp [hc1, hc2]
      · intro s hs hns
        have hsq : s ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        have hsd : d u < s := by
          have := Finset.mem_range.not.mp hns
          omega
        have hlt : q + 1 - 1 - s < p u := by
          have := hp_le u hu
          dsimp [d] at hsd; omega
        rw [hp_min u hu _ hlt, mul_zero, zero_mul]
    rw [hsum_eq] at hcoeff0
    have hch_t : ((q.choose (q - t) : ℕ) : K) ≠ 0 := hchar (q - t) (Nat.sub_le q t)
    exact (mul_eq_zero.mp hcoeff0).resolve_left hch_t
  -- Step 2: Construct the Hermite test polynomial f of degree m - 1 with Λ(f) ≠ 0.
  obtain ⟨u₀, hu₀⟩ := hU
  let U' : Finset ι := U.erase u₀
  let g : Polynomial K := ∏ v ∈ U', (X - C (α v)) ^ (d v + 1)
  let f : Polynomial K := (X - C (α u₀)) ^ (d u₀) * g
  have hf_deg : f.natDegree + 1 = ∑ u ∈ U, (d u + 1) := by
    have hg_monic : g.Monic := monic_prod_X_sub_C_pow U' α (fun v => d v + 1)
    have hp_monic : ((X - C (α u₀)) ^ (d u₀)).Monic :=
      (Polynomial.monic_X_sub_C (α u₀)).pow (d u₀)
    have hdeg_f : f.natDegree = d u₀ + ∑ v ∈ U', (d v + 1) := by
      dsimp only [f]
      rw [Polynomial.natDegree_mul hp_monic.ne_zero hg_monic.ne_zero,
        Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one,
        natDegree_prod_X_sub_C_pow]
    have hsum_split : ∑ u ∈ U, (d u + 1) = (d u₀ + 1) + ∑ v ∈ U', (d v + 1) :=
      (Finset.add_sum_erase U (fun u => d u + 1) hu₀).symm
    omega
  have hΛ_f_ne : Λ f ≠ 0 := by
    have hother : ∀ u ∈ U', ∑ s ∈ Finset.range (d u + 1),
        γ u s * (Polynomial.taylor (α u) f).coeff s = 0 := by
      intro u hu
      refine Finset.sum_eq_zero fun s hs => ?_
      have hs_lt : s < d u + 1 := Finset.mem_range.mp hs
      have hg_fac : g = (X - C (α u)) ^ (d u + 1) * ∏ v ∈ U'.erase u, (X - C (α v)) ^ (d v + 1) :=
        (Finset.mul_prod_erase U' (fun v => (X - C (α v)) ^ (d v + 1)) hu).symm
      have hf_fac : f = (X - C (α u)) ^ (d u + 1) *
          ((X - C (α u₀)) ^ (d u₀) * ∏ v ∈ U'.erase u, (X - C (α v)) ^ (d v + 1)) := by
        dsimp only [f]; rw [hg_fac]; ring
      rw [hf_fac, Polynomial.taylor_mul, taylor_pow, Polynomial.taylor_X_sub_C,
        Polynomial.coeff_X_pow_mul']
      simp [Nat.not_le.mpr hs_lt]
    have hmain : ∑ s ∈ Finset.range (d u₀ + 1),
        γ u₀ s * (Polynomial.taylor (α u₀) f).coeff s =
        γ u₀ (d u₀) * g.eval (α u₀) := by
      rw [Finset.sum_range_succ]
      have hlow : ∑ s ∈ Finset.range (d u₀),
          γ u₀ s * (Polynomial.taylor (α u₀) f).coeff s = 0 := by
        refine Finset.sum_eq_zero fun s hs => ?_
        have hs_lt : s < d u₀ := Finset.mem_range.mp hs
        dsimp only [f]
        rw [Polynomial.taylor_mul, taylor_pow, Polynomial.taylor_X_sub_C,
          Polynomial.coeff_X_pow_mul']
        simp [Nat.not_le.mpr hs_lt]
      rw [hlow, zero_add]
      dsimp only [f]
      rw [Polynomial.taylor_mul, taylor_pow, Polynomial.taylor_X_sub_C,
        Polynomial.coeff_X_pow_mul']
      simp [Polynomial.taylor_coeff_zero]
    have hΛ_val : Λ f = γ u₀ (d u₀) * g.eval (α u₀) := by
      dsimp only [Λ]
      rw [← Finset.add_sum_erase _ _ hu₀]
      have hz : ∑ u ∈ U', ∑ s ∈ Finset.range (d u + 1),
          γ u s * (Polynomial.taylor (α u) f).coeff s = 0 := Finset.sum_eq_zero hother
      rw [hz, add_zero, hmain]
    rw [hΛ_val]
    have hγ_ne : γ u₀ (d u₀) ≠ 0 := by
      dsimp only [γ, d]
      have hqp : q - (q - p u₀) = p u₀ := Nat.sub_sub_self (hp_le u₀ hu₀)
      rw [hqp]
      exact mul_ne_zero (inv_ne_zero (hchar (p u₀) (hp_le u₀ hu₀))) (hp_nz u₀ hu₀)
    have hg_ne : g.eval (α u₀) ≠ 0 := by
      dsimp only [g]
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun v hv => ?_
      rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      refine pow_ne_zero _ (sub_ne_zero.mpr ?_)
      have hv_ne : v ≠ u₀ := Finset.ne_of_mem_erase hv
      have hv_U : v ∈ U := Finset.mem_of_mem_erase hv
      exact fun heq => hv_ne (hα hv_U hu₀ heq.symm)
    exact mul_ne_zero hγ_ne hg_ne
  -- Step 3: Compare degree of f against L.
  by_contra hlt
  push Not at hlt
  have hΛ_f_zero : Λ f = 0 := by
    rw [hΛ_expand f]
    refine Finset.sum_eq_zero fun t ht => ?_
    have ht_lt : t < L := by
      have ht_le : t ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      dsimp only [d] at hf_deg
      omega
    rw [hΛ_X_pow t ht_lt, mul_zero]
  exact hΛ_f_ne hΛ_f_zero

/-- **Lemma 3 (Unconditional Hermite–Hasse Shifted-Sum Degree Bound, Section 2).**
For pairwise distinct `α_u ∈ K` (`u ∈ U`) and nonzero polynomials `P_u ∈ K[T]` of degree at most `q`
with minimum nonzero exponent `p_u`, letting `S(T) = ∑_{u ∈ U} P_u(T + α_u)`:
1. If `S = 0`, then `q + 2 ≤ ∑_{u ∈ U} (q - p_u + 1)`.
2. If `S ≠ 0`, then `q + 1 ≤ S.natDegree + ∑_{u ∈ U} (q - p_u + 1)`. -/
theorem hermite_hasse_shifted_sum_bound
    {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
    (U : Finset ι) (hU : U.Nonempty)
    (q : ℕ) (hchar : ∀ k ≤ q, ((q.choose k : ℕ) : K) ≠ 0)
    (α : ι → K) (hα : Set.InjOn α U)
    (P : ι → Polynomial K) (hP_deg : ∀ u ∈ U, (P u).natDegree ≤ q)
    (p : ι → ℕ) (hp_le : ∀ u ∈ U, p u ≤ q)
    (hp_nz : ∀ u ∈ U, (P u).coeff (p u) ≠ 0)
    (hp_min : ∀ u ∈ U, ∀ k < p u, (P u).coeff k = 0) :
    let S := ∑ u ∈ U, Polynomial.taylor (α u) (P u)
    (S = 0 → q + 2 ≤ ∑ u ∈ U, (q - p u + 1)) ∧
    (S ≠ 0 → q + 1 ≤ S.natDegree + ∑ u ∈ U, (q - p u + 1)) := by
  intro S
  refine ⟨fun hS0 => ?_, fun hSne => ?_⟩
  · have h := hermite_hasse_vanishing_bound U hU q hchar α hα P hP_deg p hp_le hp_nz hp_min
      (q + 1) le_rfl (fun t _ => by simp [S, hS0])
    omega
  · have hSdeg : S.natDegree ≤ q := by
      refine (Polynomial.natDegree_sum_le U _).trans ?_
      rw [Finset.fold_max_le]
      exact ⟨Nat.zero_le q, fun u hu => by
        simp only [Function.comp_apply, Polynomial.natDegree_taylor]
        exact hP_deg u hu⟩
    have h := hermite_hasse_vanishing_bound U hU q hchar α hα P hP_deg p hp_le hp_nz hp_min
      (q - S.natDegree) (by omega) fun t ht => by
        change S.coeff (q - t) = 0
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    omega

end Kuca2603AlgComplexity

end
