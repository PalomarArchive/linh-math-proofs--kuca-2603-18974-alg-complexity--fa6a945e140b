module

public import Defs
public import WeightedBound
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Rat.Cast.CharZero

@[expose] public section

/-!
# Solution: Upper Bound `ℓ - 1` on the Algebraic Complexity of `ℓ` Essentially Distinct Polynomials

Assembles the resolution of Problem (`\label{Pr: upper bound on complexity}`) from Section 6.1 of
Borys Kuca, *Joint ergodicity — 40 years on* (`arXiv:2603.18974`), following Section 2
(Lemma 3 in `HermiteHasse`, Lemma 4 in `WeightedBound`, and Corollary 2(1) here):

1. Any pointwise vanishing relation `Q_0(m) + ∑_{j=1}^ℓ Q_j(m + a_j(n)) = 0` over `ℤ` lifts to a
   polynomial identity in `ℚ[n][y]`.
2. Dropping zero `Q_j`s, absorbing constant terms `γ_j = a_j(0)` into `Q̂_j(t) = Q_j(t + γ_j)`,
   and applying Lemma 4 (`weighted_top_monomial_bound`) over `ℚ` yields `d + 2 ≤ |I⁺| ≤ ℓ + 1`,
   i.e., `d ≤ ℓ - 1`.
3. Thus `m, m + a_1(n), …, m + a_ℓ(n)` is algebraically independent of degree `ℓ = (ℓ - 1) + 1`,
   so its algebraic complexity exists and is at most `ℓ - 1`.

## Main Declarations
- `Kuca2603AlgComplexity.algebraic_relation_degree_bound`: Corollary 2(1) degree bound `d + 1 ≤ ℓ`.
- `Kuca2603AlgComplexity.upperBoundOnComplexity`: proof of `UpperBoundOnComplexity`.
- `Kuca2603AlgComplexity.answer`: `true`.
- `Kuca2603AlgComplexity.main_target`: target theorem matching `Challenge.lean`.
-/

namespace Kuca2603AlgComplexity

open Polynomial

private lemma map_evalRingHom_shiftPoly (q p : Polynomial ℤ) (n : ℤ) :
    (shiftPoly q p).map (Polynomial.evalRingHom n) = Polynomial.taylor (p.eval n) q := by
  unfold shiftPoly
  rw [Polynomial.map_taylor, Polynomial.map_map]
  have hcomp : (Polynomial.evalRingHom n).comp Polynomial.C = RingHom.id ℤ := by
    ext c
    simp
  rw [hcomp, Polynomial.map_id]
  rfl

private lemma map_intCast_shiftPoly (q p : Polynomial ℤ) :
    (shiftPoly q p).map (Polynomial.mapRingHom (Int.castRingHom ℚ)) =
      shiftPoly (q.map (Int.castRingHom ℚ)) (p.map (Int.castRingHom ℚ)) := by
  unfold shiftPoly
  rw [Polynomial.map_taylor, Polynomial.map_map, Polynomial.map_map]
  have hcomp : (Polynomial.mapRingHom (Int.castRingHom ℚ)).comp Polynomial.C =
      Polynomial.C.comp (Int.castRingHom ℚ) := by
    ext c
    simp
  rw [hcomp]
  rfl

/-- Pointwise vanishing on `ℤ × ℤ` implies vanishing of the bivariate polynomial in `ℚ[n][y]`. -/
private lemma biv_eq_zero_of_eval_zero {ℓ : ℕ}
    (aExt Q : Fin (ℓ + 1) → Polynomial ℤ)
    (hrel : ∀ m n : ℤ, ∑ j : Fin (ℓ + 1), (Q j).eval (m + (aExt j).eval n) = 0) :
    ∑ j : Fin (ℓ + 1),
      shiftPoly ((Q j).map (Int.castRingHom ℚ)) ((aExt j).map (Int.castRingHom ℚ)) = 0 := by
  let S_Z : Polynomial (Polynomial ℤ) := ∑ j : Fin (ℓ + 1), shiftPoly (Q j) (aExt j)
  have hSZ_zero : S_Z = 0 := by
    rw [Polynomial.ext_iff]
    intro k
    rw [Polynomial.coeff_zero]
    refine Polynomial.zero_of_eval_zero (S_Z.coeff k) fun n => ?_
    have hmap0 : S_Z.map (Polynomial.evalRingHom n) = 0 := by
      refine Polynomial.zero_of_eval_zero _ fun m => ?_
      dsimp only [S_Z]
      rw [Polynomial.map_sum, ← Polynomial.coe_evalRingHom, map_sum]
      have hterm : ∀ j : Fin (ℓ + 1),
          (Polynomial.evalRingHom m) ((shiftPoly (Q j) (aExt j)).map (Polynomial.evalRingHom n)) =
            (Q j).eval (m + (aExt j).eval n) := by
        intro j
        rw [map_evalRingHom_shiftPoly, Polynomial.coe_evalRingHom, Polynomial.taylor_apply,
          Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      simp_rw [hterm]
      exact hrel m n
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff k) hmap0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
    exact hc
  have hmapQ := congrArg (Polynomial.map (Polynomial.mapRingHom (Int.castRingHom ℚ))) hSZ_zero
  dsimp only [S_Z] at hmapQ
  rw [Polynomial.map_sum, Polynomial.map_zero] at hmapQ
  simpa only [map_intCast_shiftPoly] using hmapQ

/-- **Corollary 2(1) (Section 1 & Section 2):** Every nontrivial polynomial relation
`Q_0(m) + ∑_{j=1}^ℓ Q_j(m + a_j(n)) = 0` for `ℓ` essentially distinct polynomials `a_1, …, a_ℓ`
has maximum degree `d` satisfying `d + 1 ≤ ℓ`. -/
theorem algebraic_relation_degree_bound {ℓ d : ℕ}
    (a : Fin ℓ → Polynomial ℤ) (ha : EssentiallyDistinct a)
    (Q : Fin (ℓ + 1) → Polynomial ℤ)
    (hdeg : Finset.univ.sup (fun j : Fin (ℓ + 1) => (Q j).degree) = (d : WithBot ℕ))
    (hrel : ∀ m n : ℤ, (Q 0).eval m + ∑ j : Fin ℓ, (Q j.succ).eval (m + (a j).eval n) = 0) :
    d + 1 ≤ ℓ := by
  classical
  let aExt : Fin (ℓ + 1) → Polynomial ℤ := Fin.cons 0 a
  have hrel_sum : ∀ m n : ℤ, ∑ j : Fin (ℓ + 1), (Q j).eval (m + (aExt j).eval n) = 0 := by
    intro m n
    rw [Fin.sum_univ_succ]
    simpa [aExt] using hrel m n
  have hS_Q0 : ∑ j : Fin (ℓ + 1),
      shiftPoly ((Q j).map (Int.castRingHom ℚ)) ((aExt j).map (Int.castRingHom ℚ)) = 0 :=
    biv_eq_zero_of_eval_zero aExt Q hrel_sum
  -- Pairwise nonconstant differences of aExt over ℤ.
  have haExt_diff : ∀ i j : Fin (ℓ + 1), i ≠ j → 0 < (aExt i - aExt j).natDegree := by
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · intro hij; exact absurd rfl hij
    · intro _; simp only [aExt, Fin.cons_zero, Fin.cons_succ, zero_sub, Polynomial.natDegree_neg]
      exact ha.1 j'
    · intro _; simp only [aExt, Fin.cons_zero, Fin.cons_succ, sub_zero]
      exact ha.1 i'
    · intro hij; simp only [aExt, Fin.cons_succ]
      exact ha.2 i' j' (fun h => hij (congrArg Fin.succ h))
  -- Map to ℚ and absorb constant terms γ_j = a_j(0) into QHat_j(t) = Q_j(t + γ_j).
  let aQ : Fin (ℓ + 1) → Polynomial ℚ := fun j => (aExt j).map (Int.castRingHom ℚ)
  let QQ : Fin (ℓ + 1) → Polynomial ℚ := fun j => (Q j).map (Int.castRingHom ℚ)
  let γ : Fin (ℓ + 1) → ℚ := fun j => (aQ j).eval 0
  let aHat : Fin (ℓ + 1) → Polynomial ℚ := fun j => aQ j - Polynomial.C (γ j)
  let QHat : Fin (ℓ + 1) → Polynomial ℚ := fun j => Polynomial.taylor (γ j) (QQ j)
  have hshift_eq : ∀ j, shiftPoly (QHat j) (aHat j) = shiftPoly (QQ j) (aQ j) := by
    intro j
    dsimp only [shiftPoly, QHat, aHat]
    rw [Polynomial.map_taylor, taylor_taylor, add_sub_cancel]
  -- Support I⁺ of nonzero Q_j.
  let I : Finset (Fin (ℓ + 1)) := Finset.univ.filter (fun j => Q j ≠ 0)
  have hmax_exists : ∃ j₀ : Fin (ℓ + 1), (Q j₀).degree = (d : WithBot ℕ) := by
    obtain ⟨j₀, _, hj₀⟩ :=
      Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin (ℓ + 1))) Finset.univ_nonempty
        (fun j : Fin (ℓ + 1) => (Q j).degree)
    exact ⟨j₀, hj₀.symm.trans hdeg⟩
  obtain ⟨j₀, hj₀_deg⟩ := hmax_exists
  have hj₀_ne : Q j₀ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.degree_zero] at hj₀_deg
    exact WithBot.bot_ne_coe hj₀_deg
  have hj₀_mem : j₀ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀_ne⟩
  have hI_ne : I.Nonempty := ⟨j₀, hj₀_mem⟩
  have hinj_rat : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hQHat_deg : ∀ j, (QHat j).natDegree = (Q j).natDegree := by
    intro j
    dsimp only [QHat, QQ]
    rw [Polynomial.natDegree_taylor, Polynomial.natDegree_map_eq_of_injective hinj_rat]
  have hQHat_ne : ∀ j ∈ I, QHat j ≠ 0 := by
    intro j hj
    have hQj : Q j ≠ 0 := (Finset.mem_filter.mp hj).2
    dsimp only [QHat, QQ]
    rw [ne_eq, Polynomial.taylor_eq_zero]
    intro h0
    exact hQj (Polynomial.map_injective (Int.castRingHom ℚ) hinj_rat
      (by rw [h0, Polynomial.map_zero]))
  have hQHat_le : ∀ j ∈ I, (QHat j).natDegree ≤ d := by
    intro j _
    rw [hQHat_deg j]
    have hle : (Q j).degree ≤ (d : WithBot ℕ) :=
      hdeg ▸ Finset.le_sup (f := fun j : Fin (ℓ + 1) => (Q j).degree) (Finset.mem_univ j)
    exact Polynomial.natDegree_le_of_degree_le hle
  have hQHat_att : (QHat j₀).natDegree = d := by
    rw [hQHat_deg j₀]
    exact Polynomial.natDegree_eq_of_degree_eq_some hj₀_deg
  have haHat_zero : ∀ j ∈ I, (aHat j).eval 0 = 0 := by
    intro j _
    simp [aHat, γ]
  have haHat_inj : Set.InjOn aHat I := by
    intro i _ j _ heq
    by_contra hij
    have hdiff_pos : 0 < (aQ i - aQ j).natDegree := by
      dsimp only [aQ]
      rw [← Polynomial.map_sub, Polynomial.natDegree_map_eq_of_injective hinj_rat]
      exact haExt_diff i j hij
    have hdiff_const : aQ i - aQ j = Polynomial.C (γ i - γ j) := by
      have : aQ i - Polynomial.C (γ i) = aQ j - Polynomial.C (γ j) := heq
      rw [map_sub]
      calc aQ i - aQ j = (aQ i - Polynomial.C (γ i)) - (aQ j - Polynomial.C (γ j)) +
            (Polynomial.C (γ i) - Polynomial.C (γ j)) := by ring
        _ = Polynomial.C (γ i) - Polynomial.C (γ j) := by rw [this, sub_self, zero_add]
    rw [hdiff_const, Polynomial.natDegree_C] at hdiff_pos
    exact Nat.lt_irrefl 0 hdiff_pos
  have hsum_I : ∑ j ∈ I, shiftPoly (QHat j) (aHat j) = 0 := by
    have hsub : ∑ j ∈ I, shiftPoly (QHat j) (aHat j) =
        ∑ j : Fin (ℓ + 1), shiftPoly (QQ j) (aQ j) := by
      calc ∑ j ∈ I, shiftPoly (QHat j) (aHat j)
          = ∑ j ∈ I, shiftPoly (QQ j) (aQ j) :=
            Finset.sum_congr rfl fun j _ => hshift_eq j
        _ = ∑ j : Fin (ℓ + 1), shiftPoly (QQ j) (aQ j) := by
            refine Finset.sum_subset (Finset.subset_univ I) fun j _ hnj => ?_
            have hQj0 : Q j = 0 := by
              by_contra hne
              exact hnj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
            simp [shiftPoly, QQ, hQj0]
    rw [hsub]
    exact hS_Q0
  let D : ℕ := I.sup (fun j => (aHat j).natDegree)
  have hchar : ∀ q ≤ d, ∀ k ≤ q, ((q.choose k : ℕ) : ℚ) ≠ 0 := by
    intro q _ k hk
    exact Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have hbound := (weighted_top_monomial_bound D I aHat QHat d hI_ne haHat_zero
    (fun j hj => Finset.le_sup (f := fun j => (aHat j).natDegree) hj)
    haHat_inj hQHat_ne hQHat_le ⟨j₀, hj₀_mem, hQHat_att⟩ hchar).1 hsum_I
  have hcard_le : I.card ≤ ℓ + 1 := by
    calc I.card ≤ (Finset.univ : Finset (Fin (ℓ + 1))).card := Finset.card_le_univ I
      _ = ℓ + 1 := Fintype.card_fin (ℓ + 1)
  omega

/-- For any `ℓ` essentially distinct integer polynomials `a_1, …, a_ℓ` and any `d ≥ ℓ`,
the progression `m, m + a_1(n), …, m + a_ℓ(n)` is algebraically independent of degree `d`. -/
theorem isAlgIndepOfDegree_of_ge {ℓ d : ℕ} (a : Fin ℓ → Polynomial ℤ)
    (ha : EssentiallyDistinct a) (hd : ℓ ≤ d) :
    IsAlgIndepOfDegree a d := by
  rintro ⟨Q, hdeg, hrel⟩
  have h := algebraic_relation_degree_bound a ha Q hdeg hrel
  omega

/-- Resolution of Problem (`\label{Pr: upper bound on complexity}`, Section 6.1):
every `ℓ ≥ 1` essentially distinct integer polynomials have algebraic complexity at most `ℓ - 1`. -/
theorem upperBoundOnComplexity : UpperBoundOnComplexity := by
  intro ℓ hℓ a ha
  have hEx : ∃ s : ℕ, IsAlgIndepOfDegree a (s + 1) :=
    ⟨ℓ - 1, isAlgIndepOfDegree_of_ge a ha (by omega)⟩
  let s : ℕ := @Nat.find (fun k => IsAlgIndepOfDegree a (k + 1)) (Classical.decPred _) hEx
  refine ⟨s, ?_, ?_, ?_⟩
  · exact @Nat.find_min' (fun k => IsAlgIndepOfDegree a (k + 1)) (Classical.decPred _) hEx
      (ℓ - 1) (isAlgIndepOfDegree_of_ge a ha (by omega))
  · exact @Nat.find_spec (fun k => IsAlgIndepOfDegree a (k + 1)) (Classical.decPred _) hEx
  · intro s' hs'
    exact @Nat.find_min (fun k => IsAlgIndepOfDegree a (k + 1)) (Classical.decPred _) hEx s' hs'

/-- Open truth value of Problem (Upper bound on complexity) (`\label{Pr: upper bound on complexity}`,
`arXiv:2603.18974`, Section 6.1): `true`. -/
def answer : Bool := true

/-- Main target (`arXiv:2603.18974`, Section 6.1, `\label{Pr: upper bound on complexity}`):
every `ℓ ≥ 1` essentially distinct integer polynomials have algebraic complexity at most `ℓ - 1`. -/
theorem main_target :
    if answer then UpperBoundOnComplexity else ¬ UpperBoundOnComplexity := by
  simpa [answer] using upperBoundOnComplexity

end Kuca2603AlgComplexity

end
