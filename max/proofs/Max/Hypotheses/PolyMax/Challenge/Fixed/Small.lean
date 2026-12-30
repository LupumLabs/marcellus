import Max.Hypotheses.PolyMax.Challenge.Fixed.Generic
import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four

/-! # Small fixed-strength supports

On a line through at most two distinct sites every equilibrium is
regular. For three independent sites, use planar dipole separation.
For a tetrahedron the full-rank and coplanar dipole tests apply.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Fixed

open Electrostatics Filter Topology Set Path MeasureTheory Folds FixedFolds
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

private theorem independent (small : n < 4) (h : Frame p) : AffineIndependent ℝ p := by
  refine h.resolve_left ?_
  rintro ⟨e,_⟩
  have := Fintype.card_le_of_embedding e
  simp only [Fintype.card_fin] at this
  omega

private theorem regular [NeZero n] (small : n ≤ 2) (hq : ∀ i, q i ≠ 0)
    (aff : AffineIndependent ℝ p) {x v : Space} (h : Critical (p,q) x v) : False := by
  have nz := Planar.imbalance aff hq h.root
  obtain ⟨diff,kernel⟩ := Planar.supported h nz
  have dim : Module.finrank ℝ (vectorSpan ℝ (range p)) ≤ 1 := by
    have pos := NeZero.pos n
    rw [aff.finrank_vectorSpan (n := n-1) (by simp; omega)]
    omega
  have col (i) : v ∈ ℝ ∙ (x-p i) := by
    have eq : ℝ ∙ (x-p i) = vectorSpan ℝ (range p) :=
      Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (diff i)))
        (by rw [finrank_span_singleton (sub_ne_zero.mpr (h.root.1 i))]; exact dim)
    rwa [eq]
  have eq : jacobian p q x v = (-2 * ∑ i, weight p q x i) • v := by
    rw [jacobian_apply,Finset.mul_sum,Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp (col i)
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,← dist_eq_norm,smul_smul,
      smul_smul,← sub_smul,weight]
    congr 1
    have ne := dist_ne_zero.mpr (h.root.1 i)
    field_simp
    ring
  exact smul_ne_zero (mul_ne_zero (by norm_num) nz) h.ne (eq.symm.trans h.ker)

theorem separated_of_three (q : Fin 3 → ℝ) (hq : ∀ i, q i ≠ 0) : Separated q := by
  intro f sm
  filter_upwards [ae_simple_three q hq f sm] with a good
  exact fun t _ h => good t (independent (by decide) h)

theorem separated_of_two (hn : 0 < n) (small : n ≤ 2) (hq : ∀ i, q i ≠ 0) :
    Separated q := by
  letI : NeZero n := ⟨hn.ne'⟩
  intro f _
  refine Eventually.of_forall fun a t _ h => ?_
  have no {x v} (c : Critical (a+f t,q) x v) : False :=
    regular small hq (independent (by omega) h) c
  exact ⟨fun _ _ c => (no c).elim,fun _ _ _ _ c _ => (no c).elim⟩

theorem separated_of_four (q : Fin 4 → ℝ) (hq : ∀ i, q i ≠ 0) : Separated q := by
  intro f sm
  filter_upwards [ae_simple_four q hq f sm] with a good
  intro t _ h
  apply good t
  rcases h.span with full|aff
  · rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ _ (Fintype.card_fin 4),
      AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ Space Space full,finrank_top]
    simp [Space]
  exact aff

theorem separated (hn : 0 < n) (hq : ∀ i, q i ≠ 0) :
    Separated q := by
  by_cases large : 5 ≤ n
  · exact separated_of_five large hq
  by_cases small : n ≤ 2
  · exact separated_of_two hn small hq
  by_cases three : n = 3
  · subst n; exact separated_of_three q hq
  obtain rfl : n = 4 := by omega
  exact separated_of_four q hq

end
end Max.Hypotheses.PolyMax.Challenge.Fixed
