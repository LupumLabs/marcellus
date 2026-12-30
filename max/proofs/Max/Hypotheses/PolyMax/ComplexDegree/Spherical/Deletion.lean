import Max.Hypotheses.PolyMax.ComplexDegree.Spherical.Split

/-! # The exact price of dropping spherical tests -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Spherical

open Filter Topology Finset Annulus ComplexRoots
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open Lift Sheet Electrostatics
open scoped Classical

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {s t : Finset (Fin n)} {y : Space}

theorem likelihood_antitone (sub : s ⊆ t) (v : Fin n → Space) (hv : ∀ i, ‖v i‖ = 1)
    (w : UnitSphere) : likelihood t v w ≤ likelihood s v w := by
  have each (i) : 0 ≤ (1+⟪v i,(w:Space)⟫)/2 ∧ (1+⟪v i,(w:Space)⟫)/2 ≤ 1 := by
    have h := abs_real_inner_le_norm (v i) (w:Space)
    rw [hv,unit,one_mul] at h
    obtain ⟨lo,hi⟩ := abs_le.mp h
    constructor <;> linarith
  rw [likelihood_apply,likelihood_apply]
  exact prod_le_prod_of_subset_of_le_one sub (fun i _ => (each i).1)
    (fun i _ _ => (each i).2)

theorem real_antitone (sub : s ⊆ t) (away : ∀ i, y ≠ p i) :
    realMass p q t y ≤ realMass p q s y := by
  refine sum_le_sum fun z hz => ?_
  obtain ⟨simple,real⟩ := Angular.mem_realLifts.mp hz
  obtain ⟨u,x,rfl⟩ := lift_of_real simple.root real
  have off := (signed_iff.mp simple).1.1
  rw [signed_value off,signed_value off,Complex.ofReal_re,Complex.ofReal_re]
  exact mean_mono (likelihood_antitone sub _ (directions_unit off away u))

/-- Deleting labels can improve the nonreal lower bound by at most the
increase in the total trace. This holds at each fixed center. -/
theorem deletion (gp : General p) (four : 4 ≤ n) (hq : ∀ i, q i ≠ 0)
    (full : Full p (fun i => (q i : ℂ))) (sub : s ⊆ t) (away : ∀ i, y ≠ p i) :
    8 * (nonrealMass p q s y - nonrealMass p q t y) ≤
      (2^(n-s.card) - 2^(n-t.card)) * ((n-1:ℕ) : ℝ) * (9 * (n-1:ℕ) * (n-2:ℕ) + 16) := by
  rw [sub_mul,sub_mul,← split gp four hq full s y,← split gp four hq full t y]
  linarith [real_antitone (q := q) sub away]

/-- A single physical center works against every choice of tested labels,
even when the choice depends on the center. -/
theorem simultaneous (hp : Function.Injective p) (full : Full p (fun i => (q i : ℂ)))
    (o : Fin n) (pos : 0 < (positiveFiber p q).ncard) :
    ∃ y, Equilibrium p q y ∧ ∀ s, ((positiveFiber p q).ncard : ℝ) ≤ cost n * realMass p q s y := by
  obtain ⟨y,eq,le⟩ := witness hp full univ o pos
  rw [card_univ,Fintype.card_fin] at le
  exact ⟨y,eq,fun s => le.trans (mul_le_mul_of_nonneg_left
    (real_antitone (subset_univ s) eq.1) (Nat.cast_nonneg _))⟩

end
end Max.Hypotheses.PolyMax.ComplexDegree.Spherical
