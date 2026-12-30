import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcCoefficient

/-! # A common test on all physical directions of perturbation

At a balanced arc with invertible transverse derivative, failure of
the conical count forces three joint cancellations on the array.
The exceptional second-order directions are retained through order
three. There is no restriction on the number or signs of the labels.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcRate

open Electrostatics BranchArcFrame BranchArcTerms BranchArcPolynomial BranchCircleInverse
open BranchCircleVariation BranchCircleCone BranchArcCoefficient Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x e v : Space} {a b : ℝ} {d : Data n}

def Silent (p : Fin n → Space) (q : Fin n → ℝ) (x e v : Space) (a b : ℝ) (d : Data n) :=
  charge p x d + offset p q x d = 0 ∧
  shift p q x e d = a * offset p q x d ∧ shift p q x v d = b * offset p q x d

variable [NeZero n] {L M : ℕ} {C : BranchChartLine.Param p q x e L M}

theorem hit (D : Chart C) (h : Frame p x e v a b) (live : a ≠ 0 ∨ b ≠ 0)
    (zero : ∑ i, weight p q x i = 0) (det : ¬ Silent p q x e v a b d) :
    ∃ k ≤ budget a b, iteratedDeriv k (variation D d) 0 ≠ 0 := by
  have ne : ¬ (charge p x d+offset p q x d = 0 ∧ a*charge p x d+shift p q x e d = 0 ∧
      (b+‖v‖^2)*charge p x d+‖v‖^2*offset p q x d+shift p q x v d = 0) := by
    rintro ⟨h0,h1,h2⟩
    apply det
    refine ⟨h0,?_,?_⟩
    · linear_combination h1 - a * h0
    linear_combination h2 - (b+‖v‖^2) * h0
  obtain ⟨k,hk,g,cg,active,eq⟩ := visible h live ne
  have co := coefficient (f := variation D d) (k := k) (v := v) (a := a) (b := b)
    (by
      filter_upwards [BranchArcTerms.identity D h zero] with t ht
      rw [ht,eq]) cg
  refine ⟨k,hk,?_⟩
  rw [co.2]
  exact mul_ne_zero (by positivity) (div_ne_zero active (by norm_num))

theorem price (C : BranchChartLine.Param p q x e L M) (h : Frame p x e v a b)
    (live : a ≠ 0 ∨ b ≠ 0) (zero : ∑ i, weight p q x i = 0)
    (det : ¬ Silent p q x e v a b d) :
    ∃ ρ > 0, Cap (p,q) x d ρ (budget a b) := by
  obtain ⟨D⟩ := exists_chart C
  obtain ⟨k,hk,ne⟩ := hit D h live zero det
  obtain ⟨r,rp,cap,_⟩ := uniform D (half_pos (abs_pos.mpr ne)) (half_lt_self (abs_pos.mpr ne))
  refine ⟨r,rp,?_⟩
  intro c hc many w hw s nz hs
  exact (cap c hc many w hw s nz hs).trans (by exact_mod_cast hk)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcRate
