import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcDichotomy

/-! # The local count near any balanced four-site circle

At a noncollinear live array, let x be an equilibrium at which
the signed inverse-cube sum vanishes. Assume x is off the circle
through the four sources. Every sufficiently small perturbation,
including arbitrary motion out of the plane, has at most three
isolated equilibria in one fixed closed ball about x. The cap is
two off the plane and the quadric below. The stronger dichotomy
also bounds nonisolated equilibria unless the ball contains an
infinite family and no isolated point.

At a node on the original source circle the entire derivative
vanishes by BranchArcChart.singular. The bound leaves that case open.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcCount

open Electrostatics BranchArcGeometry BranchArcPolynomial BranchArcDichotomy
open BranchCircleInverse BranchCircleCone Filter Metric Set Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {p : Fin 4 → Space} {q : Fin 4 → ℝ} {x c w : Space} {R : ℝ}

def ceiling (c w x : Space) (R : ℝ) : ℕ :=
  if ⟪w,x-c⟫ = 0 ∨ 5*⟪w,x-c⟫^2 = 3*(‖x-c‖^2-R^2) then 3 else 2

theorem limit (c w x : Space) (R : ℝ) : ceiling c w x R ≤ 3 := by
  unfold ceiling
  split <;> decide

private theorem price {z d g a b : ℝ} (gp : 0 < g) (eq : g = d^2+4*R^2*z^2)
    (ha : a = 2*z / Real.sqrt g) (hb : b = (2*z^2-d)/g) :
    (a ≠ 0 ∨ b ≠ 0) ∧ budget a b = if z = 0 ∨ 5*z^2 = 3*d then 3 else 2 := by
  have ap : a = 0 ↔ z = 0 := by
    rw [ha,div_eq_zero_iff]
    simp [(Real.sqrt_pos.mpr gp).ne']
  have bp : 12*b-a^2 = 0 ↔ 5*z^2 = 3*d := by
    rw [ha,hb,div_pow,Real.sq_sqrt gp.le,← mul_div_assoc,← sub_div,div_eq_zero_iff,
      or_iff_left gp.ne']
    constructor <;> intro h <;> linarith only [h]
  have live : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! no
    have zero := ap.mp no.1
    have bad := (div_eq_zero_iff.mp (hb.symm.trans no.2)).resolve_right gp.ne'
    have dz : d = 0 := by rw [zero] at bad; linarith
    rw [zero,dz] at eq
    nlinarith
  refine ⟨live,?_⟩
  simp only [budget,mul_eq_zero,ap,bp]

theorem dichotomy (ring : BranchCircleSites.Ring p c w R) (rp : 0 < R)
    (root : Equilibrium p q x) (zero : ∑ i, weight p q x i = 0)
    (line : ¬Collinear ℝ (Set.range p)) (live : ∀ i, q i ≠ 0) (clean : ¬Node c w x R) :
    ∃ ρ > 0, ∃ δ > 0, ∀ f ∈ ball (p,q) δ, Split f x ρ (ceiling c w x R) := by
  obtain ⟨e,v,a,b,L,h,ha,hb,⟨C⟩⟩ := BranchArcChart.available ring rp root zero line live clean
  obtain ⟨active,eq⟩ := price (R := R) (positive rp clean) rfl ha hb
  have ok := BranchArcScalar.balance h root zero active (live 0)
  obtain ⟨ρ,pos,d⟩ := BranchArcDichotomy.dichotomy C h ok active
  obtain ⟨δ,dp,sub⟩ := Metric.eventually_nhds_iff.mp d
  refine ⟨ρ,pos,δ,dp,fun f hf => ?_⟩
  simpa only [eq,ceiling] using sub (mem_ball.mp hf)

theorem bound (ring : BranchCircleSites.Ring p c w R) (rp : 0 < R)
    (root : Equilibrium p q x) (zero : ∑ i, weight p q x i = 0)
    (line : ¬Collinear ℝ (Set.range p)) (live : ∀ i, q i ≠ 0) (clean : ¬Node c w x R) :
    ∃ ρ > 0, ∃ δ > 0, ∀ f ∈ ball (p,q) δ,
      {z | dist x z ≤ ρ ∧ z ∈ isolatedLocus f.1 f.2}.encard ≤ ceiling c w x R := by
  obtain ⟨ρ,pos,δ,dp,sub⟩ := dichotomy ring rp root zero line live clean
  refine ⟨ρ,pos,δ,dp,?_⟩
  intro f hf
  change (isolated f x ρ).encard ≤ _
  rcases sub f hf with few | ⟨_,empty⟩
  · exact (encard_mono (show isolated f x ρ ⊆ roots f x ρ from
      fun _ h => ⟨h.1,h.2.1⟩)).trans few
  rw [empty,encard_empty]
  exact zero_le

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcCount
