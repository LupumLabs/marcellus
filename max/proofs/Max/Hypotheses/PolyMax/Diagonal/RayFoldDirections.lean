import Max.Hypotheses.PolyMax.Diagonal.JointLimited
import Max.Hypotheses.PolyMax.Diagonal.RayApart

/-! # Multiplicity of physical bearings in the unit square -/

namespace Max.Hypotheses.PolyMax.Diagonal.RayFoldDirections

open Level RaySurface RayAtlas RayPanels RayPartition RayIntegral
open Set MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m b L j : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {C D : ℝ} {z : Fin m → Space} {S : Set Space} {a : Plane}

def multiplicity (p : Fin n → Space) (q : Fin n → ℝ) (S : Set Space) (a : Plane) :=
  number S (bearing p q) a * RayBudget.window a

theorem measurable (A : Atlas S) (sub : S ⊆ Domain p q) :
    AEMeasurable (multiplicity p q S) volume := by
  have h (k) := RayArea.measurable (A.image k) (RayIntegral.smooth A (differentiable sub) k)
    RayBudget.measurable
  unfold multiplicity
  simp_rw [count A,← ENNReal.tsum_mul_right]
  exact AEMeasurable.tsum h

theorem dominates (wa : a ∈ RayBudget.square) (P : Finset Space)
    (hp : ∀ x ∈ P, x ∈ S ∧ bearing p q x = a) :
    P.card ≤ multiplicity p q S a := by
  have h : (P : Set Space) ⊆ S ∩ bearing p q ⁻¹' {a} := fun x hx => hp x hx
  rw [multiplicity,RayBudget.window,indicator_of_mem wa,Pi.one_apply,mul_one]
  simpa [number] using ENat.toENNReal_mono (encard_mono h)

end
end Max.Hypotheses.PolyMax.Diagonal.RayFoldDirections
