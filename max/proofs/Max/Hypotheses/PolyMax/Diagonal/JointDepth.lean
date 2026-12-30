import Max.Hypotheses.PolyMax.Diagonal.RayRows
import Max.Hypotheses.PolyMax.Diagonal.JointPrices
import Max.Hypotheses.PolyMax.Diagonal.RaySlopeResidual

/-! # Angular cost polynomial in the number of cancellation bits

A family of actual field models on six cones per site, of degree
linear in n and the bit count, suffices. The angular charge then
grows as the sixth power of the bit count, with no spatial aspect
ratio or total charge assumption. The models form a separate input.
-/
namespace Max.Hypotheses.PolyMax.Diagonal.JointDepth

open Electrostatics RaySurface RayAtlas RayIntegral JointProbe JointApprox JointTransfer
open Resolution.SplitScale Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {S : Set Space}

def degree (n d : ℕ) := 2^16*n*(d+1)

def Models (p : Fin n → Space) (q : Fin n → ℝ) (d : ℕ) :=
  ∃ M : Fin n × Fin 3 × Bool → Model (Fin 3 ⊕ Fin n ⊕ Fin n),
    (∀ f, JointApprox.Low (M f) (degree n d)) ∧
    ∀ x, (∀ i, x ≠ p i) → ∃ f E, Fits (M f) (1/2^d) p q x E ∧
      ratio (M f).G x ≤ gap p x * Conditioned.slope p q x

def budget (n d : ℕ) := 2^168*n^30*(d+1)^6

omit [NeZero n] in
theorem cost (hn : 0 < n) (d : ℕ) :
    price n (degree n (d+3)) (6*n) (3+2*n) ≤ budget n d := by
  have a : n + degree n (d+3) ≤ 2^19*n*(d+1) := by
    unfold degree
    simp only [mul_add,mul_one,mul_assoc]
    omega
  exact (JointPrices.cones hn _).trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a 6)).trans_eq
    (by unfold budget; ring))

theorem resolves (hx : x ∈ Domain p q) (inside : bearing p q x ∈ RayBudget.square)
    (enough : gap p x * Conditioned.slope p q x ≤ 2^d * ‖field p q x‖)
    {G : ℝ} (le : G ≤ gap p x * Conditioned.slope p q x) :
    4 * (1/2^(d+3)) * G ≤ field p q x 0 := by
  have a := le.trans (enough.trans (mul_le_mul_of_nonneg_left (RayRows.amplitude hx inside)
    (by positivity)))
  apply le_trans (mul_le_mul_of_nonneg_left a (by positivity))
  apply le_of_eq
  rw [pow_add]
  field_simp
  ring

theorem polynomial (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (M : Models p q (d+3)) (sub : S ⊆ Domain p q) (A : Atlas S)
    (ok : ∀ x ∈ S, bearing p q x ∈ RayBudget.square →
      gap p x * Conditioned.slope p q x ≤ 2^d * ‖field p q x‖) :
    RayApart.charge p q S ≤ (budget n d : ℝ≥0∞) := by
  obtain ⟨F,low,hit⟩ := M
  have e := JointTransfer.estimate hp hq 0 sub A F low (by positivity : (0:ℝ) < 1/2^(d+3))
    (by
      intro x hx sq
      obtain ⟨f,E,fit,le⟩ := hit _ (sub hx).1.1
      exact ⟨f,E,fit,resolves (sub hx) sq (ok x hx sq) le⟩)
  have a : Fintype.card (Fin n × Fin 3 × Bool) = 6*n := by simp; ring
  have b : Fintype.card (Fin 3 ⊕ Fin n ⊕ Fin n) = 3+2*n := by simp; ring
  rw [a,b] at e
  exact e.trans (Nat.cast_le.mpr (cost (NeZero.pos _) d))

end
end Max.Hypotheses.PolyMax.Diagonal.JointDepth
