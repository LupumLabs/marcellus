import Navier.RK3Capture.Kinetic

/-! Charge residual divergence at each cell against pressure and the surrounding face energies. -/

namespace Navier.RK3Capture

open Navier.StaggeredCapture

set_option autoImplicit false
noncomputable section

open Finset

namespace Kinetic

variable {A C : Type} [Fintype A] [Fintype C] {m : Mesh A C} (u : A → C → ℝ)

/-- Average the kinetic energies on the two incident faces in each
direction. This is the coefficient of the advection defect. -/
def cellEnergy (m : Mesh A C) (i : C) : ℝ :=
  ∑ a, (u a i ^ 2 + u a (m.next a i) ^ 2) / 4

theorem advection_pairing :
    (∑ a, advectionLoss (m := m) u a) = pairing (cellEnergy u m) (m.divergence u) := by
  let d := m.divergence u
  have shift (a : A) : (∑ i, u a i ^ 2 * d (m.prev a i)) =
      ∑ i, u a (m.next a i) ^ 2 * d i := by
    apply Fintype.sum_equiv (m.next a).symm
    intro i
    simp [Mesh.prev]
  unfold pairing cellEnergy
  simp only [sum_mul]
  rw [sum_comm (f := fun (i : C) (a : A) =>
    (u a i ^ 2 + u a (m.next a i) ^ 2) / 4 * m.divergence u i)]
  apply sum_congr rfl
  intro a _
  calc
    _ = ((∑ i, u a i ^ 2 * d (m.prev a i)) + (∑ i, u a i ^ 2 * d i)) / 4 := by
      rw [advectionLoss, ← sum_add_distrib]
      simp only [div_eq_mul_inv, sum_mul]
      apply sum_congr rfl
      intro i _
      unfold d
      ring
    _ = _ := by
      rw [shift a, ← sum_add_distrib]
      simp only [div_eq_mul_inv, sum_mul]
      apply sum_congr rfl
      intro i _
      unfold d
      ring

theorem divergence_pairing (p : C → ℝ) :
    divergenceWork (m := m) u p =
      pairing (fun i => p i - cellEnergy u m i) (m.divergence u) := by
  rw [divergenceWork, advection_pairing]
  simp only [pairing, sub_mul, sum_sub_distrib]

/-- A constant shift after decoding cancels in the exact pairing.
Rounding the shifted potential before differencing can change the row. -/
theorem gauge (p : C → ℝ) (offset : ℝ) :
    pairing (fun i => p i + offset) (m.divergence u) = pairing p (m.divergence u) := by
  have grad : m.gradient (fun i => p i + offset) = m.gradient p := by
    funext a i
    simp [Mesh.gradient, difference]
  have h := m.gradient_adjoint u (fun i => p i + offset)
  rwa [grad, m.gradient_adjoint, neg_inj, eq_comm] at h

end Kinetic

/-- info: 'Navier.RK3Capture.Kinetic.advection_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kinetic.advection_pairing

/-- info: 'Navier.RK3Capture.Kinetic.divergence_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kinetic.divergence_pairing

/-- info: 'Navier.RK3Capture.Kinetic.gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kinetic.gauge

end
end Navier.RK3Capture
