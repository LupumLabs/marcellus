import Navier.ObservationCertificates.ResidualMemory
import Mathlib.Data.Matrix.Mul

/-! An antisymmetric matrix action embedded into a strictly positive stationary kernel.
The original action, its transpose, and the stationary pairing are identified exactly. -/

namespace Navier.ObservationCertificates.ResidualRecurrence.Lift

open Matrix StationaryKernel ProjectedRate ResidualMemory
open scoped BigOperators

noncomputable section

variable {I : Type*} [Fintype I] [Nonempty I]

/-- The Gram factor of `Q = [Id; -Id]` in the doubled uniform law. -/
def gramScale (I : Type*) [Fintype I] : ℝ := (Fintype.card I : ℝ)⁻¹

def mass (I : Type*) [Fintype I] : ℝ := gramScale I / 2

theorem gramScale_pos : 0 < gramScale I := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

theorem mass_pos : 0 < mass I := half_pos gramScale_pos

def Q (u : I → ℝ) (s : Bool × I) : ℝ := if s.1 then u s.2 else -u s.2

def entry (T : Matrix I I ℝ) (s t : Bool × I) : ℝ :=
  mass I + (if s.1 = t.1 then T s.2 t.2 else -T s.2 t.2) / 2

/-- The finite admission on the actual signed entries of the scaled block. -/
def Small (T : Matrix I I ℝ) : Prop := ∀ i j, |T i j| ≤ mass I

omit [Nonempty I] in
theorem entry_floor {T : Matrix I I ℝ} (small : Small T) (s t : Bool × I) :
    mass I / 2 ≤ entry T s t := by
  have h := abs_le.mp (small s.2 t.2)
  unfold entry
  split <;> linarith

theorem entry_positive {T : Matrix I I ℝ} (small : Small T) (s t : Bool × I) :
    0 < entry T s t := (half_pos mass_pos).trans_le (entry_floor small s t)

omit [Nonempty I] in
theorem entry_transpose (T : Matrix I I ℝ) (s t : Bool × I) :
    entry Tᵀ t s = entry T s t := by
  rcases s with ⟨a,i⟩
  rcases t with ⟨b,j⟩
  cases a <;> cases b <;> rfl

private theorem sum_gramScale : (∑ _ : I, gramScale I) = 1 := by
  simp [gramScale, Fintype.card_ne_zero]

theorem row_sum (T : Matrix I I ℝ) (s : Bool × I) : ∑ t, entry T s t = 1 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib, ← sum_gramScale (I := I)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases s with ⟨b,j⟩
  cases b <;> simp [entry, mass] <;> ring

theorem column_sum (T : Matrix I I ℝ) (t : Bool × I) : ∑ s, entry T s t = 1 := by
  simpa only [entry_transpose] using row_sum Tᵀ t

/-- The doubled law has uniform masses and every entry is at least half the uniform mass. -/
def kernel (T : Matrix I I ℝ) (small : Small T) : StationaryKernel (Bool × I) where
  transition := entry T
  weight _ := mass I
  transition_nonneg s t := (entry_positive small s t).le
  weight_nonneg _ := mass_pos.le
  row_sum := row_sum T
  weight_sum := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib, ← sum_gramScale (I := I)]
    exact Finset.sum_congr rfl fun _ _ => by unfold mass; ring
  stationary t := by rw [← Finset.mul_sum, column_sum, mul_one]

omit [Nonempty I] in
theorem small_transpose {T : Matrix I I ℝ} (small : Small T) : Small Tᵀ := fun i j => small j i

def adjoint (T : Matrix I I ℝ) (small : Small T) : StationaryAdjoint (kernel T small) :=
  adjointOfFlux _ (kernel Tᵀ (small_transpose small)) rfl fun s t => by
    change mass I * entry T s t = mass I * entry Tᵀ t s
    rw [entry_transpose]

/-- The constant part vanishes on every antisymmetric vector, leaving precisely `T`. -/
theorem action_Q (T : Matrix I I ℝ) (small : Small T) (u : I → ℝ) :
    action (kernel T small) (Q u) = Q (T *ᵥ u) := by
  funext s
  change (∑ t, entry T s t * Q u t) = _
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  rcases s with ⟨b,j⟩
  cases b
  · change _ = -(∑ i, T j i * u i)
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [entry, Q]; ring
  · change _ = ∑ i, T j i * u i
    exact Finset.sum_congr rfl fun i _ => by simp [entry, Q]; ring

theorem adjoint_action_Q (T : Matrix I I ℝ) (small : Small T) (u : I → ℝ) :
    action (adjoint T small).backward (Q u) = Q (Tᵀ *ᵥ u) :=
  action_Q Tᵀ (small_transpose small) u

theorem pairing_Q (T : Matrix I I ℝ) (small : Small T) (u v : I → ℝ) :
    pairing (kernel T small) (Q u) (Q v) = gramScale I * (u ⬝ᵥ v) := by
  change (∑ s : Bool × I, mass I * (Q u s * Q v s)) = _
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp [Q, mass]; ring

theorem average_Q (T : Matrix I I ℝ) (small : Small T) (u : I → ℝ) :
    (kernel T small).average (Q u) = 0 := by
  change (∑ s : Bool × I, mass I * Q u s) = 0
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun _ _ => by simp [Q]

omit [Fintype I] [Nonempty I] in
theorem Q_sub (u v : I → ℝ) : Q (u-v) = Q u - Q v := by
  funext s
  rcases s with ⟨b,i⟩
  cases b <;> simp [Q]
  ring

end

end Navier.ObservationCertificates.ResidualRecurrence.Lift

/-- info: 'Navier.ObservationCertificates.ResidualRecurrence.Lift.entry_floor'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.ResidualRecurrence.Lift.entry_floor

/-- info: 'Navier.ObservationCertificates.ResidualRecurrence.Lift.adjoint_action_Q'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.ResidualRecurrence.Lift.adjoint_action_Q

/-- info: 'Navier.ObservationCertificates.ResidualRecurrence.Lift.pairing_Q'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.ResidualRecurrence.Lift.pairing_Q
