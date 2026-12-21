import Navier.Analysis.ShearColumnReachableTail

/-! # The active radius cannot be dropped from the exterior estimate -/

namespace Navier.Shear.Nonlinear.Column.Reachable

open Pair Galerkin
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

/-- One conjugate pair, with unit stream amplitude. -/
private def carrier (p : Index) : Velocity where
  y k := if k = p ∨ k = -p then Complex.I * (k.2:ℂ) else 0
  z k := if k = p ∨ k = -p then -Complex.I * (k.1:ℂ) else 0
  real_y k := by simp [neg_eq_iff_eq_neg,or_comm]; split <;> simp
  real_z k := by simp [neg_eq_iff_eq_neg,or_comm]; split <;> simp
  divergence k := by split <;> ring

private theorem lengths (j l : Index) :
    let v := carrier (j-l)
    ‖v.edge j l‖^2 = ((j.1:ℝ)*l.2-(j.2:ℝ)*l.1)^2 ∧
    diss v (j-l) = freq (j-l)^2 := by
  intro v
  have d : v.edge j l = (((j.1:ℝ)*l.2-(j.2:ℝ)*l.1:ℝ):ℂ) := by
    simp [v,carrier,Velocity.edge]
    ring_nf
    simp [Complex.I_sq]
  rw [d,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  refine ⟨rfl,?_⟩
  unfold diss freq
  unfold v
  generalize j-l = k
  simp [carrier,sq_abs]
  ring

/-- Equality when the first omitted squared frequency is 100.
The velocity is retained and the scalar is omitted. -/
theorem sharp :
    ∃ v : Velocity, ∃ j l : Index, freq j = 25 ∧ freq (j-l) = 45 ∧ freq l = 100 ∧
      0 < ‖v.edge j l‖^2 ∧
      (100-25)^2 * ‖v.edge j l‖^2 = freq j * diss v (j-l) * freq l := by
  let j : Index := (5,0)
  let l : Index := (8,6)
  refine ⟨carrier (j-l),j,l,?_⟩
  rw [(lengths j l).1,(lengths j l).2]
  norm_num [j,l,freq]

/-- With evaluation radius 104 and active radius 10, even replacing
the valid denominator 10717 by 10741 is false for a single edge. -/
theorem disk104_escape :
    ∃ v : Velocity, ∃ j l : Index, freq j = 100 ∧ freq (j-l) < 10817 ∧ 10817 ≤ freq l ∧
      freq j * diss v (j-l) * freq l < 10741^2 * ‖v.edge j l‖^2 := by
  let j : Index := (10,0)
  let l : Index := (25,101)
  refine ⟨carrier (j-l),j,l,?_⟩
  rw [(lengths j l).1,(lengths j l).2]
  norm_num [j,l,freq]

/-- A terminal correction carrying both sensor coefficients at their
actual magnitudes cannot use a unit weighted sum. -/
theorem sensor {S : Finset Index} {ψ : Index → ℂ}
    (plus : (1,1) ∈ S) (minus : (-1,-1) ∈ S)
    (p : ‖ψ (1,1)‖ = 1) (m : ‖ψ (-1,-1)‖ = 1) :
    2.828 < weight S ψ := by
  have sub : ({(1,1),(-1,-1)} : Finset Index) ⊆ S := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨plus,minus⟩
  have lower : 1.414 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  apply lt_of_lt_of_le _ (Finset.sum_le_sum_of_subset_of_nonneg sub
    (f := fun j => Real.sqrt (freq j) * ‖ψ j‖) (fun _ _ _ => by positivity))
  rw [Finset.sum_pair (by decide),p,m]
  norm_num [freq]
  linarith only [lower]

end
end Navier.Shear.Nonlinear.Column.Reachable

/-- info: 'Navier.Shear.Nonlinear.Column.Reachable.sharp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reachable.sharp

/-- info: 'Navier.Shear.Nonlinear.Column.Reachable.disk104_escape' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reachable.disk104_escape

/-- info: 'Navier.Shear.Nonlinear.Column.Reachable.sensor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reachable.sensor
