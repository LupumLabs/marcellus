import Navier.Analysis.ShearColumnGalerkinBox

/-!
# Real trial rows in the two-roll strip

The outer two rows on each side retain the transport defects of trials
supported on the inner thirteen rows. The negative vertical frequency
carries the complex conjugate at the opposite horizontal frequency.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll

open Pair Complex
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

def strip : Band where
  waves := Finset.Icc (-8 : ℤ) 8 ×ˢ ({1,-1} : Finset ℤ)
  mean := by norm_num
  flip := by
    rintro ⟨j,k⟩
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton, Prod.neg_mk]
    omega
  source := by norm_num
  sensor := by norm_num

theorem mem_strip (j : Index) : j ∈ strip.waves ↔ |j.1| ≤ 8 ∧ (j.2 = 1 ∨ j.2 = -1) := by
  simp only [strip, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
    Finset.mem_singleton, abs_le]

def lift : (ℤ → ℝ) →ₗ[ℝ] strip.Field where
  toFun x := WithLp.toLp 2 fun j =>
    if j.val.2 = 1 then phase j.val.1 * x j.val.1
    else conj (phase (-j.val.1) * x (-j.val.1))
  map_add' x y := by
    ext j
    simp [mul_add, ite_add_ite]
  map_smul' r x := by
    ext j
    simp [Complex.real_smul, mul_left_comm]

theorem lift_pos (x : ℤ → ℝ) (j : ℤ) (h : (j,1) ∈ strip.waves) :
    lift x ⟨(j,1),h⟩ = phase j * x j := by
  simp [lift]

theorem lift_neg (x : ℤ → ℝ) (j : ℤ) (h : -(j,1) ∈ strip.waves) :
    lift x ⟨-(j,1),h⟩ = conj (phase j * x j) := by
  norm_num [lift]

theorem guard (x : ℤ → ℝ) (hx : ∀ j, 6 < |j| → x j = 0)
    (j : strip.waves) (hj : 6 < |j.val.1|) : lift x j = 0 := by
  simp [lift, hx _ hj, hx (-j.val.1) (by rwa [abs_neg])]

theorem lift_seed : lift (fun j => if j = 1 then 1 else 0) = strip.detector := by
  apply PiLp.ext
  rintro ⟨⟨j,k⟩,h⟩
  rcases (mem_strip _ |>.mp h).2 with hk|hk <;> change k = _ at hk <;> subst k
  · by_cases hj : j = 1 <;>
      norm_num [lift, detector, PiLp.single_apply, Subtype.ext_iff, Prod.ext_iff, hj, phase_seed.1]
  · by_cases hj : j = -1 <;>
      norm_num [lift, detector, PiLp.single_apply, Subtype.ext_iff, Prod.ext_iff, hj,
        neg_eq_iff_eq_neg, phase_seed.1]

def sourceRow (t : ℝ) (j : ℤ) := if j = 0 then 3 * Real.exp (-t) else 0

def transportRow (a b s : ℝ) (x : ℤ → ℝ) (j : ℤ) :=
  a * Real.exp (-s) * (x (j+1) - x (j-1)) +
  b * Real.exp (-4*s) * (x (j+2) - x (j-2))

def densityRow (a b T t : ℝ) (X P dX dP : ℤ → ℝ) (j : ℤ) :=
  let r := dX j + (j : ℝ)^2 * X j - transportRow a b (T-t) X j
  let s := dP j - (j : ℝ)^2 * P j - transportRow a b (T-t) P j + sourceRow t j
  2 * (sourceRow t j * X j - P j * r) + (r - 2*t*s)^2 / 2

def endpointRow (T : ℝ) (X P : ℤ → ℝ) (j : ℤ) :=
  let c := massPrice 0.192 T
  2 * (sourceRow T j * X j + c * (X j)^2 + 2*T*(sourceRow T j + 2*c*X j - P j)^2)

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.lift_seed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.lift_seed

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.guard' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.guard
