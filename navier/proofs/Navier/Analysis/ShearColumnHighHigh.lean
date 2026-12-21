import Navier.Analysis.ShearColumnSupport
import Navier.Analysis.ShearColumnGalerkin

/-!
# Nearly opposite launches with a signed low return

With m = (1,0), take k = (n,n), l = m-k. The first polarization is
real and the second imaginary. Include both conjugates. At m the
pressure projection keeps only the vertical component. At k-l even
the unprojected interaction is small. The heat response and detector
calculated here concern the quadratic velocity source. Further terms
in the full nonlinear observation require a separate estimate.
-/

namespace Navier.Shear.Nonlinear.Column.HighHigh

open Pair Galerkin Real
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

def k (n : ℤ) : Index := (n,n)
def l (n : ℤ) : Index := (1-n,-n)

private def atom (p j : Index) (z : ℂ) : ℂ :=
  (if j = p then z else 0) + (if j = -p then conj z else 0)

private theorem atom_neg (p j : Index) (z : ℂ) :
    atom p (-j) z = conj (atom p j z) := by
  simp [atom, neg_eq_iff_eq_neg]
  split_ifs <;> simp [add_comm]

private theorem solenoidal (p j : Index) (y z : ℂ)
    (h : (p.1 : ℂ)*y + (p.2 : ℂ)*z = 0) :
    (j.1 : ℂ)*atom p j y + (j.2 : ℂ)*atom p j z = 0 := by
  have g := congrArg (conj : ℂ → ℂ) h
  simp at g
  have a : (j.1 : ℂ)*(if j=p then y else 0) + (j.2 : ℂ)*(if j=p then z else 0) = 0 := by
    split <;> simp_all only [mul_zero, add_zero]
  have b : (j.1 : ℂ)*(if j= -p then conj y else 0) +
      (j.2 : ℂ)*(if j= -p then conj z else 0) = 0 := by
    split
    · subst j
      simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
      linear_combination -g
    simp
  unfold atom
  linear_combination a + b

/-- Real signed lattice velocity with arbitrary amplitudes. At forward
time s the two amplitudes may include the respective heat factors. -/
def launch (n : ℤ) (hn : 2 ≤ n) (A C : ℝ) : Velocity where
  y j := atom (k n) j (-A) + atom (l n) j (-Complex.I*C)
  z j := atom (k n) j A + atom (l n) j (Complex.I*C*(1-(n:ℂ)⁻¹))
  real_y j := by rw [atom_neg, atom_neg, map_add]
  real_z j := by rw [atom_neg, atom_neg, map_add]
  divergence j := by
    have a := solenoidal (k n) j (-A) A (by simp [k])
    have b := solenoidal (l n) j (-Complex.I*C) (Complex.I*C*(1-(n:ℂ)⁻¹)) (by
      have nz : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      simp only [l, Int.cast_sub, Int.cast_neg, Int.cast_one]
      field_simp
      ring)
    linear_combination a + b

/-- Two orders of convection at the sum, before applying pressure
and before moving convection to the right of the equation. -/
def cross (v : Velocity) (p q : Index) (u : Index → ℂ) : ℂ :=
  v.edge (p+q) q * u q + v.edge (p+q) p * u p

private theorem entries {n : ℤ} (hn : 2 ≤ n) (A C : ℝ) :
    (launch n hn A C).y (k n) = -A ∧ (launch n hn A C).z (k n) = A ∧
    (launch n hn A C).y (l n) = -Complex.I*C ∧
    (launch n hn A C).z (l n) = Complex.I*C*(1-(n:ℂ)⁻¹) := by
  have a : k n ≠ -(k n) := fun h => by
    have := congrArg Prod.snd h
    simp [k] at this
    omega
  have b : l n ≠ -(l n) := fun h => by
    have := congrArg Prod.snd h
    simp [l] at this
    omega
  have c : k n ≠ l n := fun h => by
    have := congrArg Prod.snd h
    simp [k,l] at this
    omega
  have d : k n ≠ -(l n) := fun h => by
    have := congrArg Prod.fst h
    simp [k,l] at this
    omega
  have e : l n ≠ -(k n) := fun h => d (neg_eq_iff_eq_neg.mp h.symm)
  simp [launch, atom, a, b, c, c.symm, d, e]

theorem convection {n : ℤ} (hn : 2 ≤ n) (A C : ℝ) :
    let v := launch n hn A C
    k n + l n = (1,0) ∧
    cross v (k n) (l n) v.y = -2*A*C ∧
    cross v (k n) (l n) v.z = (2-(n:ℂ)⁻¹)*A*C ∧
    cross v (k n) (-(l n)) v.y = 0 ∧
    cross v (k n) (-(l n)) v.z = -(n:ℂ)⁻¹*A*C := by
  obtain ⟨a,b,c,d⟩ := entries hn A C
  have nz : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  refine ⟨by ext <;> simp [k,l], ?_⟩
  simp only [cross, Velocity.edge, add_sub_cancel_right, add_sub_cancel_left,
    Velocity.real_y, Velocity.real_z, a, b, c, d, map_neg, map_mul, map_sub, map_one,
    map_inv₀, Complex.conj_ofReal, Complex.conj_I, map_intCast]
  simp only [k,l, Prod.fst_neg,
    Prod.snd_neg, Int.cast_sub, Int.cast_one, Int.cast_neg]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring_nf <;> simp [Complex.I_sq]

theorem detector {n : ℤ} (hn : 2 ≤ n) (A C : ℝ) :
    let v := launch n hn A C
    v.y (k n) + v.z (k n) = 0 ∧ v.y (l n) + v.z (l n) = -Complex.I*C*(n:ℂ)⁻¹ := by
  obtain ⟨a,b,c,d⟩ := entries hn A C
  simp only [a,b,c,d,neg_add_cancel,true_and]
  ring

theorem support {n : ℤ} (hn : 2 ≤ n) (A C : ℝ) (j : Index)
    (hj : j ∉ ({k n, -(k n), l n, -(l n)} : Finset Index)) :
    (launch n hn A C).y j = 0 ∧ (launch n hn A C).z j = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  simp [launch, atom, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2]

/-- For perpendicular polarizations (-b,a), (-d,c), the component of
both real ordered products along the perpendicular output is a determinant
times a difference of squared lengths. Either factor can vanish. -/
theorem cancellation (a b c d : ℝ) :
    (-b*c+a*d)*((b+d)*d+(a+c)*c) + (-d*a+c*b)*((b+d)*b+(a+c)*a) =
      (a*d-b*c)*((c^2+d^2)-(a^2+b^2)) := by ring

def rate (n : ℝ) := 2*n^2 + ((1-n)^2+n^2)

/-- Vertical coefficient from the low interaction, per unit product AC. -/
def low (n t : ℝ) := -(exp (-t)-exp (-rate n*t))/(2*n^2)

theorem low_row {n : ℝ} (hn : 2 ≤ n) (t : ℝ) :
    low n 0 = 0 ∧ HasDerivAt (low n)
      (-low n t - (2-n⁻¹)*exp (-rate n*t)) t := by
  have nz : n ≠ 0 := by linarith
  refine ⟨by simp [low], ?_⟩
  have h := hasDerivAt_id' t
  refine ((h.neg.exp.sub (h.const_mul (-rate n)).exp).neg.div_const (2*n^2)).congr_deriv ?_
  unfold low rate
  simp only [Pi.neg_apply]
  field_simp
  ring

/-- Detector response to -6 times the low velocity. -/
def reading (n t : ℝ) :=
  3/n^2 * (exp (-t) - exp (-t)^2 -
    (exp (-t)^2 - exp (-rate n*t))/(rate n-2))

theorem reading_row {n : ℝ} (hn : 2 ≤ n) (t : ℝ) :
    reading n 0 = 0 ∧ HasDerivAt (reading n)
      (-2*reading n t - 6*low n t) t := by
  have nz : n ≠ 0 := by linarith
  have r : rate n - 2 ≠ 0 := by unfold rate; nlinarith [sq_nonneg (1-n)]
  refine ⟨by simp [reading], ?_⟩
  have h := hasDerivAt_id' t
  have g := h.neg.exp
  refine (((g.sub (g.fun_pow 2)).sub (((g.fun_pow 2).sub
    (h.const_mul (-rate n)).exp).div_const (rate n-2))).const_mul (3/n^2)).congr_deriv ?_
  unfold reading low
  simp only [Pi.neg_apply]
  field_simp
  ring

theorem reading_bounds {n T : ℝ} (hn : 16 ≤ n) (peak : LinearPeak T) :
    0.74 ≤ n^2*reading n T ∧ n^2*reading n T ≤ 0.75 := by
  have nz : n ≠ 0 := by linarith
  have r : 900 ≤ rate n - 2 := by
    unfold rate
    nlinarith [sq_nonneg (n-16)]
  have hr : 0 < rate n - 2 := by linarith
  have a : exp (-rate n*T) ≤ exp (-T)^2 := by
    rw [sq, ← exp_add]
    exact exp_le_exp.mpr (by nlinarith [mul_nonneg hr.le peak.mem.1])
  have b : (exp (-T)^2-exp (-rate n*T))/(rate n-2) ≤ 0.001 := by
    rw [div_le_iff₀ hr]
    linarith only [pow_le_pow_left₀ (exp_pos _).le peak.coordinate.2.le 2, r, exp_pos (-rate n*T)]
  rw [reading, ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 nz)]
  constructor
  · linarith only [b, peak.coordinate.1,
      pow_le_pow_left₀ (exp_pos _).le peak.coordinate.2.le 2]
  linarith only [div_nonneg (sub_nonneg.mpr a) hr.le, sq_nonneg (exp (-T)-0.5)]

/-- Pell iteration gives arbitrarily large integer radii separating the
two waves. Both waves are omitted at the smaller radius n. -/
theorem cutoffs (r : ℕ) :
    ∃ n N : ℤ, (r:ℤ)+2 ≤ n ∧ n ≤ N ∧
      n^2 < (l n).1^2+(l n).2^2 ∧ (l n).1^2+(l n).2^2 ≤ N^2 ∧
      (k n).1^2+(k n).2^2 = N^2+1 := by
  have step (s : ℕ) : ∃ n N : ℤ, (s:ℤ)+2 ≤ n ∧ n ≤ N ∧ 2*n^2=N^2+1 := by
    induction s with
    | zero => exact ⟨5,7,by norm_num,by norm_num,by norm_num⟩
    | succ s ih =>
      obtain ⟨n,N,a,b,c⟩ := ih
      refine ⟨3*n+2*N,4*n+3*N,by omega,by omega,?_⟩
      linear_combination c
  obtain ⟨n,N,a,b,c⟩ := step r
  refine ⟨n,N,a,b,?_,?_,?_⟩
  · simp only [l]
    nlinarith [sq_pos_of_ne_zero (show 1-n ≠ 0 by omega)]
  · simp only [l]
    nlinarith
  simp only [k]
  linarith

end
end Navier.Shear.Nonlinear.Column.HighHigh

/-- info: 'Navier.Shear.Nonlinear.Column.HighHigh.convection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.HighHigh.convection

/-- info: 'Navier.Shear.Nonlinear.Column.HighHigh.cancellation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.HighHigh.cancellation

/-- info: 'Navier.Shear.Nonlinear.Column.HighHigh.detector' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.HighHigh.detector

/-- info: 'Navier.Shear.Nonlinear.Column.HighHigh.support' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.HighHigh.support

/-- info: 'Navier.Shear.Nonlinear.Column.HighHigh.low_row' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.HighHigh.low_row

/-- info: 'Navier.Shear.Nonlinear.Column.HighHigh.reading_row' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.HighHigh.reading_row

/-- info: 'Navier.Shear.Nonlinear.Column.HighHigh.reading_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.HighHigh.reading_bounds

/-- info: 'Navier.Shear.Nonlinear.Column.HighHigh.cutoffs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.HighHigh.cutoffs
