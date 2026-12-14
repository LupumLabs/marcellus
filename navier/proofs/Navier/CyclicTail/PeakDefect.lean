import Navier.Analysis.PolynomialTransport
import Navier.CyclicTail.PeakHorizon

/-!
# Forward residual transfer lower witness

Use normalized time u = s/T and take the scalar decay out of the polynomial.
Every residual coefficient is measured on the full lattice, including exits.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

open ContinuousLinearMap

set_option autoImplicit false
noncomputable section

private def transport (T u : ℝ) : Lattice →L[ℝ] Lattice :=
  Real.exp (-(19 / 20) * T) • NormedSpace.exp ((u - 1) • ((T * (10 / 3)) • drift))

private theorem transport_zero (T : ℝ) : transport T 0 = weightedFlow T := by
  rw [transport, weightedFlow, exposureFlow_const, exposureFlow, smul_smul, smul_smul,
    ← Real.exp_add]
  congr 3 <;> ring

private theorem transport_bound {T u : ℝ} (ht : 0 ≤ T) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ‖transport T u‖ ≤ Real.exp (8849 / 100000 * T) := by
  have eq : transport T u = Real.exp (-(19 / 20) * T) •
      exposureFlow 0 ((1 - u) * T * 20) := by
    simp only [transport, exposureFlow, neg_zero, Real.exp_zero, one_smul, smul_smul]
    congr 3; ring
  rw [eq, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left (exposure_floor _ _) (Real.exp_pos _).le).trans ?_
  have hn := sub_nonneg.mpr hu.2
  rw [← Real.exp_add, abs_of_nonneg (by positivity : 0 ≤ (1 - u) * T * 20)]
  exact Real.exp_le_exp.mpr (by linarith only [mul_nonneg hu.1 ht])

private theorem transport_deriv (T u : ℝ) :
    HasDerivAt (transport T) (transport T u * ((T * (10 / 3)) • drift)) u := by
  have d := (hasDerivAt_exp_smul_const ((T * (10 / 3)) • drift) (u - 1)).scomp u
    ((hasDerivAt_id' u).sub_const 1)
  refine (d.const_smul (Real.exp (-(19 / 20) * T))).congr_deriv ?_
  simp only [transport, one_smul, smul_mul_assoc]

/-- The derivative of a scalar budget bounds the normalized residual.
Transporting the approximate path to time T gives the error estimate. -/
theorem forward_defect {T : ℝ} (ht : 0 ≤ T) {p dp : ℝ → Lattice} {q dq : ℝ → ℝ}
    (hp : ∀ u, HasDerivAt p (dp u) u) (hq : ∀ u, HasDerivAt q (dq u) u)
    (zero : q 0 = 0)
    (residual : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖dp u + (T * (10 / 3)) • drift (p u)‖ ≤ dq u) :
    ‖Real.exp (-(19 / 20) * T) • p 1 - weightedFlow T (p 0)‖ ≤
      Real.exp (8849 / 100000 * T) * q 1 := by
  have bound := Navier.Analysis.PolynomialTransport.transport zero_le_one (transport_deriv T)
    (fun _ h => transport_bound ht h) hp hq zero residual
  have last (v : Lattice) : transport T 1 v = Real.exp (-(19 / 20) * T) • v := by
    simp [transport]
  simpa only [last, transport_zero] using bound

/-- The coefficient after the last one is zero. The last drift term remains.
Each r j can be the sum of interior and boundary error bounds. -/
theorem forward_polynomial {T : ℝ} (ht : 0 ≤ T) {n : ℕ} {c : ℕ → Lattice} {r : ℕ → ℝ}
    (stop : c (n + 1) = 0)
    (coeff : ∀ j ≤ n, ‖((j : ℝ) + 1) • c (j + 1) + (T * (10 / 3)) • drift (c j)‖ ≤ T * r j) :
    ‖Real.exp (-(19 / 20) * T) • (∑ j ∈ Finset.range (n + 1), c j) - weightedFlow T (c 0)‖ ≤
      Real.exp (8849 / 100000 * T) * ∑ j ∈ Finset.range (n + 1), T / (j + 1 : ℝ) * r j := by
  have bound := Navier.Analysis.PolynomialTransport.polynomial zero_le_one (transport_deriv T)
    (fun _ h => transport_bound ht h) (r := fun j => T * r j) stop coeff
  have last (v : Lattice) : transport T 1 v = Real.exp (-(19 / 20) * T) • v := by
    simp [transport]
  simpa only [last, transport_zero, one_pow, one_smul, one_mul, div_mul_eq_mul_div] using bound

/-- The computed endpoint y approximates the unscaled polynomial sum.
Propagation error already includes the weight. -/
structure ForwardData where
  c : ℕ → Lattice
  r : ℕ → ℝ
  y : Lattice
  yn : ℝ
  elo : ℝ
  evalerr : ℝ
  eps : ℝ

/-- The degree-24 replay owes full-lattice bounds even at the last coefficient. -/
structure ForwardWitness (d : ForwardData) : Prop where
  input : ‖d.c 0‖ ^ 2 ≤ 1
  stop : d.c 25 = 0
  coeff : ∀ j : ℕ, j ≤ 24 → ‖((j : ℝ) + 1) • d.c (j + 1) +
    (11 / 40 * (10 / 3) : ℝ) • drift (d.c j)‖ ≤ 11 / 40 * d.r j
  budget : Real.exp (8849 / 100000 * (11 / 40)) *
    (∑ j ∈ Finset.range 25, 11 / 40 / (j + 1 : ℝ) * d.r j) ≤ d.eps
  evaluation : ‖d.y - ∑ j ∈ Finset.range 25, d.c j‖ ≤ d.evalerr
  output : d.yn ^ 2 ≤ ‖d.y‖ ^ 2
  scalar : 0 ≤ d.elo ∧ d.elo ≤ Real.exp (-(19 / 20) * (11 / 40))
  margin : peakLower < d.elo * (d.yn - d.evalerr) - d.eps

theorem ForwardWitness.lower {d : ForwardData} (w : ForwardWitness d) : peakLower < ‖weightedFlow (11 / 40)‖ := by
  let z := ∑ j ∈ Finset.range 25, d.c j
  let a := Real.exp (-(19 / 20) * (11 / 40))
  let G := weightedFlow (11 / 40)
  have err : ‖a • z - G (d.c 0)‖ ≤ d.eps :=
    (forward_polynomial (T := 11 / 40) (n := 24) (by norm_num) w.stop w.coeff).trans w.budget
  have out : d.yn - d.evalerr ≤ ‖z‖ := by
    have h := (le_of_sq_le_sq w.output (norm_nonneg _)).trans (norm_le_norm_sub_add d.y z)
    exact sub_le_iff_le_add'.mpr (h.trans (add_le_add_left w.evaluation _))
  have unit : ‖d.c 0‖ ≤ 1 := le_of_sq_le_sq (by simpa using w.input) zero_le_one
  refine w.margin.trans_le ((sub_le_iff_le_add'.mpr ?_ : _ ≤ ‖G (d.c 0)‖).trans
    ((G.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) unit)))
  refine (mul_le_mul_of_nonneg_left out w.scalar.1).trans
    ((mul_le_mul_of_nonneg_right w.scalar.2 (norm_nonneg z)).trans ?_)
  rw [← Real.norm_of_nonneg (Real.exp_pos _).le, ← norm_smul]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add_left err _)

end
end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.forward_defect' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.forward_defect

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.forward_polynomial' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.forward_polynomial

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.ForwardWitness.lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.ForwardWitness.lower
