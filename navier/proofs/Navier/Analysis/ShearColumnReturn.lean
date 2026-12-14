import Navier.Analysis.ShearColumnSupport
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Signed detector work on a common trajectory

The true and trial states evolve under the same time-dependent generator.
The trial residual is the derivative minus the full right hand side.
For a trial supported on a resolved subspace this includes **minus** the
forcing of the omitted modes. The adjoint is a second, independent trial.
Its test on the primal residual is signed.

With error e = trial minus true, the storage term -m(t) ‖e‖² pays for the
positive terminal passive mass. Taking m(t) = c + d (T - t) also pays for
errors in undamped modes. The residual to control is s - 2 m r, where s
is the adjoint defect and r the primal defect. A modified adjoint with
s = 2 m r makes that cost vanish identically.

Theorems here assume strong paths on the open slab and continuity up to
the endpoints. In particular they do not require derivatives at the
rough reverse endpoint. They do not construct the physical paths.
-/

namespace Navier.Shear.Nonlinear.Column.SignedReturn

open Set MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A trial, or the true path when r is zero. The running observation
is integrated in F. An initial offset will be cancelled explicitly. -/
structure Path (G : ℝ → H →ₗ[ℝ] H) (b : ℝ → H) (T : ℝ) (X r : ℝ → H)
    (F : ℝ → ℝ) : Prop where
  state : ContinuousOn X (Icc 0 T)
  source : ContinuousOn F (Icc 0 T)
  row : ∀ t ∈ Ioo 0 T, HasDerivAt X (G t (X t) + r t) t
  read : ∀ t ∈ Ioo 0 T, HasDerivAt F ⟪b t, X t⟫_ℝ t

/-- The adjoint equation in test form. No operator norm or time derivative
of the generator occurs. The terminal condition is imposed separately. -/
structure Dual (G : ℝ → H →ₗ[ℝ] H) (b : ℝ → H) (T : ℝ) (p s : ℝ → H) : Prop where
  state : ContinuousOn p (Icc 0 T)
  row : ∀ t ∈ Ioo 0 T, ∃ v, HasDerivAt p v t ∧ ∀ z,
    ⟪v, z⟫_ℝ + ⟪p t, G t z⟫_ℝ + ⟪b t, z⟫_ℝ = ⟪s t, z⟫_ℝ

variable {G : ℝ → H →ₗ[ℝ] H} {b X x p r s : ℝ → H} {F f : ℝ → ℝ}
  {a : H} {T c d t : ℝ}

/-- The observation and optimized scalar contribution, before subtracting
the price of the transverse launch. -/
def value (T c : ℝ) (a : H) (x : ℝ → H) (f : ℝ → ℝ) : ℝ :=
  f T - f 0 + ⟪a, x T⟫_ℝ + c * ‖x T‖^2

def weight (T c d t : ℝ) : ℝ := c + d * (T - t)

/-- A computable lower estimate of the gain over the trial. -/
def credit (T c d : ℝ) (p r s : ℝ → H) (t : ℝ) : ℝ :=
  ⟪p t, r t⟫_ℝ - ‖s t - (2 * weight T c d t) • r t‖^2 / (4 * d)

theorem Path.error (trial : Path G b T x r f) (actual : Path G b T X 0 F) :
    Path G b T (fun t => x t - X t) r (fun t => f t - F t) where
  state := trial.state.sub actual.state
  source := trial.source.sub actual.source
  row t ht := by
    refine ((trial.row t ht).sub (actual.row t ht)).congr_deriv ?_
    rw [map_sub, Pi.zero_apply]
    abel
  read t ht := by
    rw [inner_sub_right]
    exact (trial.read t ht).sub (actual.read t ht)

private def storage (T c d : ℝ) (p x : ℝ → H) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f t + ⟪p t, x t⟫_ℝ - weight T c d t * ‖x t‖^2

/-- The exact integrand, retaining both residuals and the dissipation. -/
def work (T c d : ℝ) (G : ℝ → H →ₗ[ℝ] H) (p r s x : ℝ → H) (t : ℝ) : ℝ :=
  ⟪p t, r t⟫_ℝ + ⟪s t - (2 * weight T c d t) • r t, x t⟫_ℝ +
    d * ‖x t‖^2 - 2 * weight T c d t * ⟪x t, G t (x t)⟫_ℝ

private theorem storage_cont (h : Path G b T x r f) (k : Dual G b T p s) :
    ContinuousOn (storage T c d p x f) (Icc 0 T) := by
  have hw : Continuous (weight T c d) := by unfold weight; fun_prop
  exact (h.source.add (k.state.inner (𝕜 := ℝ) h.state)).sub
    (hw.continuousOn.mul (h.state.norm.pow 2))

private theorem storage_rate (h : Path G b T x r f) (k : Dual G b T p s)
    (ht : t ∈ Ioo 0 T) :
    HasDerivAt (storage T c d p x f) (work T c d G p r s x t) t := by
  obtain ⟨v, dv, eq⟩ := k.row t ht
  have dw : HasDerivAt (weight T c d) (-d) t := by
    exact ((((hasDerivAt_id' t).const_sub T).const_mul d).const_add c).congr_deriv (by ring)
  have dx := h.row t ht
  refine (((h.read t ht).add (dv.inner ℝ dx)).sub (dw.mul dx.norm_sq)).congr_deriv ?_
  simp only [work, inner_add_right, inner_sub_left, real_inner_smul_left,
    real_inner_comm (r t) (x t)]
  linarith only [eq (x t)]

private theorem endpoints (start : x 0 = X 0) (terminal : p T = a + (2*c) • x T) :
    storage T c d p (fun t => x t - X t) (fun t => f t - F t) T -
      storage T c d p (fun t => x t - X t) (fun t => f t - F t) 0 =
    value T c a x f - value T c a X F := by
  simp only [storage, start, sub_self, inner_zero_right, norm_zero, terminal,
    weight, value, inner_add_left, real_inner_smul_left, inner_sub_right, norm_sub_sq_real,
    real_inner_self_eq_norm_sq]
  ring

/-- Exact detector-work identity. Taking c = d = 0 gives the linear
adjoint error formula. Taking d = 0 with c positive accounts exactly
for *all* the terminal mass, including the unobserved modes. -/
theorem identity (hT : 0 ≤ T) (actual : Path G b T X 0 F)
    (trial : Path G b T x r f) (dual : Dual G b T p s)
    (start : x 0 = X 0) (terminal : p T = a + (2*c) • x T)
    (hi : IntervalIntegrable (work T c d G p r s (fun t => x t - X t)) volume 0 T) :
    value T c a x f - value T c a X F =
      ∫ t in (0 : ℝ)..T, work T c d G p r s (fun t => x t - X t) t := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    (storage_cont (c := c) (d := d) (trial.error actual) dual)
    (fun _ ht => storage_rate (trial.error actual) dual ht) hi]
  exact (endpoints start terminal).symm

/-- Linearized form of the detector identity. With a compressed adjoint
the first pairing vanishes, but the second retains the feedback from
the exterior. The quadratic error is paid at the terminal time. -/
theorem linearized (hT : 0 ≤ T) (actual : Path G b T X 0 F)
    (trial : Path G b T x r f) (dual : Dual G b T p s)
    (start : x 0 = X 0) (terminal : p T = a + (2*c) • x T)
    {gain : ℝ → ℝ}
    (eq : ∀ t ∈ Ioo 0 T, gain t = ⟪p t, r t⟫_ℝ + ⟪s t, x t - X t⟫_ℝ)
    (hi : IntervalIntegrable gain volume 0 T) :
    value T c a x f - value T c a X F =
      (∫ t in (0 : ℝ)..T, gain t) - c * ‖x T - X T‖^2 := by
  have rate (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (storage T 0 0 p (fun t => x t - X t) (fun t => f t - F t)) (gain t) t := by
    refine (storage_rate (trial.error actual) dual ht).congr_deriv ?_
    simp [work, weight, eq t ht]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    (storage_cont (trial.error actual) dual) rate hi]
  simp only [storage, start, sub_self, inner_zero_right, norm_zero, terminal,
    weight, value, inner_add_left, real_inner_smul_left, inner_sub_right, norm_sub_sq_real,
    real_inner_self_eq_norm_sq]
  ring

/-- A local quadratic test. This version allows separate penalties on
different spectral bands and involves no unknown solution in the test.
Only the lower estimate needs to be integrable. -/
theorem gain_le (hT : 0 ≤ T) (actual : Path G b T X 0 F)
    (trial : Path G b T x r f) (dual : Dual G b T p s)
    (start : x 0 = X 0) (terminal : p T = a + (2*c) • x T)
    {gain : ℝ → ℝ} (hi : IntegrableOn gain (Icc 0 T))
    (localTest : ∀ t ∈ Ioo 0 T, ∀ z : H,
      gain t ≤ ⟪p t, r t⟫_ℝ + ⟪s t - (2 * weight T c d t) • r t, z⟫_ℝ +
        d * ‖z‖^2 - 2 * weight T c d t * ⟪z, G t z⟫_ℝ) :
    (∫ t in (0 : ℝ)..T, gain t) ≤ value T c a x f - value T c a X F := by
  rw [← endpoints (p := p) (d := d) start terminal]
  refine intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hT
    (storage_cont (trial.error actual) dual)
    (g' := work T c d G p r s (fun t => x t - X t))
    (fun _ ht => (storage_rate (trial.error actual) dual ht).hasDerivWithinAt) hi ?_
  exact fun t ht => localTest t ht (x t - X t)

/-- A scalar completion of squares. For zero damping the zero-defect
case is still valid, so it need not be handled by a singular limit. -/
theorem defect_le (y z : H) (hd : 0 ≤ d) (hz : d = 0 → y = 0) :
    -(‖y‖^2 / (4*d)) ≤ ⟪y, z⟫_ℝ + d * ‖z‖^2 := by
  rcases hd.eq_or_lt with h | h
  · simp [← h, hz h.symm]
  rw [neg_div', div_le_iff₀ (by positivity : 0 < 4*d)]
  have hs := sq_nonneg ‖y + (2*d) • z‖
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs] at hs
  linarith only [hs]

/-- An a posteriori bound needing only dissipativity. The time slope d
can be taken arbitrarily small for an accurate modified adjoint. -/
theorem credit_le (hT : 0 ≤ T) (actual : Path G b T X 0 F)
    (trial : Path G b T x r f) (dual : Dual G b T p s)
    (start : x 0 = X 0) (terminal : p T = a + (2*c) • x T)
    (hc : 0 ≤ c) (hd : 0 < d)
    (diss : ∀ t ∈ Ioo 0 T, ∀ z, ⟪z, G t z⟫_ℝ ≤ 0)
    (hi : IntegrableOn (credit T c d p r s) (Icc 0 T)) :
    (∫ t in (0 : ℝ)..T, credit T c d p r s t) ≤ value T c a x f - value T c a X F := by
  apply gain_le (d := d) hT actual trial dual start terminal hi
  intro t ht z
  have hw : 0 ≤ weight T c d t := add_nonneg hc (mul_nonneg hd.le (sub_nonneg.mpr ht.2.le))
  have hlo := defect_le (s t - (2 * weight T c d t) • r t) z hd.le
    (fun h => (hd.ne' h).elim)
  unfold credit
  linarith only [hlo, mul_nonpos_of_nonneg_of_nonpos hw (diss t ht z)]

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {C : Response U}

/-- Transfer a bound on the actual value to the price for all launches.
The scalar launch space can differ from the space of modal coordinates. -/
theorem supports_of_value
    (forced : C.forced ≤ F T - F 0 + ⟪a, X T⟫_ℝ)
    (passive : ‖C.passive‖^2 ≤ 0.768 * (c * ‖X T‖^2))
    (price : value T c a X F ≤ 1.68 + 0.192 * C.spend) :
    C.Supports 1.68 0.192 := by
  rw [C.supports_iff (by norm_num)]
  unfold Response.Reduced
  unfold value at price
  linarith only [forced, passive, price]

/-- Computable price test against one common time-dependent generator.
Only the endpoint identifications and evolution refer to the true state. -/
theorem supports (hT : 0 ≤ T) (actual : Path G b T X 0 F)
    (trial : Path G b T x r f) (dual : Dual G b T p s)
    (start : x 0 = X 0) (terminal : p T = a + (2*c) • x T)
    (hc : 0 ≤ c) (hd : 0 < d)
    (diss : ∀ t ∈ Ioo 0 T, ∀ z, ⟪z, G t z⟫_ℝ ≤ 0)
    (hi : IntegrableOn (credit T c d p r s) (Icc 0 T))
    (forced : C.forced ≤ F T - F 0 + ⟪a, X T⟫_ℝ)
    (passive : ‖C.passive‖^2 ≤ 0.768 * (c * ‖X T‖^2))
    (price : value T c a x f - (∫ t in (0 : ℝ)..T, credit T c d p r s t) ≤
      1.68 + 0.192 * C.spend) : C.Supports 1.68 0.192 := by
  apply supports_of_value forced passive
  linarith only [price, credit_le hT actual trial dual start terminal hc hd diss hi]

end
end Navier.Shear.Nonlinear.Column.SignedReturn

/-- info: 'Navier.Shear.Nonlinear.Column.SignedReturn.identity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.SignedReturn.identity

/-- info: 'Navier.Shear.Nonlinear.Column.SignedReturn.linearized' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.SignedReturn.linearized

/-- info: 'Navier.Shear.Nonlinear.Column.SignedReturn.gain_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.SignedReturn.gain_le

/-- info: 'Navier.Shear.Nonlinear.Column.SignedReturn.credit_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.SignedReturn.credit_le

/-- info: 'Navier.Shear.Nonlinear.Column.SignedReturn.supports' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.SignedReturn.supports
