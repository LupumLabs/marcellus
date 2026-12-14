import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Curvature from a reduced solve

Work inside one real symmetry sector. The motion of a normalized eigenvector
solves the shifted equation. Coercivity is needed only perpendicular to the
eigenvector, and the trial solve may have an arbitrary parallel component.
The strict test `log_curvature_lt_of_bounds` separates the gap, the fixed
second variation, the target margin, the trial energy and the residual.
The remaining lemmas transfer approximate actions and angle estimates to
the true direction. No spectral count or comparison with other sectors
is proved here.
-/

namespace Navier.Analysis.ReducedCurvature

open Filter Topology
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The last argument is the action of the shifted operator on the trial solve. -/
def trialEnergy (q z Az : E) : ℝ := 2 * ⟪q, z⟫_ℝ - ⟪z, Az⟫_ℝ

/-- Exact defect of the variational approximation. -/
theorem energy_defect {A : E →L[ℝ] E} {w q : E}
    (sym : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) (solve : A w = q) (z : E) :
    ⟪q, w⟫_ℝ - trialEnergy q z (A z) = ⟪w - z, A (w - z)⟫_ℝ := by
  rw [trialEnergy, map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
    ← sym w z, solve, real_inner_comm q w, real_inner_comm q z]
  ring

/-- Remove the null direction before applying the gap. -/
private theorem energy_bounds {A : E →L[ℝ] E} {v : E} {Δ : ℝ}
    (sym : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) (unit : ‖v‖ = 1) (null : A v = 0)
    (pos : 0 < Δ) (gap : ∀ x, ⟪v, x⟫_ℝ = 0 → Δ * ‖x‖ ^ 2 ≤ ⟪x, A x⟫_ℝ) (y : E) :
    Δ * ‖y - ⟪v, y⟫_ℝ • v‖ ^ 2 ≤ ⟪y, A y⟫_ℝ ∧ ⟪y, A y⟫_ℝ ≤ ‖A y‖ ^ 2 / Δ := by
  let x := y - ⟪v, y⟫_ℝ • v
  have hx : ⟪v, x⟫_ℝ = 0 := by
    simp [x, inner_sub_right, real_inner_smul_right, unit]
  have act : A x = A y := by simp [x, null]
  have eq : ⟪x, A y⟫_ℝ = ⟪y, A y⟫_ℝ := by
    dsimp only [x]
    rw [inner_sub_left, real_inner_smul_left, ← sym v y, null,
      inner_zero_left, mul_zero, sub_zero]
  have low := gap x hx
  rw [act] at low
  rw [← eq]
  refine ⟨low, (le_div_iff₀ pos).mpr ?_⟩
  have cs := real_inner_le_norm x (A y)
  linarith only [mul_le_mul_of_nonneg_left low pos.le, mul_le_mul_of_nonneg_left cs pos.le,
    sq_nonneg (Δ * ‖x‖ - ‖A y‖)]

/-- A two-sided estimate using only the squared residual. Neither the exact
solve nor the trial solve has to be explicitly projected. -/
theorem reduced_solve_bounds {A : E →L[ℝ] E} {v w q : E} {Δ : ℝ}
    (sym : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) (unit : ‖v‖ = 1) (null : A v = 0)
    (pos : 0 < Δ) (gap : ∀ x, ⟪v, x⟫_ℝ = 0 → Δ * ‖x‖ ^ 2 ≤ ⟪x, A x⟫_ℝ)
    (solve : A w = q) (z : E) :
    trialEnergy q z (A z) ≤ ⟪q, w⟫_ℝ ∧
    ⟪q, w⟫_ℝ ≤ trialEnergy q z (A z) + ‖q - A z‖ ^ 2 / Δ := by
  have h := energy_bounds sym unit null pos gap (w - z)
  rw [← energy_defect sym solve, map_sub, solve] at h
  exact ⟨sub_nonneg.mp ((mul_nonneg pos.le (sq_nonneg _)).trans h.1),
    sub_le_iff_le_add'.mp h.2⟩

/-! ## Differentiation along a normalized branch -/

/-- Local assumptions on the branch. The eigenvalue's regularity follows
from the normalized eigenvector and the operator family. -/
structure EigenpairAt (M : ℝ → E →L[ℝ] E) (v : ℝ → E) (μ : ℝ → ℝ) (t : ℝ) : Prop where
  op : DifferentiableAt ℝ M t
  vec : DifferentiableAt ℝ v t
  sym : ∀ x y, ⟪M t x, y⟫_ℝ = ⟪x, M t y⟫_ℝ
  unit : ‖v t‖ = 1
  eigen : M t (v t) = μ t • v t

variable {M : ℝ → E →L[ℝ] E} {v : ℝ → E} {μ : ℝ → ℝ} {t : ℝ}

/-- The applied derivative projected perpendicular to a unit vector. -/
def forcing (D : E →L[ℝ] E) (x : E) : E := D x - ⟪x, D x⟫_ℝ • x

/-- Positive shift convention at a top eigenvalue. -/
def shift (a : ℝ) (T : E →L[ℝ] E) : E →L[ℝ] E := a • ContinuousLinearMap.id ℝ E - T

theorem shift_apply (a : ℝ) (T : E →L[ℝ] E) (x : E) : shift a T x = a • x - T x := rfl

private theorem shift_sym {T : E →L[ℝ] E} (a : ℝ)
    (sym : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) (x y : E) :
    ⟪shift a T x, y⟫_ℝ = ⟪x, shift a T y⟫_ℝ := by
  rw [shift_apply, shift_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, sym]

theorem tangent (h : ∀ᶠ s in 𝓝 t, EigenpairAt M v μ s) :
    ⟪v t, deriv v t⟫_ℝ = 0 := by
  have normEq : (fun s => ‖v s‖ ^ 2) =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    filter_upwards [h] with s hs using by simp [hs.unit]
  have d := h.self_of_nhds.vec.hasDerivAt.norm_sq
  have eq := d.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq normEq)
  linarith only [eq]

theorem eigenvalue_deriv (h : ∀ᶠ s in 𝓝 t, EigenpairAt M v μ s) :
    HasDerivAt μ ⟪v t, deriv M t (v t)⟫_ℝ t := by
  have ht := h.self_of_nhds
  have ray : μ =ᶠ[𝓝 t] (fun s => ⟪v s, M s (v s)⟫_ℝ) := by
    filter_upwards [h] with s hs
    rw [hs.eigen, real_inner_smul_right, real_inner_self_eq_norm_sq, hs.unit, one_pow,
      mul_one]
  have dv := ht.vec.hasDerivAt
  refine ((dv.inner ℝ (ht.op.hasDerivAt.clm_apply dv)).congr_of_eventuallyEq ray).congr_deriv ?_
  rw [inner_add_right, ← ht.sym (v t), ht.eigen, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm (v t) (deriv v t), tangent h]
  ring

/-- Differentiating the eigenpair supplies the exact solve, so no separate
assumption on the existence of a reduced inverse is needed. -/
theorem motion_solve (h : ∀ᶠ s in 𝓝 t, EigenpairAt M v μ s) :
    shift (μ t) (M t) (deriv v t) = forcing (deriv M t) (v t) := by
  have ht := h.self_of_nhds
  have dv := ht.vec.hasDerivAt
  have eq : (fun s => M s (v s)) =ᶠ[𝓝 t] (μ • v) := h.mono fun _ hs => hs.eigen
  have d := (ht.op.hasDerivAt.clm_apply dv).unique
    (((eigenvalue_deriv h).smul dv).congr_of_eventuallyEq eq)
  rw [shift_apply, forcing]
  exact sub_eq_sub_iff_add_eq_add.mpr d.symm

theorem deriv_sym (op : DifferentiableAt ℝ M t)
    (sym : ∀ᶠ s in 𝓝 t, ∀ x y, ⟪M s x, y⟫_ℝ = ⟪x, M s y⟫_ℝ) (x y : E) :
    ⟪deriv M t x, y⟫_ℝ = ⟪x, deriv M t y⟫_ℝ := by
  have heq : (fun s => ⟪M s x, y⟫_ℝ) =ᶠ[𝓝 t] fun s => ⟪x, M s y⟫_ℝ :=
    sym.mono fun _ hs => hs x y
  have d := op.hasDerivAt
  have dx := hasDerivAt_const t x
  have dy := hasDerivAt_const t y
  simpa using ((d.clm_apply dx).inner ℝ dy).unique
    ((dx.inner ℝ (d.clm_apply dy)).congr_of_eventuallyEq heq)

/-- The second derivative has the symmetry needed for directional
transfer of its quadratic form. -/
theorem second_sym (h : ∀ᶠ s in 𝓝 t, EigenpairAt M v μ s)
    (dd : DifferentiableAt ℝ (deriv M) t) (x y : E) :
    ⟪deriv (deriv M) t x, y⟫_ℝ = ⟪x, deriv (deriv M) t y⟫_ℝ := by
  refine deriv_sym dd ?_ x y
  filter_upwards [h.eventually_nhds] with s hs
  exact deriv_sym hs.self_of_nhds.op (hs.mono fun _ hr => hr.sym)

/-- The fixed-input term plus twice the energy of the moving direction.
Only the first derivative of the normalized eigenvector is needed. -/
theorem eigenvalue_second (h : ∀ᶠ s in 𝓝 t, EigenpairAt M v μ s)
    (dd : DifferentiableAt ℝ (deriv M) t) :
    HasDerivAt (deriv μ) (⟪v t, deriv (deriv M) t (v t)⟫_ℝ +
      2 * ⟪forcing (deriv M t) (v t), deriv v t⟫_ℝ) t := by
  have dμ : deriv μ =ᶠ[𝓝 t] (fun s => ⟪v s, deriv M s (v s)⟫_ℝ) :=
    h.eventually_nhds.mono fun _ hs => (eigenvalue_deriv hs).deriv
  have dv := h.self_of_nhds.vec.hasDerivAt
  refine ((dv.inner ℝ (dd.hasDerivAt.clm_apply dv)).congr_of_eventuallyEq dμ).congr_deriv ?_
  have sym := deriv_sym h.self_of_nhds.op (h.mono fun _ hs => hs.sym)
  rw [inner_add_right, ← sym (v t), real_inner_comm (deriv M t (v t)) (deriv v t),
    forcing, inner_sub_left, real_inner_smul_left, tangent h]
  ring

/-- The precise second derivative of log gain, including the favorable square.
Positivity is needed only at the evaluation point. -/
theorem log_second (h : ∀ᶠ s in 𝓝 t, EigenpairAt M v μ s)
    (dd : DifferentiableAt ℝ (deriv M) t) (pos : 0 < μ t) :
    HasDerivAt (deriv (fun s => Real.log (μ s) / 2))
      ((deriv (deriv μ) t / μ t - (deriv μ t / μ t) ^ 2) / 2) t := by
  have d := (eigenvalue_deriv h).differentiableAt.hasDerivAt
  have eq : deriv (fun s => Real.log (μ s) / 2) =ᶠ[𝓝 t] fun s => deriv μ s / μ s / 2 := by
    filter_upwards [h.eventually_nhds, d.continuousAt.eventually_ne pos.ne'] with s hs hne
    exact (((eigenvalue_deriv hs).differentiableAt.hasDerivAt.log hne).div_const 2).deriv
  have d₂ := (eigenvalue_second h dd).differentiableAt.hasDerivAt
  refine (((d₂.fun_div d pos.ne').div_const 2).congr_of_eventuallyEq eq).congr_deriv ?_
  field_simp

variable {Δ c : ℝ}

/-- Apply the variational enclosure to the motion of a normalized eigenvector. -/
theorem motion_bounds (h : ∀ᶠ s in 𝓝 t, EigenpairAt M v μ s) (dpos : 0 < Δ)
    (gap : ∀ x, ⟪v t, x⟫_ℝ = 0 → Δ * ‖x‖ ^ 2 ≤ ⟪x, shift (μ t) (M t) x⟫_ℝ)
    (z : E) :
    trialEnergy (forcing (deriv M t) (v t)) z (shift (μ t) (M t) z) ≤
      ⟪forcing (deriv M t) (v t), deriv v t⟫_ℝ ∧
    ⟪forcing (deriv M t) (v t), deriv v t⟫_ℝ ≤
      trialEnergy (forcing (deriv M t) (v t)) z (shift (μ t) (M t) z) +
        ‖forcing (deriv M t) (v t) - shift (μ t) (M t) z‖ ^ 2 / Δ := by
  have ht := h.self_of_nhds
  refine reduced_solve_bounds (shift_sym _ ht.sym) ht.unit ?_ dpos gap (motion_solve h) z
  rw [shift_apply, ht.eigen, sub_self]

/-- Motion of the optimizing direction can only increase the second variation. -/
theorem motion_nonneg (h : ∀ᶠ s in 𝓝 t, EigenpairAt M v μ s) (dpos : 0 < Δ)
    (gap : ∀ x, ⟪v t, x⟫_ℝ = 0 → Δ * ‖x‖ ^ 2 ≤ ⟪x, shift (μ t) (M t) x⟫_ℝ) :
    0 ≤ ⟪forcing (deriv M t) (v t), deriv v t⟫_ℝ := by
  simpa [trialEnergy] using (motion_bounds h dpos gap 0).1

/-- Strict log curvature test. For a positive margin, an upper bound on the
eigenvalue may replace it in the first term of the test. -/
theorem log_curvature_lt (h : ∀ᶠ s in 𝓝 t, EigenpairAt M v μ s)
    (dd : DifferentiableAt ℝ (deriv M) t) (pos : 0 < μ t) (dpos : 0 < Δ)
    (gap : ∀ x, ⟪v t, x⟫_ℝ = 0 → Δ * ‖x‖ ^ 2 ≤ ⟪x, shift (μ t) (M t) x⟫_ℝ)
    (z : E)
    (test : 2 * c * μ t + ⟪v t, deriv (deriv M) t (v t)⟫_ℝ +
        2 * trialEnergy (forcing (deriv M t) (v t)) z (shift (μ t) (M t) z) +
        2 * ‖forcing (deriv M t) (v t) - shift (μ t) (M t) z‖ ^ 2 / Δ < 0) :
    deriv (deriv (fun s => Real.log (μ s) / 2)) t < -c := by
  have upper := (motion_bounds h dpos gap z).2
  have neg : deriv (deriv μ) t / μ t < -2 * c := by
    rw [div_lt_iff₀ pos, (eigenvalue_second h dd).deriv]
    rw [mul_div_assoc] at test
    linarith only [upper, test]
  rw [(log_second h dd pos).deriv]
  linarith only [neg, sq_nonneg (deriv μ t / μ t)]

/-- Scalar certificate interface. The fixed-input drop pays for the desired
log curvature, twice the trial energy, and twice the squared residual over
the gap. Each analytic bound can be checked separately. -/
theorem log_curvature_lt_of_bounds {drop charge energy residual : ℝ}
    (h : ∀ᶠ s in 𝓝 t, EigenpairAt M v μ s)
    (dd : DifferentiableAt ℝ (deriv M) t) (pos : 0 < μ t) (dpos : 0 < Δ)
    (gap : ∀ x, ⟪v t, x⟫_ℝ = 0 → Δ * ‖x‖ ^ 2 ≤ ⟪x, shift (μ t) (M t) x⟫_ℝ)
    (z : E) (fixed : ⟪v t, deriv (deriv M) t (v t)⟫_ℝ ≤ -drop)
    (target : 2 * c * μ t ≤ charge)
    (trial : trialEnergy (forcing (deriv M t) (v t)) z (shift (μ t) (M t) z) ≤ energy)
    (err : ‖forcing (deriv M t) (v t) - shift (μ t) (M t) z‖ ≤ residual)
    (budget : 2 * residual ^ 2 < Δ * (drop - (charge + 2 * energy))) :
    deriv (deriv (fun s => Real.log (μ s) / 2)) t < -c := by
  apply log_curvature_lt h dd pos dpos gap z
  have cost : 2 * ‖forcing (deriv M t) (v t) - shift (μ t) (M t) z‖ ^ 2 / Δ <
      drop - (charge + 2 * energy) := by
    rw [div_lt_iff₀ dpos, mul_comm _ Δ]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) err 2) (by norm_num)) budget
  linarith only [cost, fixed, target, trial]

/-! ## Transfer of approximate actions -/

/-- Normwise transfer of the two trial quantities. The approximations are
the forcing, the eigenvalue, and the single action on the trial solve. -/
theorem trial_bounds_of_approx {T : E →L[ℝ] E} {q q₀ z y : E} {a a₀ εq εa εy : ℝ}
    (rhs : ‖q - q₀‖ ≤ εq) (eig : |a - a₀| ≤ εa) (op : ‖T z - y‖ ≤ εy) :
    |trialEnergy q z (shift a T z) - trialEnergy q₀ z (a₀ • z - y)| ≤
        2 * εq * ‖z‖ + εa * ‖z‖ ^ 2 + ‖z‖ * εy ∧
    ‖q - shift a T z‖ ≤ ‖q₀ - (a₀ • z - y)‖ + εq + εa * ‖z‖ + εy := by
  have act : ‖shift a T z - (a₀ • z - y)‖ ≤ εa * ‖z‖ + εy := by
    rw [shift_apply, sub_sub_sub_comm, ← sub_smul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ op)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right eig (norm_nonneg _)
  constructor
  · have hq := (abs_real_inner_le_norm (q - q₀) z).trans
      (mul_le_mul_of_nonneg_right rhs (norm_nonneg _))
    have ha := (abs_real_inner_le_norm z (shift a T z - (a₀ • z - y))).trans
      (mul_le_mul_of_nonneg_left act (norm_nonneg _))
    rw [inner_sub_left, abs_le] at hq
    rw [inner_sub_right, abs_le] at ha
    unfold trialEnergy
    rw [abs_le]
    constructor <;> linarith only [hq.1, hq.2, ha.1, ha.2]
  · have triangle := norm_sub_le (q - q₀) (shift a T z - (a₀ • z - y))
    rw [sub_sub_sub_comm] at triangle
    linarith only [triangle, rhs, act,
      norm_sub_norm_le (q - shift a T z) (q₀ - (a₀ • z - y))]

/-- Convert a sine bound to a distance bound after aligning the sign.
The scalar check avoids taking square roots of enclosures. -/
theorem direction_error {x u : E} {s ε : ℝ} (hx : ‖x‖ = 1) (hu : ‖u‖ = 1)
    (sign : 0 ≤ ⟪u, x⟫_ℝ) (angle : 1 - ⟪u, x⟫_ℝ ^ 2 ≤ s ^ 2)
    (hε : 0 ≤ ε) (budget : (1 - ε ^ 2 / 2) ^ 2 ≤ 1 - s ^ 2) :
    ‖x - u‖ ≤ ε := by
  have aligned : 1 - ε ^ 2 / 2 ≤ ⟪u, x⟫_ℝ :=
    le_of_sq_le_sq (budget.trans (by linarith only [angle])) sign
  apply le_of_sq_le_sq _ hε
  rw [norm_sub_sq_real, real_inner_comm u x, hx, hu]
  linarith only [aligned]

/-- A directional estimate for the fixed-input term, using the operator
norm only on the quadratic remainder. -/
theorem rayleigh_error {T : E →L[ℝ] E} {x u : E} {ε : ℝ}
    (sym : ∀ a b, ⟪T a, b⟫_ℝ = ⟪a, T b⟫_ℝ) (near : ‖x - u‖ ≤ ε) :
    |⟪x, T x⟫_ℝ - ⟪u, T u⟫_ℝ| ≤ 2 * ε * ‖T u‖ + ‖T‖ * ε ^ 2 := by
  have cross := (abs_real_inner_le_norm (x - u) (T u)).trans
    (mul_le_mul_of_nonneg_right near (norm_nonneg _))
  have rem := (abs_real_inner_le_norm (x - u) (T (x - u))).trans
    (mul_le_mul near ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left near (norm_nonneg _)))
      (norm_nonneg _) ((norm_nonneg _).trans near))
  rw [inner_sub_left, abs_le] at cross
  rw [map_sub, inner_sub_right, inner_sub_left, inner_sub_left,
    ← sym u x, real_inner_comm x (T u), abs_le] at rem
  rw [abs_le]
  constructor <;> linarith only [cross.1, cross.2, rem.1, rem.2]

private theorem perpendicular_sq {u : E} (hu : ‖u‖ = 1) (x : E) :
    ‖x - ⟪u, x⟫_ℝ • u‖ ^ 2 = ‖x‖ ^ 2 - ⟪u, x⟫_ℝ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm u x, norm_smul,
    Real.norm_eq_abs, hu, mul_one, sq_abs]
  ring

/-- Convert the cap on a complementary subspace to the shifted gap
used by the reduced solve. -/
theorem gap_of_cap {T : E →L[ℝ] E} {x : E} {a b : ℝ}
    (cap : ∀ y, ⟪x, y⟫_ℝ = 0 → ⟪y, T y⟫_ℝ ≤ b * ‖y‖ ^ 2) (y : E) (hy : ⟪x, y⟫_ℝ = 0) :
    (a - b) * ‖y‖ ^ 2 ≤ ⟪y, shift a T y⟫_ℝ := by
  rw [shift_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  linarith only [cap y hy]

/-- Temple's upper bound and the angle estimate for a new unit trial
vector. The cap is on the complement of the true eigenvector x. -/
theorem rayleigh_enclosure {T : E →L[ℝ] E} {x u : E} {m a b : ℝ}
    (sym : ∀ y z, ⟪T y, z⟫_ℝ = ⟪y, T z⟫_ℝ)
    (hx : ‖x‖ = 1) (eigen : T x = m • x) (top : b < m)
    (cap : ∀ y, ⟪x, y⟫_ℝ = 0 → ⟪y, T y⟫_ℝ ≤ b * ‖y‖ ^ 2)
    (hu : ‖u‖ = 1) (ray : ⟪u, T u⟫_ℝ = a) (sep : b < a) :
    a ≤ m ∧ m ≤ a + ‖T u - a • u‖ ^ 2 / (a - b) ∧
    1 - ⟪u, x⟫_ℝ ^ 2 ≤ (‖T u - a • u‖ / (a - b)) ^ 2 := by
  have null : shift m T x = 0 := by rw [shift_apply, eigen, sub_self]
  obtain ⟨lo, hi⟩ := energy_bounds (shift_sym m sym) hx null (sub_pos.mpr top) (gap_of_cap cap) u
  have eq : ⟪u, shift m T u⟫_ℝ = m - a := by
    rw [shift_apply, inner_sub_right, real_inner_smul_right, ray,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  have sn := sq_nonneg ‖u - ⟪x, u⟫_ℝ • x‖
  rw [perpendicular_sq hx, hu, real_inner_comm u x] at sn
  rw [perpendicular_sq hx, hu, real_inner_comm u x, eq] at lo
  have lower : a ≤ m := sub_nonneg.mp
    ((mul_nonneg (sub_pos.mpr top).le sn).trans lo)
  have id : ‖shift m T u‖ ^ 2 = ‖T u - a • u‖ ^ 2 + (m - a) ^ 2 := by
    rw [shift_apply, norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm u (T u), ray, norm_smul, norm_smul,
      hu, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  rw [le_div_iff₀ (sub_pos.mpr top), eq, id] at hi
  have upper : (m - a) * (a - b) ≤ ‖T u - a • u‖ ^ 2 := by linarith only [hi]
  refine ⟨lower, sub_le_iff_le_add'.mp ((le_div_iff₀ (sub_pos.mpr sep)).mpr upper), ?_⟩
  rw [div_pow, le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr sep))]
  have lb := (mul_le_mul_of_nonneg_right (sub_le_sub lower (le_refl b)) sn).trans lo
  linarith only [upper, mul_le_mul_of_nonneg_right lb (sub_pos.mpr sep).le]

/-- Control the difference of two rank-one projections by the sine of the
angle. Cauchy–Schwarz is applied to the components perpendicular to u. -/
theorem projection_error {x u : E} {s : ℝ} (hx : ‖x‖ = 1) (hu : ‖u‖ = 1)
    (hs : 0 ≤ s) (angle : 1 - ⟪u, x⟫_ℝ ^ 2 ≤ s ^ 2) (y : E) :
    ‖⟪x, y⟫_ℝ • x - ⟪u, y⟫_ℝ • u‖ ≤ s * ‖y‖ := by
  have cs := pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm (x - ⟪u, x⟫_ℝ • u) (y - ⟪u, y⟫_ℝ • u)) 2
  rw [sq_abs, mul_pow, perpendicular_sq hu, perpendicular_sq hu] at cs
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm u x, hu, hx] at cs
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hs (norm_nonneg _))).mp
  rw [norm_sub_sq_real, mul_pow]
  simp only [real_inner_smul_left, real_inner_smul_right, real_inner_comm u x, norm_smul,
    hx, hu, Real.norm_eq_abs, mul_one, sq_abs]
  linarith only [cs, mul_le_mul_of_nonneg_right angle (sq_nonneg ‖y‖)]

/-- Transfer the projected forcing to a unit trial vector with a certified
angle. Only its chosen action pays for the change of projection. -/
theorem forcing_error (D : E →L[ℝ] E) {x u : E} {s ε : ℝ}
    (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) (near : ‖x - u‖ ≤ ε)
    (hs : 0 ≤ s) (angle : 1 - ⟪u, x⟫_ℝ ^ 2 ≤ s ^ 2) :
    ‖forcing D x - forcing D u‖ ≤ ‖D‖ * ε + s * ‖D u‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (D u - ⟪x, D u⟫_ℝ • x) _).trans
    (add_le_add ?_ ?_)
  · rw [forcing, sub_sub_sub_comm, ← sub_smul, ← inner_sub_right, ← map_sub]
    refine le_trans ?_ ((D.le_opNorm (x - u)).trans
      (mul_le_mul_of_nonneg_left near (norm_nonneg _)))
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [perpendicular_sq hx]
    exact sub_le_self _ (sq_nonneg _)
  · rw [forcing, sub_sub_sub_cancel_left, norm_sub_rev]
    exact projection_error hx hu hs angle (D u)

end
end Navier.Analysis.ReducedCurvature

/-- info: 'Navier.Analysis.ReducedCurvature.energy_defect' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.ReducedCurvature.energy_defect

/-- info: 'Navier.Analysis.ReducedCurvature.reduced_solve_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.ReducedCurvature.reduced_solve_bounds

/-- info: 'Navier.Analysis.ReducedCurvature.shift_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.ReducedCurvature.shift_apply

/-- info: 'Navier.Analysis.ReducedCurvature.tangent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.ReducedCurvature.tangent

/-- info: 'Navier.Analysis.ReducedCurvature.eigenvalue_deriv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.ReducedCurvature.eigenvalue_deriv

/-- info: 'Navier.Analysis.ReducedCurvature.motion_solve' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.ReducedCurvature.motion_solve

/-- info: 'Navier.Analysis.ReducedCurvature.deriv_sym' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.ReducedCurvature.deriv_sym

/-- info: 'Navier.Analysis.ReducedCurvature.second_sym' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.ReducedCurvature.second_sym

/-- info: 'Navier.Analysis.ReducedCurvature.eigenvalue_second' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.ReducedCurvature.eigenvalue_second

/-- info: 'Navier.Analysis.ReducedCurvature.log_second' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.ReducedCurvature.log_second

/-- info: 'Navier.Analysis.ReducedCurvature.motion_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.ReducedCurvature.motion_bounds

/-- info: 'Navier.Analysis.ReducedCurvature.motion_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.ReducedCurvature.motion_nonneg

/-- info: 'Navier.Analysis.ReducedCurvature.log_curvature_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.ReducedCurvature.log_curvature_lt

/-- info: 'Navier.Analysis.ReducedCurvature.log_curvature_lt_of_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.ReducedCurvature.log_curvature_lt_of_bounds

/-- info: 'Navier.Analysis.ReducedCurvature.trial_bounds_of_approx' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.ReducedCurvature.trial_bounds_of_approx

/-- info: 'Navier.Analysis.ReducedCurvature.direction_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.ReducedCurvature.direction_error

/-- info: 'Navier.Analysis.ReducedCurvature.rayleigh_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.ReducedCurvature.rayleigh_error

/-- info: 'Navier.Analysis.ReducedCurvature.gap_of_cap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.ReducedCurvature.gap_of_cap

/-- info: 'Navier.Analysis.ReducedCurvature.rayleigh_enclosure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.ReducedCurvature.rayleigh_enclosure

/-- info: 'Navier.Analysis.ReducedCurvature.projection_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.ReducedCurvature.projection_error

/-- info: 'Navier.Analysis.ReducedCurvature.forcing_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.ReducedCurvature.forcing_error
