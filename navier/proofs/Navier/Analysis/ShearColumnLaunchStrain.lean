import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two-dimensional commutator in the negative energy test

G is the gradient of the midpoint, D the gradient of the inverse
Laplacian of the velocity difference. Rows index components.
The two integrations by parts and the scalar interpolation theorem
are analytic inputs. All spatial integrals use the same measure.
-/

namespace Navier.Shear.Nonlinear.Column.LaunchTail.Strain

open MeasureTheory Real
open scoped Matrix InnerProductSpace

set_option autoImplicit false
noncomputable section

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
abbrev Index := Fin 2 × Fin 2

def TraceFree (D : Mat) := D 1 1 = -D 0 0

def pair (G D : Mat) := ∑ i : Index, G i.1 i.2 * D i.1 i.2
def mass (D : Mat) := ∑ i : Index, D i.1 i.2 ^ 2
def comm (D : Mat) := D * Dᵀ - Dᵀ * D

/-- Convection on the left of the difference equation after spatial
integration by parts. Midpoint transport contributes the first term. -/
def convection (G D : Mat) := -pair G (Dᵀ * D) + pair G (D * Dᵀ - D * D)

variable {G D : Mat}

/-- The discarded square is isotropic. Only symmetric strain survives. -/
theorem cancellation (hg : TraceFree G) (hd : TraceFree D) :
    convection G D = pair (G + Gᵀ) (comm D) / 2 := by
  unfold TraceFree at hg hd
  simp only [convection, pair, comm, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.transpose_apply, hd, hg]
  ring

theorem comm_identity (hd : TraceFree D) :
    2 * mass D ^ 2 - mass (comm D) = 8 * (D 0 0 ^ 2 + D 0 1 * D 1 0) ^ 2 := by
  unfold TraceFree at hd
  simp only [mass, comm, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.transpose_apply, hd]
  ring

theorem comm_bound (hd : TraceFree D) : mass (comm D) ≤ 2 * mass D ^ 2 := by
  linarith only [comm_identity hd, sq_nonneg (D 0 0 ^ 2 + D 0 1 * D 1 0)]

/-- A single shear saturates the squared factor two. For a symmetric
trace-free midpoint gradient the factor cannot be dropped pointwise.
The extra contraction of G with its transpose vanishes only on integration. -/
theorem shear_witness :
    ∃ G D : Mat, TraceFree G ∧ TraceFree D ∧ mass D = 1 ∧ mass (comm D) = 2 ∧
      convection G D ^ 2 > mass G * mass D ^ 2 := by
  refine ⟨!![1, 0; 0, -1], !![0, 1; 0, 0], ?_⟩
  simp only [TraceFree, mass, comm, convection, pair, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply]
  norm_num

/-- Scaled Cauchy inequality before integrating. The term pair G Gᵀ
is the periodic null integral from incompressibility. -/
theorem pointwise (hg : TraceFree G) (hd : TraceFree D) (t : ℝ) :
    2*t*convection G D ≤ (mass G + pair G Gᵀ)*(t*t) + mass D ^ 2 := by
  rw [cancellation hg hd]
  have c := comm_bound hd
  have p : 0 ≤ mass (t • (G + Gᵀ) - comm D) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [mass, pair, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.sub_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply,
    smul_eq_mul] at p c ⊢
  linarith only [p, c]

/-- Scalar interpolation constant for half the normalized torus measure. -/
def κ : ℝ := 3 * π ^ 3 / 4

theorem κ_pos : 0 < κ := by unfold κ; positivity

theorem normalization : 8 * π ^ 2 * (3 * π / 32) = κ := by unfold κ; ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem l2_sq {u : Lp ℝ 2 μ} {f : Ω → ℝ} (h : ⇑u =ᵐ[μ] f) :
    ‖u‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- Lift scalar interpolation to finitely many components without
paying their count. Each f i is a squared component, X and Y are
its original component's squared L² and gradient norms. -/
theorem interpolate {ι : Type*} [Fintype ι] {f : ι → Ω → ℝ} {X Y : ι → ℝ}
    (hx : ∀ i, 0 ≤ X i) (hy : ∀ i, 0 ≤ Y i) (hf : ∀ i, MemLp (f i) 2 μ)
    (scalar : ∀ i, (∫ x, f i x ^ 2 ∂μ) ≤ κ * X i * Y i) :
    (∫ x, (∑ i, f i x) ^ 2 ∂μ) ≤ κ * (∑ i, X i) * ∑ i, Y i := by
  let u := fun i => (hf i).toLp (f i)
  have bound (i : ι) : ‖u i‖ ≤ √(κ * X i) * √(Y i) := by
    rw [← sqrt_mul (mul_nonneg κ_pos.le (hx i))]
    apply le_sqrt_of_sq_le
    rw [l2_sq (hf i).coeFn_toLp]
    exact scalar i
  have agree : ⇑(∑ i, u i) =ᵐ[μ] fun x => ∑ i, f i x := by
    refine (Lp.coeFn_fun_finsetSum _ u).trans ?_
    have all := ae_all_iff.mpr (fun i => (hf i).coeFn_toLp)
    filter_upwards [all] with x h
    exact Finset.sum_congr rfl fun i _ => h i
  rw [← l2_sq agree, ← le_sqrt (by positivity) (by
    exact mul_nonneg (mul_nonneg κ_pos.le (Finset.sum_nonneg fun i _ => hx i))
      (Finset.sum_nonneg fun i _ => hy i))]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => bound i).trans ?_)
  rw [sqrt_mul (mul_nonneg κ_pos.le (Finset.sum_nonneg fun i _ => hx i)), Finset.mul_sum]
  exact sum_sqrt_mul_sqrt_le _ (fun i => mul_nonneg κ_pos.le (hx i)) hy

/-- Analytic data at one time. X i and Y i are the squared L² norms
of the entry D i and of its gradient. For D = ∇(−Δ)⁻¹e their sums
are the squared negative norm and energy of e, respectively.
Periodic integration by parts supplies the null integral. -/
structure Slice (μ : Measure Ω) where
  G : Ω → Mat
  D : Ω → Mat
  X : Index → ℝ
  Y : Index → ℝ
  div : ∀ᵐ x ∂μ, TraceFree (G x) ∧ TraceFree (D x)
  grad : Integrable (fun x => mass (G x)) μ
  cross : Integrable (fun x => pair (G x) (G x)ᵀ) μ
  periodic : (∫ x, pair (G x) (G x)ᵀ ∂μ) = 0
  transport : Integrable (fun x => convection (G x) (D x)) μ
  x_pos : ∀ i, 0 ≤ X i
  y_pos : ∀ i, 0 ≤ Y i
  fourth : ∀ i : Index, MemLp (fun x => D x i.1 i.2 ^ 2) 2 μ
  scalar : ∀ i : Index, (∫ x, (D x i.1 i.2 ^ 2) ^ 2 ∂μ) ≤ κ * X i * Y i

namespace Slice

variable (s : Slice μ)

def energy := ∑ i, s.X i
def diss := ∑ i, s.Y i
def rate := ∫ x, mass (s.G x) ∂μ
def work := ∫ x, convection (s.G x) (s.D x) ∂μ

theorem rate_nonneg : 0 ≤ s.rate :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Integrate the scaled pointwise bound and optimize by discriminant.
This also treats a vanishing gradient and a vanishing difference. -/
theorem work_sq : s.work ^ 2 ≤ κ * s.rate * s.energy * s.diss := by
  have moment := interpolate s.x_pos s.y_pos s.fourth s.scalar
  have int : Integrable (fun x => mass (s.D x) ^ 2) μ :=
    (memLp_finsetSum Finset.univ (fun i _ => s.fourth i)).integrable_sq
  have quad (t : ℝ) :
      0 ≤ s.rate * (t*t) + (-2*s.work) * t + κ * s.energy * s.diss := by
    have h := integral_mono_ae (s.transport.const_mul (2*t))
      (((s.grad.add s.cross).mul_const (t*t)).add int)
      (s.div.mono fun _ ⟨hg,hd⟩ => pointwise hg hd t)
    rw [integral_const_mul, integral_add' ((s.grad.add s.cross).mul_const (t*t)) int,
      integral_mul_const, integral_add' s.grad s.cross, s.periodic] at h
    change (∫ x, mass (s.D x) ^ 2 ∂μ) ≤ κ * s.energy * s.diss at moment
    unfold rate work
    linarith only [h, moment]
  have h := discrim_le_zero quad
  unfold discrim at h
  linarith only [h]

end Slice

/-- Retain 2 − θ copies of the dissipation. No division by the
dissipation is needed when the two velocities coincide. -/
theorem young {θ e X Y a w : ℝ} (hθ : 0 < θ) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (ha : 0 ≤ a) (test : e/2 + Y ≤ -w) (work : w ^ 2 ≤ κ * a * X * Y) :
    e + (2-θ)*Y ≤ (κ/θ * a) * X := by
  have hp := κ_pos
  have cross : -2*w ≤ θ*Y + κ/θ * a * X := by
    rcases hy.eq_or_lt with zero | pos
    · rw [← zero, mul_zero] at work
      have hw := sq_eq_zero_iff.mp (le_antisymm work (sq_nonneg _))
      rw [hw, mul_zero]
      positivity
    apply le_of_mul_le_mul_right _ (mul_pos hθ pos)
    have cancel : κ/θ * θ = κ := div_mul_cancel₀ _ hθ.ne'
    linarith only [work, sq_nonneg (θ*Y + w), congrArg (fun b => b*a*X*Y) cancel]
  linarith only [cross, test]

theorem Slice.differential (s : Slice μ) {θ e : ℝ} (hθ : 0 < θ)
    (test : e/2 + s.diss ≤ -s.work) :
    e + (2-θ)*s.diss ≤ (κ/θ * s.rate) * s.energy :=
  young hθ (Finset.sum_nonneg fun i _ => s.x_pos i)
    (Finset.sum_nonneg fun i _ => s.y_pos i) s.rate_nonneg test s.work_sq

end
end Navier.Shear.Nonlinear.Column.LaunchTail.Strain

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Strain.cancellation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Strain.cancellation

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Strain.comm_identity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Strain.comm_identity

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Strain.comm_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Strain.comm_bound

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Strain.shear_witness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Strain.shear_witness

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Strain.pointwise' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Strain.pointwise

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Strain.normalization' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Strain.normalization

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Strain.interpolate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Strain.interpolate

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Strain.Slice.work_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Strain.Slice.work_sq

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Strain.young' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Strain.young

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Strain.Slice.differential' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Strain.Slice.differential
