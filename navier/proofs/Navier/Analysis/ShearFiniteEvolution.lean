import Navier.Analysis.ShearEvolution
import Navier.Analysis.ShearFiniteTest
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.ContinuousMap.Compact

/-!
# A nonlinear finite-dimensional realization of the mild evolution

For zero linear drift, both Duhamel operators integrate the Riesz vectors
of the actual ordered forms. The backward primitive starts at T and uses
the negative adjoint rate. The trajectory norm is the supremum on [0,T].
-/

namespace Navier.Shear.Nonlinear

open MeasureTheory Set
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T : ℝ}

namespace FiniteEvolution

abbrev Path (T : ℝ) (H : Type*) [TopologicalSpace H] := C(Icc (0 : ℝ) T, H)

def eval (hT : 0 ≤ T) (s : ℝ) : Path T H →ₗ[ℝ] H :=
  (ContinuousMap.evalCLM ℝ (projIcc 0 T hT s)).toLinearMap

private theorem eval_cont (hT : 0 ≤ T) (x : Path T H) : Continuous fun s => eval hT s x :=
  x.continuous.comp continuous_projIcc

private theorem eval_le (hT : 0 ≤ T) (s : ℝ) (x : Path T H) : ‖eval hT s x‖ ≤ ‖x‖ :=
  x.norm_coe_le_norm _

private def free (hT : 0 ≤ T) : Path T H →ₗ[ℝ] Path T H where
  toFun x := ContinuousMap.const _ (eval hT 0 x)
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

private theorem free_le (hT : 0 ≤ T) (x : Path T H) : ‖free hT x‖ ≤ ‖x‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ => eval_le hT 0 x

def seed (hT : 0 ≤ T) (p : H) (hp : 7/5 ≤ ‖p‖) (hp' : ‖p‖ ≤ 12) :
    Propagation (Path T H) H where
  trace := eval hT 0
  free := free hT
  p := ContinuousMap.const _ p
  trace_le := eval_le hT 0
  initial _ := rfl
  free_le x := (free_le hT x).trans (by linarith [norm_nonneg x])
  size := (ContinuousMap.norm_le _ (by norm_num)).mpr fun _ => hp'
  seed := (ContinuousMap.norm_le _ (by norm_num)).mpr fun _ => hp'.trans (by norm_num)
  energy := hp

abbrev Force (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :=
  H →ₗ[ℝ] H →ₗ[ℝ] H →ₗ[ℝ] ℝ

def ForceBound (F : Force H) (k : ℝ) : Prop :=
  ∀ x y z, |F x y z| ≤ k * ‖x‖ * ‖y‖ * ‖z‖

variable [FiniteDimensional ℝ H] {F : Force H} {k : ℝ}

private def riesz : (H →ₗ[ℝ] ℝ) →ₗ[ℝ] H := by
  letI := FiniteDimensional.complete ℝ H
  exact (InnerProductSpace.toDual ℝ H).symm.toLinearEquiv.toLinearMap.comp
    LinearMap.toContinuousLinearMap.toLinearMap

private theorem riesz_apply (f : H →ₗ[ℝ] ℝ) (x : H) : ⟪x, riesz f⟫_ℝ = f x := by
  letI := FiniteDimensional.complete ℝ H
  rw [real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply (y := LinearMap.toContinuousLinearMap f)

private def force (F : Force H) : H →ₗ[ℝ] H →ₗ[ℝ] H :=
  LinearMap.mk₂ ℝ (fun x y => riesz (F x y))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

private theorem force_le (hk : 0 ≤ k) (hb : ForceBound F k) (x y : H) :
    ‖force F x y‖ ≤ k * ‖x‖ * ‖y‖ := by
  letI := FiniteDimensional.complete ℝ H
  change ‖(InnerProductSpace.toDual ℝ H).symm (LinearMap.toContinuousLinearMap (F x y))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (hb x y)

private theorem rate_continuous (hT : 0 ≤ T) (hk : 0 ≤ k) (hb : ForceBound F k)
    (x y : Path T H) :
    Continuous fun s => force F (eval hT s x) (eval hT s y) := by
  let f := (force F).mkContinuous₂ k (force_le hk hb)
  exact (f.continuous.comp (eval_cont hT x)).clm_apply (eval_cont hT y)

private def rate (hT : 0 ≤ T) (hk : 0 ≤ k) (hb : ForceBound F k) :
    Path T H →ₗ[ℝ] Path T H →ₗ[ℝ] C(ℝ, H) :=
  LinearMap.mk₂ ℝ (fun x y => ⟨fun s => force F (eval hT s x) (eval hT s y),
    rate_continuous hT hk hb x y⟩)
    (by intros; ext; simp) (by intros; ext; simp)
    (by intros; ext; simp) (by intros; ext; simp)

private def primitive (a : ℝ) : C(ℝ, H) →ₗ[ℝ] Path T H where
  toFun f := ⟨fun t => ∫ s in a..(t : ℝ), f s,
    (intervalIntegral.continuous_primitive f.continuous.intervalIntegrable a).comp
      continuous_subtype_val⟩
  map_add' f g := by
    ext t
    exact intervalIntegral.integral_add (f.continuous.intervalIntegrable _ _)
      (g.continuous.intervalIntegrable _ _)
  map_smul' c f := by
    ext t
    exact intervalIntegral.integral_smul c f

def duhamel (hT : 0 ≤ T) (a : ℝ) (hk : 0 ≤ k) (hb : ForceBound F k) :
    Path T H →ₗ[ℝ] Path T H →ₗ[ℝ] Path T H :=
  LinearMap.mk₂ ℝ (fun x y => primitive a (rate hT hk hb x y))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

omit [FiniteDimensional ℝ H] in
private theorem eval_primitive (hT : 0 ≤ T) (a : ℝ) (f : C(ℝ, H)) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    eval hT t (primitive a f) = ∫ s in a..t, f s := by
  change (primitive a f : Path T H) (projIcc 0 T hT t) = _
  rw [projIcc_of_mem hT ht]
  rfl

variable {a : ℝ} {hT : 0 ≤ T} {hk : 0 ≤ k} {hb : ForceBound F k}

private theorem duhamel_zero (ha : a ∈ Icc 0 T) (x y : Path T H) :
    eval hT a (duhamel hT a hk hb x y) = 0 := by
  rw [duhamel, LinearMap.mk₂_apply, eval_primitive hT a _ ha, intervalIntegral.integral_same]

private theorem duhamel_le (ha : a ∈ Icc 0 T) (x y : Path T H) :
    ‖duhamel hT a hk hb x y‖ ≤ k * (∫ s in (0 : ℝ)..T, smoothing s) * ‖x‖ * ‖y‖ := by
  rw [smoothing_integral_eq]
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  change ‖∫ s in a..(t : ℝ), force F (eval hT s x) (eval hT s y)‖ ≤ _
  have len : |(t : ℝ) - a| ≤ 27 * (T + Real.sqrt T) := by
    rw [abs_le]
    constructor <;> linarith [ha.1, ha.2, t.property.1, t.property.2, Real.sqrt_nonneg T]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := k * ‖x‖ * ‖y‖) ?_).trans ?_
  · intro s _
    refine (force_le hk hb _ _).trans ?_
    gcongr <;> apply eval_le
  · linarith only [mul_le_mul_of_nonneg_left len (show 0 ≤ k * ‖x‖ * ‖y‖ by positivity)]

/-- The derivative is continuous against each fixed vector. Only the slab
is used for the fundamental theorem, since evaluation clamps its time. -/
def graph (hT : 0 ≤ T) : Submodule ℝ (Path T H × (ℝ → H →ₗ[ℝ] ℝ)) where
  carrier := {q | ∀ z : H, Continuous (fun s => q.2 s z) ∧ ∀ t ∈ Icc 0 T,
    ⟪z, eval hT t q.1⟫_ℝ = ⟪z, eval hT 0 q.1⟫_ℝ + ∫ s in (0 : ℝ)..t, q.2 s z}
  zero_mem' := by simp; exact continuous_const
  add_mem' := by
    intro x y hx hy z
    obtain ⟨cx, ex⟩ := hx z
    obtain ⟨cy, ey⟩ := hy z
    refine ⟨cx.add cy, fun t ht => ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, LinearMap.add_apply, map_add,
      inner_add_right, ex t ht, ey t ht, intervalIntegral.integral_add
        (cx.intervalIntegrable 0 t) (cy.intervalIntegrable 0 t)]
    ring
  smul_mem' := by
    intro c x hx z
    obtain ⟨cx, ex⟩ := hx z
    refine ⟨(continuous_const (y := c)).smul cx, fun t ht => ?_⟩
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, LinearMap.smul_apply,
      map_smul, real_inner_smul_right, ex t ht, smul_eq_mul]
    rw [intervalIntegral.integral_const_mul]
    ring

omit [FiniteDimensional ℝ H] in
private theorem constant_mem (hT : 0 ≤ T) (p : H) :
    (ContinuousMap.const _ p, 0) ∈ graph hT := by
  intro z
  refine ⟨continuous_const, fun t _ => ?_⟩
  simp only [Pi.zero_apply, LinearMap.zero_apply, intervalIntegral.integral_zero, add_zero]
  rfl

theorem duhamel_mem (x y : Path T H) :
    (duhamel hT a hk hb x y, fun s => F (eval hT s x) (eval hT s y)) ∈ graph hT := by
  letI := FiniteDimensional.complete ℝ H
  intro z
  let f := rate hT hk hb x y
  have eq (s : ℝ) : innerSL ℝ z (f s) = F (eval hT s x) (eval hT s y) z :=
    riesz_apply _ _
  refine ⟨?_, fun t ht => ?_⟩
  · simp only [← eq]
    exact (innerSL ℝ z).continuous.comp f.continuous
  · change ⟪z, eval hT t (primitive a f)⟫_ℝ =
      ⟪z, eval hT 0 (primitive a f)⟫_ℝ + ∫ s in (0 : ℝ)..t, F (eval hT s x) (eval hT s y) z
    rw [eval_primitive hT a f ht, eval_primitive hT a f (left_mem_Icc.mpr hT),
      ← intervalIntegral.integral_add_adjacent_intervals (f.continuous.intervalIntegrable a 0)
        (f.continuous.intervalIntegrable 0 t), inner_add_right]
    simp only [← eq, (innerSL ℝ z).intervalIntegral_comp_comm (f.continuous.intervalIntegrable 0 t)]
    rfl

variable (P : EnergyForms H H)

def backward : Force H :=
  LinearMap.mk₂ ℝ (fun x y => P.adjoint x y - P.adjoint 0 y)
    (by intros; ext; simp [EnergyForms.adjoint]; ring)
    (by intros; ext; simp [EnergyForms.adjoint]; ring)
    (by intros; ext; simp [EnergyForms.adjoint]; ring)
    (by intros; ext; simp [EnergyForms.adjoint]; ring)

omit [FiniteDimensional ℝ H] in
theorem backward_bound (b : ForceBound P.B 1) : ForceBound (backward P) 2 := by
  intro x y z
  have e : backward P x y z = -(P.B x z y + P.B z x y) := by
    simp [backward, EnergyForms.adjoint]
    ring
  rw [e, abs_neg]
  apply (abs_add_le _ _).trans
  linarith only [b x z y, b z x y]

omit [FiniteDimensional ℝ H] in
private theorem adj_zero (l : P.L = 0) (x : H) : P.adjoint 0 x = 0 := by
  ext
  simp [EnergyForms.adjoint, l]

end FiniteEvolution

open FiniteEvolution

variable [FiniteDimensional ℝ H] (P : EnergyForms H H)
  (hi : P.lift = LinearMap.id) (hl : P.L = 0)
  (hb : ∀ x y z, |P.B x y z| ≤ ‖x‖ * ‖y‖ * ‖z‖)
  (hT : T ∈ Icc (0.598 : ℝ) 0.7)
  (p : H) (hp : 7/5 ≤ ‖p‖) (hp' : ‖p‖ ≤ 12)

/-- Zero drift and any normalized skew transport on a finite real Hilbert
space. No assumed mild solutions or regularity certificates enter. -/
def finiteEvolution : Evolution (Path T H) P T := by
  have ht : 0 ≤ T := by linarith [hT.1]
  have b : ForceBound P.B 1 := by simpa [ForceBound] using hb
  let A := duhamel ht T (by norm_num : (0 : ℝ) ≤ 2) (backward_bound P b)
  let B := duhamel ht 0 (by norm_num : (0 : ℝ) ≤ 1) b
  refine {
    seed := seed ht p hp hp'
    eval := eval ht
    form := eval ht
    initial := rfl
    B := B
    A := A
    B_zero := fun x y => duhamel_zero (left_mem_Icc.mpr ht) x y
    A_zero := fun x y => duhamel_zero (right_mem_Icc.mpr ht) x y
    B_le := ?_
    A_le := fun x y => duhamel_le (right_mem_Icc.mpr ht) x y
    graph := graph ht
    regular := ?_
    free_eq := ?_
    B_eq := ?_
    p_eq := ?_
    A_eq := ?_
    linear := ?_
    gradient := ?_
  }
  · intro x y
    rw [← one_mul (∫ s in (0 : ℝ)..T, smoothing s)]
    exact duhamel_le (left_mem_Icc.mpr ht) x y
  · intro x d hx
    exact MovingTest.Regular.of_finite hi ht rfl (eval_cont ht x).continuousOn
      (fun z => (hx z).1.continuousOn) (fun z => (hx z).2)
  · intro x
    simp only [hl, LinearMap.zero_apply]
    exact constant_mem ht (eval ht 0 x)
  · intro x y
    simp only [hl, LinearMap.zero_apply, zero_add]
    exact duhamel_mem x y
  · simp only [adj_zero P hl]
    exact constant_mem ht p
  · intro x y
    rw [show (fun s => P.adjoint 0 (eval ht s (A x y)) +
          (P.adjoint (eval ht s x) (eval ht s y) - P.adjoint 0 (eval ht s y))) =
        (fun s => backward P (eval ht s x) (eval ht s y)) by
          simp only [adj_zero P hl, backward, LinearMap.mk₂_apply, zero_add]]
    exact duhamel_mem x y
  · intro x
    simp only [hl, LinearMap.zero_apply]
    positivity
  · apply Filter.Eventually.of_forall
    intro s z x
    rw [hi, LinearMap.id_apply, mul_comm, sq]
    exact (hb x x _).trans (mul_le_mul_of_nonneg_left (eval_le ht s z) (by positivity))

theorem finiteEvolution_terminal :
    let E := finiteEvolution P hi hl hb hT p hp hp'
    E.eval T E.seed.p = p := rfl

theorem finiteEvolution_initial :
    let E := finiteEvolution P hi hl hb hT p hp hp'
    E.seed.trace E.seed.p = p := rfl

theorem finiteEvolution_form (s : ℝ) (x : Path T H) :
    let E := finiteEvolution P hi hl hb hT p hp hp'
    E.form s x = E.eval s x := rfl

end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.FiniteEvolution.duhamel_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.FiniteEvolution.duhamel_mem

/-- info: 'Navier.Shear.Nonlinear.FiniteEvolution.backward_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.FiniteEvolution.backward_bound

/-- info: 'Navier.Shear.Nonlinear.finiteEvolution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.finiteEvolution

/-- info: 'Navier.Shear.Nonlinear.finiteEvolution_terminal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.finiteEvolution_terminal

/-- info: 'Navier.Shear.Nonlinear.finiteEvolution_initial' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.finiteEvolution_initial

/-- info: 'Navier.Shear.Nonlinear.finiteEvolution_form' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.finiteEvolution_form
