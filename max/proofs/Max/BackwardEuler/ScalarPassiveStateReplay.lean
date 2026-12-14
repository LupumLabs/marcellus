import Max.BackwardEuler.PassiveFeedback
import Max.BackwardEuler.ScalarPassiveTwoStateControls
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # State evidence for scalar passive interpolation

An interior sample determines a unique state over the coefficient field.
For two states, clearing the delay resolvent gives boundary inequalities
even at zeros of its determinant. -/

namespace Max.ScalarPassiveStateReplay

set_option autoImplicit false

open LinearMap (BilinForm)
open Max.PassiveFeedback
open Max.ScalarPassiveTwoStateControls (BoundaryContractive evalComplex Interpolates)
open Polynomial

section OrderedField

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem stateEnergy_smul {P : BilinForm K V} (z : K) (x : V) :
    P (z • x) (z • x) = z ^ 2 * P x x := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- At an interior delay, the homogeneous passive state equation has only the zero solution. -/
theorem sample_resolvent_injective (P : BilinForm K V) (A : V →ₗ[K] V)
    (hP : IsMetric P) (hA : ∀ x, P (A x) (A x) ≤ P x x)
    {z : K} (hz : z ^ 2 < 1) :
    Function.Injective ((LinearMap.id - z • A : V →ₗ[K] V)) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  rw [Submodule.mem_bot]
  have fixed : x = z • A x := by
    simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.smul_apply, sub_eq_zero] using hx
  by_contra h
  have energy := hP.pos x h
  have eq : P x x = z ^ 2 * P (A x) (A x) :=
    (congrArg (fun y => P y y) fixed).trans (stateEnergy_smul z (A x))
  have upper := mul_le_mul_of_nonneg_left (hA x) (sq_nonneg z)
  have strict := mul_lt_mul_of_pos_right hz energy
  rw [one_mul] at strict
  exact (eq.le.trans_lt (upper.trans_lt strict)).false

/-- A supplied state is the unique evaluation of the delay resolvent. -/
theorem sample_state_existsUnique [FiniteDimensional K V]
    (P : BilinForm K V) (S : K × V →ₗ[K] K × V)
    (hP : IsMetric P) (hS : Contractive (LinearMap.mul K K) P S)
    {z : K} (hz : z ^ 2 < 1) :
    ∃! x, (S (1, z • x)).2 = x := by
  let inside : K × V →ₗ[K] V := LinearMap.snd K K V ∘ₗ S
  let A : V →ₗ[K] V := inside ∘ₗ LinearMap.inr K K V
  let b : V := inside (1, 0)
  have hA (x : V) : P (A x) (A x) ≤ P x x := by
    have h := hS (0, x)
    simp only [productForm_apply, LinearMap.mul_apply', zero_mul, zero_add] at h
    exact (le_add_of_nonneg_left (mul_self_nonneg (S (0, x)).1)).trans h
  let T : V →ₗ[K] V := LinearMap.id - z • A
  have inj : Function.Injective T := sample_resolvent_injective P A hP hA hz
  have equation (x : V) : (S (1, z • x)).2 = x ↔ T x = b := by
    have split : (1, z • x) = ((1, 0) : K × V) + (0, z • x) := by simp
    change inside (1, z • x) = x ↔ _
    rw [split, map_add, show inside (0, z • x) = A (z • x) from rfl, map_smul]
    change b + z • A x = x ↔ x - z • A x = b
    rw [eq_comm, sub_eq_iff_eq_add, add_comm b]
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective inj b
  refine ⟨x, (equation x).mpr hx, ?_⟩
  intro y hy
  exact inj (((equation y).mp hy).trans hx.symm)

end OrderedField

/-- Zero storage leaves the doubled hidden state unconstrained at delay one half. -/
theorem zero_storage_all_states :
    let S : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ :=
      (0 : ℚ × ℚ →ₗ[ℚ] ℚ).prod (2 • LinearMap.snd ℚ ℚ ℚ)
    Contractive (LinearMap.mul ℚ ℚ) 0 S ∧ ∀ x : ℚ, (S (1, (1 / 2 : ℚ) • x)).2 = x := by
  intro S
  constructor
  · rintro ⟨u, x⟩
    simpa [S, productForm_apply] using mul_self_nonneg u
  · intro x
    simp [S]

noncomputable section

open Matrix

abbrev State (K : Type*) := Fin 2 → K

/-- State and exterior channels use the prescribed scalar energy units. -/
structure TwoState where
  A : Matrix (Fin 2) (Fin 2) ℝ
  B : State ℝ
  C : State ℝ
  D : ℝ

namespace TwoState

variable (S : TwoState)

def linearStep : ℝ × State ℝ →ₗ[ℝ] ℝ × State ℝ :=
  let u := LinearMap.fst ℝ ℝ (State ℝ)
  let x := LinearMap.snd ℝ ℝ (State ℝ)
  let read : State ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun v => S.C ⬝ᵥ v
      map_add' := fun _ _ => dotProduct_add _ _ _
      map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  (read ∘ₗ x + S.D • u).prod
    (S.A.mulVecLin ∘ₗ x + (LinearMap.id.smulRight S.B) ∘ₗ u)

@[simp] theorem linearStep_apply (u : ℝ) (x : State ℝ) :
    S.linearStep (u, x) = (S.C ⬝ᵥ x + S.D * u, S.A *ᵥ x + u • S.B) := rfl

def denominator : Polynomial ℝ :=
  1 - Polynomial.C (S.A 0 0 + S.A 1 1) * X + Polynomial.C S.A.det * X ^ 2

def stateNumerator (i : Fin 2) : Polynomial ℝ :=
  if i = 0 then Polynomial.C (S.B 0) + Polynomial.C (S.A 0 1 * S.B 1 - S.A 1 1 * S.B 0) * X
  else Polynomial.C (S.B 1) + Polynomial.C (S.A 1 0 * S.B 0 - S.A 0 0 * S.B 1) * X

def numerator : Polynomial ℝ :=
  Polynomial.C S.D * S.denominator +
    X * (Polynomial.C (S.C 0) * S.stateNumerator 0 + Polynomial.C (S.C 1) * S.stateNumerator 1)

theorem denominator_normalized : S.denominator.eval 0 = 1 := by
  simp [denominator]

theorem denominator_degree : S.denominator.natDegree ≤ 2 := by
  unfold denominator
  compute_degree

theorem numerator_degree : S.numerator.natDegree ≤ 2 := by
  unfold numerator denominator stateNumerator
  norm_num
  compute_degree

/-- Clearing the state equation preserves every supplied sample row. -/
theorem sample_cross_eq {z y : ℝ} {x : State ℝ}
    (h : S.linearStep (1, z • x) = (y, x)) :
    S.numerator.eval z = y * S.denominator.eval z := by
  have row₀ := congrFun (congrArg Prod.snd h) (0 : Fin 2)
  have row₁ := congrFun (congrArg Prod.snd h) (1 : Fin 2)
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at row₀ row₁
  have read := congrArg Prod.fst h
  simp [dotProduct, Fin.sum_univ_two] at read
  have hx₀ : (S.stateNumerator 0).eval z = S.denominator.eval z * x 0 := by
    simp [stateNumerator, denominator, Matrix.det_fin_two]
    linear_combination (1 - z * S.A 1 1) * row₀ + z * S.A 0 1 * row₁
  have hx₁ : (S.stateNumerator 1).eval z = S.denominator.eval z * x 1 := by
    simp [stateNumerator, denominator, Matrix.det_fin_two]
    linear_combination z * S.A 1 0 * row₀ + (1 - z * S.A 0 0) * row₁
  simp only [numerator, eval_add, eval_mul, eval_C, eval_X, hx₀, hx₁]
  rw [← read]
  ring

theorem denominator_eq_det (z : ℝ) :
    S.denominator.eval z = (1 - z • S.A).det := by
  simp [denominator, Matrix.det_fin_two]
  ring

/-- The displayed determinant is nonzero at interior sample locations, even with hidden modes. -/
theorem denominator_ne_zero (P : BilinForm ℝ (State ℝ))
    (hP : IsMetric P) (hS : Contractive (LinearMap.mul ℝ ℝ) P S.linearStep)
    {z : ℝ} (hz : z ^ 2 < 1) : S.denominator.eval z ≠ 0 := by
  have hA (x : State ℝ) : P (S.A.mulVecLin x) (S.A.mulVecLin x) ≤ P x x := by
    have h := hS (0, x)
    simp only [productForm_apply, LinearMap.mul_apply', zero_mul, zero_add] at h
    have next : (S.linearStep (0, x)).2 = S.A.mulVecLin x := by simp
    rw [next] at h
    exact (le_add_of_nonneg_left (mul_self_nonneg (S.linearStep (0, x)).1)).trans h
  have inj := sample_resolvent_injective P S.A.mulVecLin hP hA hz
  have equal :
      (1 - z • S.A).mulVec = ⇑(LinearMap.id - z • S.A.mulVecLin : State ℝ →ₗ[ℝ] State ℝ) := by
    funext x
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec]
  have unit := Matrix.mulVec_injective_iff_isUnit.mp (equal.symm ▸ inj)
  rw [S.denominator_eq_det]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp unit).ne_zero

/-- The checked row read equals the transfer evaluated at the original interior location. -/
theorem sample_value_eq (P : BilinForm ℝ (State ℝ))
    (hP : IsMetric P) (hS : Contractive (LinearMap.mul ℝ ℝ) P S.linearStep)
    {z y : ℝ} {x : State ℝ} (hz : z ^ 2 < 1)
    (h : S.linearStep (1, z • x) = (y, x)) :
    S.numerator.eval z / S.denominator.eval z = y :=
  (div_eq_iff (S.denominator_ne_zero P hP hS hz)).mpr (S.sample_cross_eq h)

theorem denominator_endpoint_nonneg (P : BilinForm ℝ (State ℝ))
    (hP : IsMetric P) (hS : Contractive (LinearMap.mul ℝ ℝ) P S.linearStep)
    {e : ℝ} (he : e ^ 2 = 1) : 0 ≤ S.denominator.eval e := by
  by_contra! negative
  let along (t : ℝ) := S.denominator.eval (e * t)
  have continuous : Continuous along := S.denominator.continuous.comp
    (continuous_const.mul continuous_id)
  have start : along 0 = 1 := by simpa [along] using S.denominator_normalized
  have finish : along 1 < 0 := by simpa [along] using negative
  obtain ⟨t, ht, zero⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
    continuous.continuousOn (show (0 : ℝ) ∈ Set.Icc (along 1) (along 0) by
      rw [start]; exact ⟨finish.le, zero_le_one⟩)
  have unequal : t ≠ 1 := fun eq => (eq ▸ zero).not_lt finish
  have interior : (e * t) ^ 2 < 1 := by
    rw [mul_pow, he, one_mul]
    nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2), lt_of_le_of_ne ht.2 unequal]
  exact S.denominator_ne_zero P hP hS interior zero

private def realPart (x : State ℂ) : State ℝ := fun i => (x i).re

private def imagPart (x : State ℂ) : State ℝ := fun i => (x i).im

private theorem rotated_energy (P : BilinForm ℝ (State ℝ)) (z : ℂ) (x : State ℂ) :
    P (realPart (z • x)) (realPart (z • x)) + P (imagPart (z • x)) (imagPart (z • x)) =
      Complex.normSq z * (P (realPart x) (realPart x) + P (imagPart x) (imagPart x)) := by
  have re : realPart (z • x) = z.re • realPart x - z.im • imagPart x := by
    funext i
    simp [realPart, imagPart, Complex.mul_re]
  have im : imagPart (z • x) = z.im • realPart x + z.re • imagPart x := by
    funext i
    simp [realPart, imagPart, Complex.mul_im, add_comm]
  simp only [re, im, Complex.normSq_apply, map_add, map_sub, map_smul,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

private def complexStep (u : ℂ) (x : State ℂ) : ℂ × State ℂ :=
  ((fun i => (S.C i : ℂ)) ⬝ᵥ x + (S.D : ℂ) * u,
    S.A.map (fun a => (a : ℂ)) *ᵥ x + u • (fun i => (S.B i : ℂ)))

private theorem complexStep_real (u : ℂ) (x : State ℂ) :
    S.linearStep (u.re, realPart x) =
      ((S.complexStep u x).1.re, realPart (S.complexStep u x).2) := by
  apply Prod.ext
  · simp [complexStep, realPart, dotProduct, Fin.sum_univ_two, Complex.add_re, Complex.mul_re]
  · funext i
    simp [complexStep, realPart, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Complex.add_re, Complex.mul_re]

private theorem complexStep_imag (u : ℂ) (x : State ℂ) :
    S.linearStep (u.im, imagPart x) =
      ((S.complexStep u x).1.im, imagPart (S.complexStep u x).2) := by
  apply Prod.ext
  · simp [complexStep, imagPart, dotProduct, Fin.sum_univ_two, Complex.add_im, Complex.mul_im]
  · funext i
    simp [complexStep, imagPart, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Complex.add_im, Complex.mul_im]

private theorem scaled_step (z : ℂ) :
    let x (i : Fin 2) := evalComplex (S.stateNumerator i) z
    S.complexStep (evalComplex S.denominator z) (z • x) = (evalComplex S.numerator z, x) := by
  intro x
  apply Prod.ext
  · simp [complexStep, evalComplex, numerator, x, dotProduct, Fin.sum_univ_two]
    ring
  · funext i
    fin_cases i <;> simp [complexStep, evalComplex, denominator, stateNumerator, x, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

/-- A passive state update bounds the cleared response on the full unit circle. -/
theorem boundary_contractivity (P : BilinForm ℝ (State ℝ))
    (hS : Contractive (LinearMap.mul ℝ ℝ) P S.linearStep) :
    BoundaryContractive S.numerator S.denominator := by
  intro z hz
  let q := evalComplex S.denominator z
  let p := evalComplex S.numerator z
  let x (i : Fin 2) := evalComplex (S.stateNumerator i) z
  have step : S.complexStep q (z • x) = (p, x) := S.scaled_step z
  have re := hS (q.re, realPart (z • x))
  have im := hS (q.im, imagPart (z • x))
  rw [S.complexStep_real, step] at re
  rw [S.complexStep_imag, step] at im
  simp only [productForm_apply, LinearMap.mul_apply'] at re im
  have rotate := rotated_energy P z x
  rw [hz, one_mul] at rotate
  change Complex.normSq p ≤ Complex.normSq q
  simp only [Complex.normSq_apply]
  linarith [rotate]

/-- Every row reuses the same update and can supply its own resolvent state. -/
def Fits (rows : List (ℚ × ℚ)) : Prop :=
  ∀ row ∈ rows, ∃ x, S.linearStep (1, (row.1 : ℝ) • x) = ((row.2 : ℝ), x)

theorem fits_interpolates {rows : List (ℚ × ℚ)} (h : S.Fits rows) :
    Interpolates rows S.numerator S.denominator := by
  intro row mem
  obtain ⟨x, step⟩ := h row mem
  exact S.sample_cross_eq step

open Max.ScalarPassiveTwoStateControls (controlA controlB numeratorA)

private theorem pencil_parameter_bound (P : BilinForm ℝ (State ℝ))
    (hP : IsMetric P) (hS : Contractive (LinearMap.mul ℝ ℝ) P S.linearStep)
    {t : ℝ} (hq : S.denominator = ScalarPassiveTwoStateControls.denominator t) :
    |t| ≤ (5 / 4 : ℝ) := by
  have neg := S.denominator_endpoint_nonneg P hP hS (e := -1) (by norm_num)
  have pos := S.denominator_endpoint_nonneg P hP hS (e := 1) (by norm_num)
  rw [hq, ScalarPassiveTwoStateControls.denominator_eval] at neg pos
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Every positive-storage two-state realization of A has the same transfer. -/
theorem controlA_state_transfer (P : BilinForm ℝ (State ℝ))
    (hP : IsMetric P) (hS : Contractive (LinearMap.mul ℝ ℝ) P S.linearStep)
    (hfit : S.Fits controlA) :
    S.numerator = numeratorA 0 ∧ S.denominator = ScalarPassiveTwoStateControls.denominator 0 := by
  obtain ⟨t, hp, hq⟩ := (ScalarPassiveTwoStateControls.controlA_interpolation_iff
    S.numerator_degree S.denominator_degree S.denominator_normalized).mp (S.fits_interpolates hfit)
  have boundary := S.boundary_contractivity P hS
  rw [hp, hq] at boundary
  have zero := ScalarPassiveTwoStateControls.controlA_parameter_eq_zero_of_boundary
    (S.pencil_parameter_bound P hP hS hq) boundary
  simpa only [zero] using And.intro hp hq

/-- The cap obstruction applies directly to passive state words, including nonminimal updates. -/
theorem controlB_no_two_state (P : BilinForm ℝ (State ℝ))
    (hP : IsMetric P) (hS : Contractive (LinearMap.mul ℝ ℝ) P S.linearStep) :
    ¬ S.Fits controlB := by
  intro hfit
  obtain ⟨t, hp, hq⟩ := (ScalarPassiveTwoStateControls.controlB_interpolation_iff
    S.numerator_degree S.denominator_degree S.denominator_normalized).mp (S.fits_interpolates hfit)
  have boundary := S.boundary_contractivity P hS
  rw [hp, hq] at boundary
  exact ScalarPassiveTwoStateControls.controlB_boundary_impossible
    (S.pencil_parameter_bound P hP hS hq) boundary

end TwoState

/-- The two controls already exclude a scalar state by their interpolation equations. -/
theorem controls_no_one_state (a b c d : ℝ) {rows : List (ℚ × ℚ)}
    (control : rows = ScalarPassiveTwoStateControls.controlA ∨
      rows = ScalarPassiveTwoStateControls.controlB) :
    ¬ ∀ row ∈ rows, ∃ x : ℝ,
      a * (row.1 : ℝ) * x + b = x ∧ c * (row.1 : ℝ) * x + d = (row.2 : ℝ) := by
  intro fits
  let p : Polynomial ℝ := C d + C (c * b - d * a) * X
  let q : Polynomial ℝ := 1 - C a * X
  have hp : p.natDegree ≤ 2 := by
    dsimp [p]
    compute_degree
    omega
  have hq : q.natDegree ≤ 1 := by dsimp [q]; compute_degree
  have normalized : q.eval 0 = 1 := by simp [q]
  have rowsFit : Interpolates rows p q := by
    intro row mem
    obtain ⟨x, state, read⟩ := fits row mem
    simp [p, q]
    linear_combination (c * (row.1 : ℝ)) * state + (1 - a * (row.1 : ℝ)) * read
  have pencil : ∃ t, q = ScalarPassiveTwoStateControls.denominator t := by
    rcases control with rfl | rfl
    · obtain ⟨t, _, eq⟩ := (ScalarPassiveTwoStateControls.controlA_interpolation_iff
        hp (hq.trans (by decide)) normalized).mp rowsFit
      exact ⟨t, eq⟩
    · obtain ⟨t, _, eq⟩ := (ScalarPassiveTwoStateControls.controlB_interpolation_iff
        hp (hq.trans (by decide)) normalized).mp rowsFit
      exact ⟨t, eq⟩
  obtain ⟨t, eq⟩ := pencil
  rw [eq, ScalarPassiveTwoStateControls.denominator_natDegree] at hq
  omega

end

end Max.ScalarPassiveStateReplay

/-- info: 'Max.ScalarPassiveStateReplay.sample_state_existsUnique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ScalarPassiveStateReplay.sample_state_existsUnique

/-- info: 'Max.ScalarPassiveStateReplay.TwoState.sample_value_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ScalarPassiveStateReplay.TwoState.sample_value_eq

/-- info: 'Max.ScalarPassiveStateReplay.TwoState.boundary_contractivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ScalarPassiveStateReplay.TwoState.boundary_contractivity

/-- info: 'Max.ScalarPassiveStateReplay.TwoState.controlA_state_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ScalarPassiveStateReplay.TwoState.controlA_state_transfer

/-- info: 'Max.ScalarPassiveStateReplay.TwoState.controlB_no_two_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ScalarPassiveStateReplay.TwoState.controlB_no_two_state

/-- info: 'Max.ScalarPassiveStateReplay.controls_no_one_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ScalarPassiveStateReplay.controls_no_one_state
