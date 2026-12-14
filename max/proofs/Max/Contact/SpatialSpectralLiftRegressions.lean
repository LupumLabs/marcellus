import Max.BackwardEuler.PassiveFeedback
import Max.BackwardEuler.RecurrentStepCertificateRegressions
import Max.Contact.SpatialSpectralLift
import Max.Whitney.WhitneyTwoCellWaveReplay

/-! Exact spatial controls for the recurrent leapfrog certificate. -/

namespace Max.SpatialSpectralLiftRegressions

set_option autoImplicit false

open LinearMap (BilinForm)
open LeapfrogModalStep (modalStep)
open Matrix
open RecurrentStepCertificate (Path)
open RecurrentStepCertificateRegressions (AlternatingEdge Phase alternatingStep
  alternating_path_bound_on_unit_interval)
open SpatialSpectralLift (Covers FieldState ModalBound fieldEdge modalEdge)
open scoped BigOperators Matrix RealInnerProductSpace

noncomputable section

@[reducible] private def massCore {X : Type*} [AddCommGroup X] [Module ℝ X] {M : BilinForm ℝ X}
    (metric : PassiveFeedback.IsMetric M) : InnerProductSpace.Core ℝ X where
  inner x y := M x y
  conj_inner_symm x y := by simpa using metric.symm.eq y x
  re_inner_nonneg x := by
    by_cases hx : x = 0
    · simp [hx]
    · exact (metric.pos x hx).le
  add_left x y z := BilinForm.add_left (B := M) x y z
  smul_left x y r := BilinForm.smul_left (B := M) r x y
  definite x h := by by_contra hx; exact (metric.pos x hx).ne' h

namespace Whitney

/-- The original edge coordinates with the assembled inner product. -/
def Electric := Fin 3 → ℝ

/-- The original Cartesian magnetic coordinates on both cells. -/
def Magnetic := Bool × Fin 3 → ℝ

instance : AddCommGroup Electric := inferInstanceAs (AddCommGroup (Fin 3 → ℝ))
instance : Module ℝ Electric := inferInstanceAs (Module ℝ (Fin 3 → ℝ))
instance : FiniteDimensional ℝ Electric := inferInstanceAs (FiniteDimensional ℝ (Fin 3 → ℝ))
instance : AddCommGroup Magnetic := inferInstanceAs (AddCommGroup (Bool × Fin 3 → ℝ))
instance : Module ℝ Magnetic := inferInstanceAs (Module ℝ (Bool × Fin 3 → ℝ))
instance : FiniteDimensional ℝ Magnetic :=
  inferInstanceAs (FiniteDimensional ℝ (Bool × Fin 3 → ℝ))

def edgeMass : BilinForm ℝ Electric :=
  (WhitneyTwoCellWave.massMatrix.map (Rat.castHom ℝ)).toBilin'

def magneticMass : BilinForm ℝ Magnetic :=
  (WhitneyTwoCellWave.magneticMatrix.map (Rat.castHom ℝ)).toBilin'

def curl : Electric →ₗ[ℝ] Magnetic :=
  (WhitneyTwoCellWave.curlMatrix.map (Rat.castHom ℝ)).toLin'

private theorem edgeMass_apply (x y : Electric) :
    edgeMass x y =
      (x 0 * (4 * y 0 + y 1 + y 2) + x 1 * (y 0 + 2 * y 1) + x 2 * (y 0 + 2 * y 2)) / 24 := by
  change (WhitneyTwoCellWave.massMatrix.map (Rat.castHom ℝ)).toBilin' x y = _
  rw [WhitneyTwoCellWave.massMatrix_eq, Matrix.toBilin'_apply]
  norm_num [Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_two]
  ring

private theorem magneticMass_apply (x y : Magnetic) :
    magneticMass x y = (1 / 6 : ℝ) * ∑ p : Bool × Fin 3, x p * y p := by
  change (WhitneyTwoCellWave.magneticMatrix.map (Rat.castHom ℝ)).toBilin' x y = _
  rw [WhitneyTwoCellWave.magneticMatrix_eq, Matrix.toBilin'_apply',
    Matrix.map_smulₛₗ (Rat.castHom ℝ) (Rat.castHom ℝ) _ (fun z => map_mul (Rat.castHom ℝ) _ z)]
  norm_num [Matrix.map_one, smul_mulVec, dotProduct_smul, dotProduct, Finset.mul_sum, mul_left_comm]

private theorem edgeMass_metric : PassiveFeedback.IsMetric edgeMass := by
  refine ⟨⟨fun x y => ?_⟩, fun x nonzero => ?_⟩
  · rw [edgeMass_apply, edgeMass_apply]
    ring
  · have coordinates : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra! h
      apply nonzero
      funext i
      fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    have lower : 0 < (x 0)^2 + (x 1)^2 + (x 2)^2 := by
      rcases coordinates with h | h | h <;>
        linarith only [sq_pos_of_ne_zero h, sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    rw [edgeMass_apply]
    nlinarith only [lower, sq_nonneg (x 0), sq_nonneg (x 0 + x 1), sq_nonneg (x 0 + x 2)]

private theorem magneticMass_metric : PassiveFeedback.IsMetric magneticMass := by
  refine ⟨⟨fun x y => ?_⟩, fun x nonzero => ?_⟩
  · rw [magneticMass_apply, magneticMass_apply]
    simp only [mul_comm (y _)]
  · rw [magneticMass_apply]
    apply mul_pos (by norm_num)
    obtain ⟨i, hi⟩ : ∃ i : Bool × Fin 3, x i ≠ 0 := by
      by_contra! h
      exact nonzero (funext h)
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (x j))
      ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

instance : NormedAddCommGroup Electric := (massCore edgeMass_metric).toNormedAddCommGroup
instance : InnerProductSpace ℝ Electric := InnerProductSpace.ofCore (massCore edgeMass_metric).toCore
instance : NormedAddCommGroup Magnetic := (massCore magneticMass_metric).toNormedAddCommGroup
instance : InnerProductSpace ℝ Magnetic := InnerProductSpace.ofCore (massCore magneticMass_metric).toCore

theorem electric_inner (x y : Electric) : inner ℝ x y = edgeMass x y := rfl

theorem magnetic_inner (x y : Magnetic) : inner ℝ x y = magneticMass x y := rfl

private theorem stiffness_eq :
    StaggeredLeapfrog.stiffness magneticMass curl =
      (WhitneyTwoCellWave.stiffnessMatrix.map (Rat.castHom ℝ)).toBilin' := by
  let C := WhitneyTwoCellWave.curlMatrix.map (Rat.castHom ℝ)
  let N := WhitneyTwoCellWave.magneticMatrix.map (Rat.castHom ℝ)
  change N.toBilin'.comp C.toLin' C.toLin' =
    (WhitneyTwoCellWave.stiffnessMatrix.map (Rat.castHom ℝ)).toBilin'
  rw [Matrix.toBilin'_comp, WhitneyTwoCellWave.stiffnessMatrix, Matrix.map_mul,
    Matrix.map_mul, Matrix.transpose_map]

private theorem stiffness_apply (x y : Electric) :
    StaggeredLeapfrog.stiffness magneticMass curl x y =
      (x 0 * (8 * y 0 - 2 * y 1 - 2 * y 2) + x 1 * (-2 * y 0 + 4 * y 1) +
        x 2 * (-2 * y 0 + 4 * y 2)) / 3 := by
  rw [stiffness_eq]
  change (WhitneyTwoCellWave.stiffnessMatrix.map (Rat.castHom ℝ)).toBilin' x y = _
  rw [WhitneyTwoCellWave.stiffnessMatrix_eq, Matrix.toBilin'_apply]
  norm_num [Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_two]
  ring

/-- The rational assembly's two-square stiffness slack holds in the real mass norm. -/
theorem curl_stiffness (x : Electric) : ‖curl x‖ ^ 2 ≤ 48 * ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, magnetic_inner, electric_inner,
    ← StaggeredLeapfrog.stiffness_apply magneticMass curl, stiffness_apply, edgeMass_apply]
  nlinarith only [sq_nonneg (x 0 + x 1), sq_nonneg (x 0 + x 2)]

private def eigenvector (i : Fin 3) : Electric :=
  ![(![1, 1, 1] : Fin 3 → ℝ), ![0, 1, -1], ![1, -1, -1]] i

private def eigenvalue (i : Fin 3) : ℝ := ![16 / 3, 16, 48] i

private theorem eigenpairs (i : Fin 3) :
    eigenvector i ≠ 0 ∧ curl.adjoint (curl (eigenvector i)) = eigenvalue i • eigenvector i := by
  refine ⟨?_, ?_⟩
  · intro zero
    fin_cases i <;> have h := congrFun zero (1 : Fin 3) <;>
      change _ = (0 : ℝ) at h <;>
      norm_num [eigenvector, Matrix.cons_val_two] at h
  · apply ext_inner_right ℝ
    intro v
    rw [LinearMap.adjoint_inner_left, magnetic_inner, electric_inner,
      ← StaggeredLeapfrog.stiffness_apply magneticMass curl, BilinForm.smul_left,
      stiffness_apply, edgeMass_apply]
    fin_cases i <;> norm_num [eigenvector, eigenvalue, Matrix.cons_val_two, Matrix.cons_val] <;> ring

/-- The complete squared-frequency spectrum in the assembled edge mass metric. -/
theorem squared_frequencies (squared : ℝ) :
    (∃ x : Electric, x ≠ 0 ∧ curl.adjoint (curl x) = squared • x) ↔
      squared = 16 / 3 ∨ squared = 16 ∨ squared = 48 := by
  constructor
  · rintro ⟨x, nonzero, eigen⟩
    by_contra! outside
    have test (i : Fin 3) : edgeMass x (eigenvector i) = 0 := by
      have distinct : squared - eigenvalue i ≠ 0 := by
        apply sub_ne_zero.mpr
        fin_cases i
        · simpa [eigenvalue, Matrix.cons_val_two] using outside.1
        · simpa [eigenvalue, Matrix.cons_val_two] using outside.2.1
        · simpa [eigenvalue, Matrix.cons_val_two] using outside.2.2
      have same : squared * edgeMass x (eigenvector i) = eigenvalue i * edgeMass x (eigenvector i) := by
        rw [← electric_inner, ← real_inner_smul_left, ← real_inner_smul_right, ← eigen,
          ← (eigenpairs i).2, curl.adjoint_inner_left, curl.adjoint_inner_right]
      have product : (squared - eigenvalue i) * edgeMass x (eigenvector i) = 0 := by
        rw [sub_mul, same, sub_self]
      exact (mul_eq_zero.mp product).resolve_left distinct
    have h0 := test 0
    have h1 := test 1
    have h2 := test 2
    norm_num [edgeMass_apply, eigenvector, Matrix.cons_val_two, Matrix.cons_val] at h0 h1 h2
    apply nonzero
    funext i
    fin_cases i
    · change x 0 = (0 : ℝ)
      linarith only [h0, h2]
    · change x 1 = (0 : ℝ)
      linarith only [h0, h1, h2]
    · change x 2 = (0 : ℝ)
      linarith only [h0, h1, h2]
  · rintro (rfl | rfl | rfl)
    · exact ⟨eigenvector 0, by simpa [eigenvalue] using eigenpairs 0⟩
    · exact ⟨eigenvector 1, by simpa [eigenvalue] using eigenpairs 1⟩
    · exact ⟨eigenvector 2, by simpa [eigenvalue, Matrix.cons_val_two] using eigenpairs 2⟩

/-- The mass norm uses the assembled matrices in the original Whitney coordinates. -/
theorem field_norm_sq (x : FieldState Electric Magnetic) :
    ‖x‖ ^ 2 = VariableStepLeapfrog.physicalEnergy edgeMass magneticMass (WithLp.ofLp x) :=
  SpatialSpectralLift.field_norm_sq x

theorem fieldStep_is_step (h : ℝ) (x : FieldState Electric Magnetic) :
    VariableStepLeapfrog.Step edgeMass magneticMass curl h (WithLp.ofLp x)
      (WithLp.ofLp (SpatialSpectralLift.fieldStep curl h x)) 0 := by
  have electric : innerₗ Electric = edgeMass := by ext x y; exact electric_inner x y
  have magnetic : innerₗ Magnetic = magneticMass := by ext x y; exact magnetic_inner x y
  rw [← electric, ← magnetic]
  exact SpatialSpectralLift.fieldStep_is_step curl h x

/-- The recurrent fixture uses physical steps `1/8` and `1/16`. -/
def label (v w : Phase) (e : AlternatingEdge v w) : ℝ := e.label / 8

/-- The replay's second step takes the highest assembled frequency outside the unit interval. -/
theorem replay_long_step_outside_band :
    ∃ s : ℝ, 0 < s ∧ Covers curl (Set.Icc 0 s) ∧
      (∃ x : Electric, x ≠ 0 ∧ curl.adjoint (curl x) = s ^ 2 • x) ∧
      1 < (WhitneyTwoCellWaveReplay.secondStepSize : ℝ) * s := by
  let s := Real.sqrt 48
  have above : (4 : ℝ) < s := Real.lt_sqrt_of_sq_lt (by norm_num)
  have squared : s ^ 2 = 48 := Real.sq_sqrt (by norm_num)
  refine ⟨s, by linarith only [above], ?_, ?_, ?_⟩
  · apply SpatialSpectralLift.covers_Icc_of_stiffness curl (S := s) (Real.sqrt_nonneg _)
    rw [squared]
    exact curl_stiffness
  · exact (squared_frequencies (s ^ 2)).mpr (Or.inr (Or.inr squared))
  · have step : WhitneyTwoCellWaveReplay.secondStepSize = (1 / 4 : ℚ) := rfl
    rw [step]
    norm_num
    linarith only [above]

theorem covered : Covers curl (Set.Icc 0 8) := by
  apply SpatialSpectralLift.covers_Icc_of_stiffness curl (by norm_num)
  intro x
  exact (curl_stiffness x).trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

private theorem modal_bound : ModalBound label (Set.Icc 0 8) (8 / 7) := by
  intro s hs v w p z
  have hscaled : s / 8 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs.1 (by norm_num), (div_le_iff₀ (by norm_num)).mpr (by simpa using hs.2)⟩
  have edges : modalEdge label s = alternatingStep (s / 8) := by
    funext v w e
    change modalStep (e.label / 8 * s) = modalStep (e.label * (s / 8))
    congr 1
    ring
  rw [edges]
  exact alternating_path_bound_on_unit_interval (s / 8) hscaled p z

theorem alternating_field_bound {v w : Phase} (p : Path AlternatingEdge v w)
    (x : FieldState Electric Magnetic) :
    ‖p.propagate (fieldEdge curl label) x‖ ≤ (8 / 7 : ℝ) * ‖x‖ :=
  SpatialSpectralLift.norm_propagate_le curl label covered (by norm_num) modal_bound p x

theorem alternating_suffix_bound {v w : Phase} (p : Path AlternatingEdge v w) (j : Fin p.length)
    (d : FieldState Electric Magnetic) :
    ‖(p.suffixAfter j).2.propagate (fieldEdge curl label) d‖ ≤ (8 / 7 : ℝ) * ‖d‖ :=
  SpatialSpectralLift.norm_suffixAfter_le curl label covered (by norm_num) modal_bound p j d

theorem alternating_defect_bound {v w : Phase} (p : Path AlternatingEdge v w)
    (d : Fin p.length → FieldState Electric Magnetic) (x y : FieldState Electric Magnetic)
    {initial total : ℝ} (hx : ‖x - y‖ ≤ initial) (hd : (∑ j, ‖d j‖) ≤ total) :
    ‖p.evolve (fieldEdge curl label) d x - p.propagate (fieldEdge curl label) y‖ ≤
      (8 / 7 : ℝ) * (initial + total) :=
  SpatialSpectralLift.norm_evolve_sub_le_radius curl label covered (by norm_num) modal_bound p d x y hx hd

/-- The submitted first half-kick uses the curl of the eigenvector with eigenvalue 16. -/
def submittedHalf : Magnetic := curl (eigenvector 1)

def submittedEndpoint : FieldState Electric Magnetic :=
  let electric := (1 / 8 : ℝ) • curl.adjoint submittedHalf
  WithLp.toLp 2 (electric, -((1 / 16 : ℝ) • curl electric))

def submittedResiduals : VariableStepDefect.Residuals ℝ Electric Magnetic :=
  VariableStepDefect.residuals edgeMass magneticMass curl (1 / 8) 0
    (WithLp.ofLp submittedEndpoint) submittedHalf 0

/-- Raw Ampère vanishes at the submitted half-step, and the two kick residuals cancel. -/
theorem submitted_residuals :
    submittedResiduals.ampere = 0 ∧ submittedResiduals.netKick = 0 := by
  constructor
  · ext w
    change edgeMass ((1 / 8 : ℝ) • curl.adjoint submittedHalf - 0) w -
      (1 / 8 : ℝ) * magneticMass submittedHalf (curl w) - 0 = 0
    simp only [sub_zero]
    rw [← electric_inner, real_inner_smul_left, curl.adjoint_inner_left, magnetic_inner]
    ring
  · change submittedHalf - (0 - ((1 / 8 : ℝ) / 2) • curl 0) +
      (-((1 / 16 : ℝ) • curl submittedEndpoint.fst) -
        (submittedHalf - ((1 / 8 : ℝ) / 2) • curl submittedEndpoint.fst)) = 0
    norm_num
    abel

/-- Recovered electric and magnetic state defects, including the final-kick correction. -/
def submittedArrival : FieldState Electric Magnetic :=
  let electric := (1 / 8 : ℝ) • curl.adjoint submittedResiduals.firstKick
  WithLp.toLp 2 (electric, submittedResiduals.netKick - (1 / 16 : ℝ) • curl electric)

theorem submitted_arrival :
    submittedArrival = submittedEndpoint - SpatialSpectralLift.fieldStep curl (1 / 8) 0 ∧
      submittedArrival.fst ≠ 0 := by
  let d := submittedEndpoint - SpatialSpectralLift.fieldStep curl (1 / 8) 0
  obtain ⟨he, hb⟩ := SpatialSpectralLift.field_state_defect curl (1 / 8) 0 submittedEndpoint submittedHalf
  change edgeMass d.fst = submittedResiduals.coupledAmpere magneticMass curl (1 / 8) at he
  change d.snd = submittedResiduals.netKick - ((1 / 8 : ℝ) / 2) • curl d.fst at hb
  have electric : d.fst = submittedArrival.fst := by
    apply ext_inner_right ℝ
    intro w
    have eq := congrArg (fun f : Module.Dual ℝ Electric => f w) he
    change inner ℝ d.fst w = inner ℝ ((1 / 8 : ℝ) • curl.adjoint submittedResiduals.firstKick) w
    rw [electric_inner, real_inner_smul_left, curl.adjoint_inner_left, magnetic_inner]
    simpa [VariableStepDefect.Residuals.coupledAmpere, submitted_residuals.1] using eq
  constructor
  · apply (WithLp.linearEquiv 2 ℝ (Electric × Magnetic)).injective
    apply Prod.ext electric.symm
    change submittedResiduals.netKick - (1 / 16 : ℝ) • curl submittedArrival.fst = d.snd
    rw [hb, electric]
    norm_num
  · have first : submittedResiduals.firstKick = submittedHalf := by
      change submittedHalf - (0 - ((1 / 8 : ℝ) / 2) • curl 0) = _
      simp
    change (1 / 8 : ℝ) • curl.adjoint submittedResiduals.firstKick ≠ 0
    rw [first, submittedHalf, (eigenpairs 1).2, smul_smul]
    apply smul_ne_zero _ (eigenpairs 1).1
    norm_num [eigenvalue]

private def twoSteps : Path AlternatingEdge .beforeUnit .beforeUnit :=
  (Path.nil.snoc AlternatingEdge.unit).snoc AlternatingEdge.half

/-- The recovered arrival traverses the remaining physical step of size 1/16. -/
theorem submitted_arrival_suffix :
    let ds : Fin twoSteps.length → FieldState Electric Magnetic :=
      fun j => Fin.cases submittedArrival (fun _ => 0) j
    twoSteps.evolve (fieldEdge curl label) ds 0 =
      SpatialSpectralLift.fieldStep curl (1 / 16) submittedEndpoint ∧
    ‖twoSteps.evolve (fieldEdge curl label) ds 0‖ ≤ (8 / 7 : ℝ) * ‖submittedArrival‖ := by
  dsimp only
  let first : Fin twoSteps.length := ⟨0, by decide⟩
  have transport : (twoSteps.suffixAfter first).2.propagate (fieldEdge curl label) submittedArrival =
      SpatialSpectralLift.fieldStep curl (1 / 16) submittedArrival := by
    change SpatialSpectralLift.fieldStep curl ((1 / 2) / 8) submittedArrival = _
    norm_num
  have bound := alternating_suffix_bound twoSteps first submittedArrival
  rw [transport] at bound
  have endpoint : submittedArrival = submittedEndpoint := by simp [submitted_arrival.1]
  have step : twoSteps.evolve (fieldEdge curl label)
      (fun j => Fin.cases submittedArrival (fun _ => 0) j) 0 =
      SpatialSpectralLift.fieldStep curl (1 / 16) submittedArrival := by
    simp [twoSteps, Path.evolve, fieldEdge, label, AlternatingEdge.label]
    norm_num
    rfl
  rw [step]
  exact ⟨congrArg _ endpoint, bound⟩

end Whitney

end
end Max.SpatialSpectralLiftRegressions

/-- info: 'Max.SpatialSpectralLiftRegressions.Whitney.squared_frequencies' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SpatialSpectralLiftRegressions.Whitney.squared_frequencies

/-- info: 'Max.SpatialSpectralLiftRegressions.Whitney.replay_long_step_outside_band' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SpatialSpectralLiftRegressions.Whitney.replay_long_step_outside_band

/-- info: 'Max.SpatialSpectralLiftRegressions.Whitney.fieldStep_is_step' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SpatialSpectralLiftRegressions.Whitney.fieldStep_is_step

/-- info: 'Max.SpatialSpectralLiftRegressions.Whitney.alternating_defect_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SpatialSpectralLiftRegressions.Whitney.alternating_defect_bound

/-- info: 'Max.SpatialSpectralLiftRegressions.Whitney.submitted_arrival' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SpatialSpectralLiftRegressions.Whitney.submitted_arrival

/-- info: 'Max.SpatialSpectralLiftRegressions.Whitney.submitted_arrival_suffix' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SpatialSpectralLiftRegressions.Whitney.submitted_arrival_suffix
