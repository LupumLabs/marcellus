import Max.Remeshing.RemeshingWhitneyAnnulusPeriod

/-!
# A vacuum midpoint time edge on the split Whitney annulus

The midpoint equations use the assembled electric and magnetic masses. The two
full-release writers preserve different electric rows on a nonclosed arrival.
Both preserve face circulation and the Gauss pairing with injected nodal tests.
The gain certificates and reconstructed steps concern these exact rational maps.
-/

namespace Max.RemeshingWhitneyAnnulusTimeEdge

open Matrix RemeshingWhitneyAnnulusPeriod
open RemeshingWhitneyControls (Mat pullback realMat realVec squaredEnergy squaredEnergy_pullback
  realMat_mulVec squaredEnergy_realVec)
open WhitneyWriteHaloControlsGeometry (affineMass applyTensor barycentric cellMass edgeSign electricMass
  gradient localBoundary whitneyQ)

set_option autoImplicit false
set_option maxRecDepth 4096

private def cellGather (f : Fin 8) : Mat 3 16 := of fun k e =>
  let t := coarse.face f
  edgeSign (coarse.edge e) (t (localBoundary k).1) (t (localBoundary k).2)

private def cellSample (f : Fin 8) (k i : Fin 3) : RemeshingWhitneyNoDwellGeometry.PointQ :=
  let p := coarse.vertex ∘ coarse.face f
  let g := gradient p
  let b j := barycentric (p 0) (g j) (p i) j
  let a := (localBoundary k).1
  let c := (localBoundary k).2
  b a • g c - b c • g a

private def cellGram (f : Fin 8) : Mat 3 3 := of fun i j =>
  affineMass (coarse.vertex ∘ coarse.face f) (cellSample f i)
    (fun k => applyTensor (coarse.tensor f) (cellSample f j k))

private theorem coarse_whitney_sample (f : Fin 8) (e : Fin 16) (i : Fin 3) :
    whitneyQ coarse.vertex (coarse.face f) (coarse.edge e) (coarse.vertex (coarse.face f i)) =
      ∑ k, cellGather f k e • cellSample f k i := rfl

set_option maxHeartbeats 1000000 in
private theorem coarse_cell_mass (f : Fin 8) (i j : Fin 16) :
    cellMass coarse.vertex (coarse.face f) (coarse.tensor f) (coarse.edge i) (coarse.edge j) =
      pullback (cellGather f) (cellGram f) i j := by
  have fstScale (a : ℚ) (v : ℚ × ℚ) : (a • v).1 = a * v.1 := rfl
  have sndScale (a : ℚ) (v : ℚ × ℚ) : (a • v).2 = a * v.2 := rfl
  simp only [cellMass, coarse_whitney_sample, pullback, Matrix.mul_apply, transpose_apply, cellGram,
    of_apply, affineMass, RemeshingWhitneyNoDwellGeometry.affineMass, applyTensor,
    RemeshingWhitneyNoDwellGeometry.dot, Fin.sum_univ_three, Prod.fst_add, Prod.snd_add,
    fstScale, sndScale]
  ring

-- Weighted triangular factors in each face's directed boundary order.
private def cellUpper : Fin 8 → Mat 3 3 :=
  ![!![1, 7 / 11, 7 / 11; 0, 1, -239 / 289; 0, 0, 1],
    !![1, 29 / 281, -193 / 281; 0, 1, 1567 / 890; 0, 0, 1],
    !![1, 15 / 19, 21 / 19; 0, 1, -511 / 566; 0, 0, 1],
    !![1, 61 / 457, -323 / 457; 0, 1, 8387 / 4483; 0, 0, 1],
    !![1, 1, 15 / 17; 0, 1, -1; 0, 0, 1],
    !![1, 79 / 487, -353 / 487; 0, 1, 9599 / 4885; 0, 0, 1],
    !![1, 27 / 23, 17 / 23; 0, 1, -753 / 686; 0, 0, 1],
    !![1, 121 / 685, -503 / 685; 0, 1, 19163 / 9319; 0, 0, 1]]

private def cellWeights : Fin 8 → Fin 3 → ℚ :=
  ![![11 / 48, 289 / 264, 100 / 289], ![281 / 48, 445 / 562, 117 / 445],
    ![19 / 12, 566 / 57, 110 / 283], ![457 / 48, 4483 / 3656, 1560 / 4483],
    ![17 / 12, 8, 49 / 102], ![487 / 48, 4885 / 3896, 1704 / 4885],
    ![23 / 12, 686 / 69, 134 / 343], ![685 / 48, 9319 / 5480, 2424 / 9319]]

private def factoredCellGram (f : Fin 8) : Mat 3 3 :=
  pullback (cellUpper f) (diagonal (cellWeights f))

private theorem coarse_mass_factor :
    coarseMass = ∑ f, pullback (cellGather f) (factoredCellGram f) := by
  have factor (f : Fin 8) : cellGram f = factoredCellGram f := by
    fin_cases f <;> decide +kernel
  ext i j
  simp only [coarseMass, electricMass, of_apply, Matrix.sum_apply, coarse_cell_mass, factor]

private theorem pullback_psd {m n : ℕ} {D : Mat m m} (A : Mat m n) (h : D.PosSemidef) :
    (pullback A D).PosSemidef := by
  simpa only [pullback, conjTranspose_eq_transpose_of_trivial] using
    h.conjTranspose_mul_mul_same A

private theorem coarse_mass_psd : coarseMass.PosSemidef := by
  rw [coarse_mass_factor]
  apply Matrix.posSemidef_sum
  have positive : ∀ f i, 0 ≤ cellWeights f i := by decide +kernel
  exact fun f _ => pullback_psd _ (pullback_psd _ (Matrix.PosSemidef.diagonal (positive f)))

private theorem factored_cell_positive (f : Fin 8) : (factoredCellGram f).PosDef := by
  have determinant : ∀ g : Fin 8, (cellUpper g).det = 1 := by
    simp only [det_fin_three]
    decide +kernel
  have unit : IsUnit (cellUpper f) := (isUnit_iff_isUnit_det _).2 (by rw [determinant f]; simp)
  have positive : ∀ g i, 0 < cellWeights g i := by decide +kernel
  simpa only [factoredCellGram, pullback, conjTranspose_eq_transpose_of_trivial] using
    (PosDef.diagonal (positive f)).conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2 unit)

private theorem cell_gather_cover :
    ∀ e : Fin 16, ∃ f : Fin 8, ∃ k : Fin 3,
      (∀ j, cellGather f k j = if j = e then 1 else 0) ∨
        (∀ j, cellGather f k j = if j = e then -1 else 0) := by
  decide +kernel

/-- Each nonzero edge contributes through a signed boundary entry to a positive cell energy. -/
theorem coarse_electric_energy_pos {e : Fin 16 → ℚ} (nonzero : e ≠ 0) :
    0 < squaredEnergy coarseMass e := by
  obtain ⟨edge, active⟩ : ∃ edge, e edge ≠ 0 := by
    by_contra! zero
    exact nonzero (funext zero)
  obtain ⟨f, k, row⟩ := cell_gather_cover edge
  have localNonzero : cellGather f *ᵥ e ≠ 0 := by
    intro zero
    have gathered := congrFun zero k
    rw [Pi.zero_apply] at gathered
    rcases row with forward | reverse
    · exact active (by simpa [Matrix.mulVec, dotProduct, forward, ite_mul] using gathered)
    · exact active (by simpa [Matrix.mulVec, dotProduct, reverse, ite_mul] using gathered)
  have assembled : squaredEnergy coarseMass e =
      ∑ g, squaredEnergy (factoredCellGram g) (cellGather g *ᵥ e) := by
    calc
      _ = ∑ g, squaredEnergy (pullback (cellGather g) (factoredCellGram g)) e := by
        rw [coarse_mass_factor]
        simp only [squaredEnergy, sum_mulVec, dotProduct_sum]
      _ = _ := by simp only [squaredEnergy_pullback]
  rw [assembled]
  refine Finset.sum_pos' (fun g _ => ?_) ⟨f, Finset.mem_univ _, ?_⟩
  · simpa only [squaredEnergy, star_trivial] using
      (factored_cell_positive g).posSemidef.dotProduct_mulVec_nonneg (cellGather g *ᵥ e)
  · simpa only [squaredEnergy, star_trivial] using
      (factored_cell_positive f).dotProduct_mulVec_pos localNonzero

private theorem coarse_mass_symmetric : coarseMassᵀ = coarseMass := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using coarse_mass_psd.isHermitian.eq

private theorem fine_mass_split :
    fineMass = pullback coarsen coarseMass + pullback extract detailMetric :=
  sub_eq_iff_eq_add'.mp electric_defect_factor

private theorem fine_mass_symmetric : fineMassᵀ = fineMass := by
  have detailSymmetric : detailMetricᵀ = detailMetric := by decide +kernel
  simp only [fine_mass_split, pullback, transpose_add, transpose_mul, transpose_transpose,
    coarse_mass_symmetric, detailSymmetric, Matrix.mul_assoc]

private theorem fine_magnetic_symmetric : fineMagneticᵀ = fineMagnetic := by
  exact Matrix.diagonal_transpose _

def fineGradient : Mat 18 9 := of fun e v =>
  (if (fine.edge e).2 = v then 1 else 0) - (if (fine.edge e).1 = v then 1 else 0)

/-- The new vertex takes the average of the two split-edge endpoint values. -/
def nodalInjection : Mat 9 9 := of fun v j =>
  if v = 8 then (if j = 0 ∨ j = 1 then 1 / 2 else 0) else if v = j then 1 else 0

set_option maxHeartbeats 2000000 in
theorem injected_nodal_tests : inject * coarseGradient = fineGradient * nodalInjection := by
  ext i j
  suffices ∀ j, (inject * coarseGradient) i j = (fineGradient * nodalInjection) i j from this j
  fin_cases i <;> decide +kernel

/-- A closed, period-one coarse field orthogonal in the electric mass to nodal gradients. -/
def coarseHarmonic : Mat 16 1 := (1 / 64192966059 : ℚ) •
  !![18354666880; -16321350781; 9464221796; -8597079243; 15173432021; -8890445084;
    7906549774; 14343516377; -7266882247; 7073098752; -7270417625; 7724271538;
    16796994858; -18061301039; 14339980999; 14994689163]

/-- The fine closed, period-one field for the fine electric mass. -/
def fineHarmonic : Mat 18 1 := (1 / 321825495363 : ℚ) •
  !![-83041195685; 48468662404; -43846061283; 48181774048; 75006495037; -43304671996;
    38958972158; -43591560352; 72004470241; -36047522879; 35365493760; -36638976481;
    39195134402; 82263644154; -92314723687; -286888356; 71413016639; 75834110883]

def coarseHarmonicEnergy : ℚ := 1020047488 / 21397655353
def fineHarmonicEnergy : ℚ := 5100237440 / 107275165121

def coarseAmplitude : Mat 1 16 := (1 / 286888356 : ℚ) •
  !![143395835, -93416502, 73230979, -123210312, 103550230, -62367664, 102213269, 110517168,
    -100450250, 93483312, -96489582, 113590248, 81124857, -70261542, 82887876, 79881606]

def rawDetailRow : Mat 1 2 := !![1 / 4, 1 / 8]
def harmonicDetailRow : Mat 1 2 := !![9 / 40, 3 / 20]

def fineAmplitude : Mat 1 18 := coarseAmplitude * coarsen + harmonicDetailRow * extract

private theorem coarse_harmonic_incidence :
    coarseCurl * coarseHarmonic = 0 ∧ period * coarseHarmonic = 1 ∧
      coarseAmplitude * coarseHarmonic = 1 ∧ coarseAmplitude * coarseGradient = 0 := by
  decide +kernel

private theorem fine_harmonic_incidence :
    fineCurl * fineHarmonic = 0 ∧ finePeriod * fineHarmonic = 1 ∧
      fineAmplitude * fineHarmonic = 1 ∧ fineAmplitude * fineGradient = 0 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem coarse_amplitude_mass_row :
    coarseHarmonicᵀ * coarseMass = coarseHarmonicEnergy • coarseAmplitude := by
  calc
    _ = ∑ f, (coarseHarmonicᵀ * (cellGather f)ᵀ) * factoredCellGram f * cellGather f := by
      rw [coarse_mass_factor, Matrix.mul_sum]
      simp only [pullback, Matrix.mul_assoc]
    _ = _ := by decide +kernel

private theorem fine_harmonic_coordinates :
    coarsen * fineHarmonic = (fineHarmonicEnergy / coarseHarmonicEnergy) • coarseHarmonic ∧
      (extract * fineHarmonic)ᵀ * detailMetric = fineHarmonicEnergy • harmonicDetailRow := by
  decide +kernel

theorem fine_amplitude_mass_row :
    fineHarmonicᵀ * fineMass = fineHarmonicEnergy • fineAmplitude := by
  have coarsePart : (coarsen * fineHarmonic)ᵀ * coarseMass = fineHarmonicEnergy • coarseAmplitude := by
    rw [fine_harmonic_coordinates.1, transpose_smul, smul_mul, coarse_amplitude_mass_row, smul_smul]
    congr 1
    decide +kernel
  calc
    _ = (coarsen * fineHarmonic)ᵀ * coarseMass * coarsen +
        (extract * fineHarmonic)ᵀ * detailMetric * extract := by
      simp only [fine_mass_split, pullback, transpose_mul, Matrix.mul_add, Matrix.mul_assoc]
    _ = _ := by
      rw [coarsePart, fine_harmonic_coordinates.2, smul_mul, smul_mul, ← smul_add, fineAmplitude]

private theorem column_energy {n : ℕ} (M : Mat n n) (h : Mat n 1) :
    squaredEnergy M (h.col 0) = (hᵀ * M * h) 0 0 := by
  rw [Matrix.mul_assoc]
  rfl

private theorem harmonic_energy :
    squaredEnergy coarseMass (coarseHarmonic.col 0) = coarseHarmonicEnergy ∧
      squaredEnergy fineMass (fineHarmonic.col 0) = fineHarmonicEnergy := by
  constructor
  · rw [column_energy, coarse_amplitude_mass_row, smul_mul, coarse_harmonic_incidence.2.2.1]
    simp
  · rw [column_energy, fine_amplitude_mass_row, smul_mul, fine_harmonic_incidence.2.2.1]
    simp

theorem harmonic_representatives :
    coarseCurl * coarseHarmonic = 0 ∧ period * coarseHarmonic = 1 ∧
      coarseHarmonicᵀ * coarseMass * coarseGradient = 0 ∧
      squaredEnergy coarseMass (coarseHarmonic.col 0) = coarseHarmonicEnergy ∧
    fineCurl * fineHarmonic = 0 ∧ finePeriod * fineHarmonic = 1 ∧
      fineHarmonicᵀ * fineMass * fineGradient = 0 ∧
      squaredEnergy fineMass (fineHarmonic.col 0) = fineHarmonicEnergy := by
  refine ⟨coarse_harmonic_incidence.1, coarse_harmonic_incidence.2.1, ?_, harmonic_energy.1,
    fine_harmonic_incidence.1, fine_harmonic_incidence.2.1, ?_, harmonic_energy.2⟩
  · rw [coarse_amplitude_mass_row, smul_mul, coarse_harmonic_incidence.2.2.2, smul_zero]
  · rw [fine_amplitude_mass_row, smul_mul, fine_harmonic_incidence.2.2.2, smul_zero]

def writer (row : Mat 1 2) : Mat 16 18 := coarsen + coarseHarmonic * row * extract

def rawWriter : Mat 16 18 := writer rawDetailRow
def harmonicWriter : Mat 16 18 := writer harmonicDetailRow

theorem writer_reproduces (row : Mat 1 2) : writer row * inject = 1 := by
  simp only [writer, Matrix.add_mul, coarsen_reproduces, Matrix.mul_assoc,
    detail_coordinates.2.2.1, Matrix.mul_zero, add_zero]

theorem writer_curl (row : Mat 1 2) : coarseCurl * writer row = sumFlux * fineCurl := by
  rw [writer, Matrix.mul_add, coarsen_curl, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    coarse_harmonic_incidence.1, Matrix.zero_mul, Matrix.zero_mul, add_zero]

theorem writer_gauss (row : Mat 1 2) :
    coarseGradientᵀ * coarseMass * writer row = (fineGradient * nodalInjection)ᵀ * fineMass := by
  have harmonicGauss : coarseGradientᵀ * coarseMass * coarseHarmonic = 0 := by
    simpa only [transpose_mul, transpose_transpose, coarse_mass_symmetric, Matrix.mul_assoc,
      transpose_zero] using congrArg Matrix.transpose harmonic_representatives.2.2.1
  rw [← injected_nodal_tests, transpose_mul, writer, Matrix.mul_add, Matrix.mul_assoc coarseGradientᵀ,
    coarsen_adjoint, ← Matrix.mul_assoc coarseGradientᵀ, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, harmonicGauss, Matrix.zero_mul, Matrix.zero_mul, add_zero]

theorem raw_writer_period : period * rawWriter = finePeriod := by
  rw [rawWriter, writer, coarsen, Matrix.mul_add, Matrix.mul_add, ← period_nested,
    ← Matrix.mul_assoc period projected, projected_period, ← Matrix.mul_assoc period,
    ← Matrix.mul_assoc period, coarse_harmonic_incidence.2.1, Matrix.one_mul,
    add_assoc, ← Matrix.add_mul]
  have cancel : (!![-1 / 4, -1 / 8] : Mat 1 2) + rawDetailRow = 0 := by decide +kernel
  rw [cancel, Matrix.zero_mul, add_zero]

theorem harmonic_writer_amplitude : coarseAmplitude * harmonicWriter = fineAmplitude := by
  rw [harmonicWriter, writer, Matrix.mul_add, ← Matrix.mul_assoc coarseAmplitude,
    ← Matrix.mul_assoc coarseAmplitude, coarse_harmonic_incidence.2.2.1, Matrix.one_mul, fineAmplitude]

theorem amplitude_injects : fineAmplitude * inject = coarseAmplitude := by
  rw [← harmonic_writer_amplitude, Matrix.mul_assoc, harmonicWriter, writer_reproduces, Matrix.mul_one]

structure State (e b : ℕ) where
  electric : Fin e → ℚ
  magnetic : Fin b → ℚ

def midpoint {n : ℕ} (u v : Fin n → ℚ) : Fin n → ℚ := (1 / 2 : ℚ) • (u + v)

/-- Unloaded Ampère and Faraday at the midpoint, in original edge and flux coordinates. -/
def VacuumMidpoint (h : ℚ) (before after : State 18 9) : Prop :=
  fineMass *ᵥ (after.electric - before.electric) =
    h • (fineCurlᵀ *ᵥ (fineMagnetic *ᵥ midpoint before.magnetic after.magnetic)) ∧
  after.magnetic - before.magnetic = -h • (fineCurl *ᵥ midpoint before.electric after.electric)

def applyWriter (row : Mat 1 2) (u : State 18 9) : State 16 8 :=
  ⟨writer row *ᵥ u.electric, sumFlux *ᵥ u.magnetic⟩

def fineSquaredEnergy (u : State 18 9) : ℚ :=
  squaredEnergy fineMass u.electric + squaredEnergy fineMagnetic u.magnetic

def coarseSquaredEnergy (u : State 16 8) : ℚ :=
  squaredEnergy coarseMass u.electric + squaredEnergy coarseMagnetic u.magnetic

/-- The original coarse energy vanishes only at the zero state. -/
theorem coarse_squared_energy_eq_zero {u : State 16 8} (energy : coarseSquaredEnergy u = 0) :
    u = ⟨0, 0⟩ := by
  obtain ⟨e, b⟩ := u
  change squaredEnergy coarseMass e + squaredEnergy coarseMagnetic b = 0 at energy
  have magneticPositive : coarseMagnetic.PosDef := by
    apply PosDef.diagonal
    decide +kernel
  have magneticNonnegative : 0 ≤ squaredEnergy coarseMagnetic b := by
    simpa only [squaredEnergy, star_trivial] using
      magneticPositive.posSemidef.dotProduct_mulVec_nonneg b
  have electricZero : e = 0 := by
    by_contra nonzero
    exact (add_pos_of_pos_of_nonneg (coarse_electric_energy_pos nonzero) magneticNonnegative).ne'
      energy
  subst e
  simp only [squaredEnergy, mulVec_zero, dotProduct_zero, zero_add] at energy
  have magneticZero : b = 0 := by
    by_contra nonzero
    have positive := magneticPositive.dotProduct_mulVec_pos nonzero
    rw [star_trivial, energy] at positive
    exact (lt_irrefl 0) positive
  rw [magneticZero]

theorem writer_observations (row : Mat 1 2) (u : State 18 9) :
    coarseCurl *ᵥ (applyWriter row u).electric = sumFlux *ᵥ (fineCurl *ᵥ u.electric) ∧
      (applyWriter row u).magnetic = sumFlux *ᵥ u.magnetic ∧
      (coarseGradientᵀ * coarseMass) *ᵥ (applyWriter row u).electric =
        ((fineGradient * nodalInjection)ᵀ * fineMass) *ᵥ u.electric := by
  simp only [applyWriter, mulVec_mulVec, writer_curl, writer_gauss, and_self]

private theorem pairing_swap {n : ℕ} (H : Mat n n) (symm : Hᵀ = H) (u v : Fin n → ℚ) :
    u ⬝ᵥ (H *ᵥ v) = v ⬝ᵥ (H *ᵥ u) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, symm, dotProduct_comm]

private theorem energy_difference {n : ℕ} (H : Mat n n) (symm : Hᵀ = H) (u v : Fin n → ℚ) :
    squaredEnergy H v - squaredEnergy H u = (u + v) ⬝ᵥ (H *ᵥ (v - u)) := by
  simp only [squaredEnergy, mulVec_sub, add_dotProduct, dotProduct_sub, pairing_swap H symm u v]
  ring

private theorem twice_midpoint {n : ℕ} (u v : Fin n → ℚ) : (2 : ℚ) • midpoint u v = u + v := by
  norm_num [midpoint, smul_smul]

/-- Adjoint exchange between the two midpoint equations conserves the original squared energy. -/
theorem vacuum_midpoint_energy {h : ℚ} {before after : State 18 9}
    (step : VacuumMidpoint h before after) : fineSquaredEnergy after = fineSquaredEnergy before := by
  apply sub_eq_zero.mp
  unfold fineSquaredEnergy
  calc
    _ = (squaredEnergy fineMass after.electric - squaredEnergy fineMass before.electric) +
          (squaredEnergy fineMagnetic after.magnetic - squaredEnergy fineMagnetic before.magnetic) := by ring
    _ = _ := by
      rw [energy_difference fineMass fine_mass_symmetric,
        energy_difference fineMagnetic fine_magnetic_symmetric,
        ← twice_midpoint before.electric after.electric, ← twice_midpoint before.magnetic after.magnetic,
        step.1, step.2]
      simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_mulVec, vecMul_transpose,
        pairing_swap fineMagnetic fine_magnetic_symmetric (midpoint before.magnetic after.magnetic)]
      ring

/-- Two midpoint steps from the same starting state differ by a step from zero. -/
theorem vacuum_midpoint_difference {h : ℚ} {before left right : State 18 9}
    (first : VacuumMidpoint h before left) (second : VacuumMidpoint h before right) :
    VacuumMidpoint h ⟨0, 0⟩ ⟨left.electric - right.electric, left.magnetic - right.magnetic⟩ := by
  unfold VacuumMidpoint at first second ⊢
  constructor
  · simpa only [midpoint, sub_zero, zero_add, ← mulVec_sub, ← smul_sub,
      sub_sub_sub_cancel_right, add_sub_add_left_eq_sub] using
      congrArg₂ (· - ·) first.1 second.1
  · simpa only [midpoint, sub_zero, zero_add, ← mulVec_sub, ← smul_sub,
      sub_sub_sub_cancel_right, add_sub_add_left_eq_sub] using
      congrArg₂ (· - ·) first.2 second.2

/-- A fine midpoint check on an injected arrival determines the coarse endpoint uniquely. -/
theorem injected_vacuum_midpoint_unique {h : ℚ} {before : State 18 9} {left right : State 16 8}
    (first : VacuumMidpoint h before ⟨inject *ᵥ left.electric, injectFlux *ᵥ left.magnetic⟩)
    (second : VacuumMidpoint h before ⟨inject *ᵥ right.electric, injectFlux *ᵥ right.magnetic⟩) :
    left = right := by
  have energy := vacuum_midpoint_energy (vacuum_midpoint_difference first second)
  have zero : fineSquaredEnergy ⟨0, 0⟩ = 0 := by simp [fineSquaredEnergy, squaredEnergy]
  rw [zero, fineSquaredEnergy] at energy
  simp only [← mulVec_sub] at energy
  rw [← squaredEnergy_pullback inject, injection_isometry,
    ← squaredEnergy_pullback injectFlux, magnetic_assembly.1] at energy
  have difference := coarse_squared_energy_eq_zero
    (u := ⟨left.electric - right.electric, left.magnetic - right.magnetic⟩) energy
  cases left
  cases right
  simpa only [State.mk.injEq, sub_eq_zero] using difference

/-- A closed test field annihilates the transpose-curl Ampère increment. -/
theorem vacuum_midpoint_closed_pairing {k : ℕ} (test : Mat 18 k) (closed : fineCurl * test = 0)
    {h : ℚ} {before after : State 18 9} (step : VacuumMidpoint h before after) :
    (testᵀ * fineMass) *ᵥ after.electric = (testᵀ * fineMass) *ᵥ before.electric := by
  have closedTranspose : testᵀ * fineCurlᵀ = 0 := by
    rw [← transpose_mul, closed, transpose_zero]
  have zero : (testᵀ * fineMass) *ᵥ (after.electric - before.electric) = 0 := by
    rw [← mulVec_mulVec, step.1, mulVec_smul, mulVec_mulVec, closedTranspose, zero_mulVec, smul_zero]
  rwa [mulVec_sub, sub_eq_zero] at zero

theorem vacuum_midpoint_amplitude {h : ℚ} {before after : State 18 9}
    (step : VacuumMidpoint h before after) : fineAmplitude *ᵥ after.electric =
      fineAmplitude *ᵥ before.electric := by
  have amplitude := vacuum_midpoint_closed_pairing fineHarmonic fine_harmonic_incidence.1 step
  rw [fine_amplitude_mass_row, smul_mulVec, smul_mulVec] at amplitude
  exact (smul_right_injective (Fin 1 → ℚ) (by norm_num [fineHarmonicEnergy])) amplitude

theorem writer_time_gauss (row : Mat 1 2) {h : ℚ} {before after : State 18 9}
    (step : VacuumMidpoint h before after) :
    (coarseGradientᵀ * coarseMass) *ᵥ (applyWriter row after).electric =
      ((fineGradient * nodalInjection)ᵀ * fineMass) *ᵥ before.electric := by
  have closedGradient : fineCurl * fineGradient = 0 := by decide +kernel
  have closedTest : fineCurl * (fineGradient * nodalInjection) = 0 := by
    rw [← Matrix.mul_assoc, closedGradient, Matrix.zero_mul]
  exact (writer_observations row after).2.2.trans
    (vacuum_midpoint_closed_pairing _ closedTest step)

theorem harmonic_time_amplitude {h : ℚ} {before after : State 18 9}
    (step : VacuumMidpoint h before after) :
    coarseAmplitude *ᵥ (applyWriter harmonicDetailRow after).electric =
      fineAmplitude *ᵥ before.electric := by
  change coarseAmplitude *ᵥ (harmonicWriter *ᵥ after.electric) = _
  rw [mulVec_mulVec, harmonic_writer_amplitude, vacuum_midpoint_amplitude step]

def rawExcess : ℚ := 3155771916 / 1134075733709
def harmonicExcess : ℚ := 286888356 / 106988276765

theorem harmonic_excess_lt_raw : harmonicExcess < rawExcess := by decide +kernel

private theorem energy_add_mass {n : ℕ} (A B : Mat n n) (x : Fin n → ℚ) :
    squaredEnergy (A + B) x = squaredEnergy A x + squaredEnergy B x := by
  simp only [squaredEnergy, add_mulVec, dotProduct_add]

private theorem energy_sub_mass {n : ℕ} (A B : Mat n n) (x : Fin n → ℚ) :
    squaredEnergy (A - B) x = squaredEnergy A x - squaredEnergy B x := by
  simp only [squaredEnergy, sub_mulVec, dotProduct_sub]

private theorem energy_scale_mass {n : ℕ} (A : Mat n n) (k : ℚ) (x : Fin n → ℚ) :
    squaredEnergy (k • A) x = k * squaredEnergy A x := by
  simp only [squaredEnergy, smul_mulVec, dotProduct_smul, smul_eq_mul]

private theorem energy_add_scaled {n : ℕ} (H : Mat n n) (symm : Hᵀ = H)
    (u v : Fin n → ℚ) (k : ℚ) :
    squaredEnergy H (u + k • v) = squaredEnergy H u + 2 * k * (u ⬝ᵥ (H *ᵥ v)) +
      k ^ 2 * squaredEnergy H v := by
  simp only [squaredEnergy, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, pairing_swap H symm v u]
  ring

private def detailSlack (row : Mat 1 2) (budget : ℚ) : Mat 2 2 :=
  budget • detailMetric - coarseHarmonicEnergy • pullback row (1 : Mat 1 1)

private theorem raw_slack : (detailSlack rawDetailRow rawExcess).PosSemidef := by
  have factor : detailSlack rawDetailRow rawExcess =
      pullback (!![1, -13 / 7] : Mat 1 2) (diagonal (fun _ => 390486929 / 1134075733709)) := by
    decide +kernel
  rw [factor]
  exact pullback_psd _ (Matrix.PosSemidef.diagonal (fun _ => by norm_num))

private theorem harmonic_slack : (detailSlack harmonicDetailRow harmonicExcess).PosSemidef := by
  have factor : detailSlack harmonicDetailRow harmonicExcess =
      pullback (!![1, -1] : Mat 1 2) (diagonal (fun _ => 422363413 / 534941383825)) := by
    decide +kernel
  rw [factor]
  exact pullback_psd _ (Matrix.PosSemidef.diagonal (fun _ => by norm_num))

private theorem writer_vec (row : Mat 1 2) (x : Fin 18 → ℚ) :
    writer row *ᵥ x = coarsen *ᵥ x + (row *ᵥ (extract *ᵥ x)) 0 • coarseHarmonic.col 0 := by
  rw [writer, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  congr 1
  funext i
  simp [Matrix.mulVec, dotProduct, mul_comm]

private theorem writer_gain {row : Mat 1 2} {budget : ℚ} (positive : 0 < budget)
    (slack : (detailSlack row budget).PosSemidef) (x : Fin 18 → ℚ) :
    squaredEnergy coarseMass (writer row *ᵥ x) ≤ (1 + budget) * squaredEnergy fineMass x := by
  let u := coarsen *ᵥ x
  let d := extract *ᵥ x
  let s := (row *ᵥ d) 0
  have inputEnergy : squaredEnergy fineMass x = squaredEnergy coarseMass u + squaredEnergy detailMetric d := by
    rw [fine_mass_split, energy_add_mass, squaredEnergy_pullback, squaredEnergy_pullback]
  have detailNonnegative : 0 ≤ budget * squaredEnergy detailMetric d - coarseHarmonicEnergy * s ^ 2 := by
    have difference : squaredEnergy (detailSlack row budget) d =
        budget * squaredEnergy detailMetric d - coarseHarmonicEnergy * s ^ 2 := by
      rw [detailSlack, energy_sub_mass, energy_scale_mass, energy_scale_mass, squaredEnergy_pullback]
      simp [squaredEnergy, s, dotProduct, pow_two]
    rw [← difference, squaredEnergy]
    simpa only [star_trivial] using slack.dotProduct_mulVec_nonneg d
  have coarseNonnegative : 0 ≤ squaredEnergy coarseMass (u + (-s / budget) • coarseHarmonic.col 0) := by
    simpa only [squaredEnergy, star_trivial] using coarse_mass_psd.dotProduct_mulVec_nonneg _
  have completedSquare :
      (1 + budget) * (squaredEnergy coarseMass u + squaredEnergy detailMetric d) -
        squaredEnergy coarseMass (u + s • coarseHarmonic.col 0) =
      budget * squaredEnergy coarseMass (u + (-s / budget) • coarseHarmonic.col 0) +
        ((1 + budget) / budget) * (budget * squaredEnergy detailMetric d - coarseHarmonicEnergy * s ^ 2) := by
    simp only [energy_add_scaled coarseMass coarse_mass_symmetric, harmonic_energy.1]
    field_simp
    ring
  apply sub_nonneg.mp
  rw [inputEnergy, writer_vec]
  change 0 ≤ (1 + budget) * (squaredEnergy coarseMass u + squaredEnergy detailMetric d) -
    squaredEnergy coarseMass (u + s • coarseHarmonic.col 0)
  rw [completedSquare]
  exact add_nonneg (mul_nonneg positive.le coarseNonnegative)
    (mul_nonneg (div_nonneg (by positivity) positive.le) detailNonnegative)

private theorem magnetic_rational_gain (b : Fin 9 → ℚ) :
    squaredEnergy coarseMagnetic (sumFlux *ᵥ b) ≤ squaredEnergy fineMagnetic b := by
  have realBound := magnetic_unit_gain (realVec b)
  rw [realMat_mulVec, squaredEnergy_realVec, squaredEnergy_realVec] at realBound
  exact_mod_cast realBound

private theorem magnetic_rational_nonnegative (b : Fin 9 → ℚ) : 0 ≤ squaredEnergy fineMagnetic b := by
  have weights : ∀ k : Fin 9, 0 ≤ 1 / WhitneyWriteHaloControlsGeometry.area
      (WhitneyWriteHaloControlsGeometry.facePoints fine k) := by decide +kernel
  have psd : fineMagnetic.PosSemidef := Matrix.PosSemidef.diagonal weights
  simpa only [squaredEnergy, star_trivial] using psd.dotProduct_mulVec_nonneg b

private theorem time_edge_gain {row : Mat 1 2} {budget h : ℚ} (positive : 0 < budget)
    (slack : (detailSlack row budget).PosSemidef) {before after : State 18 9}
    (step : VacuumMidpoint h before after) :
    coarseSquaredEnergy (applyWriter row after) ≤ (1 + budget) * fineSquaredEnergy before := by
  have magneticBound : squaredEnergy coarseMagnetic (sumFlux *ᵥ after.magnetic) ≤
      (1 + budget) * squaredEnergy fineMagnetic after.magnetic := by
    refine (magnetic_rational_gain _).trans ?_
    apply le_mul_of_one_le_left (magnetic_rational_nonnegative _)
    linarith
  rw [← vacuum_midpoint_energy step, coarseSquaredEnergy, fineSquaredEnergy, mul_add]
  exact add_le_add (writer_gain positive slack after.electric) magneticBound

/-- The squared gain bounds apply to all rational states satisfying the midpoint equations. -/
theorem vacuum_time_edge_gains {h : ℚ} {before after : State 18 9}
    (step : VacuumMidpoint h before after) :
    coarseSquaredEnergy (applyWriter rawDetailRow after) ≤ (1 + rawExcess) * fineSquaredEnergy before ∧
      coarseSquaredEnergy (applyWriter harmonicDetailRow after) ≤ (1 + harmonicExcess) * fineSquaredEnergy before :=
  ⟨time_edge_gain (by decide +kernel) raw_slack step, time_edge_gain (by decide +kernel) harmonic_slack step⟩

private theorem mulVec_col {m n k : ℕ} (A : Mat m n) (B : Mat n k) (j : Fin k) :
    A *ᵥ B.col j = (A * B).col j := rfl

/-- The opposite unit magnetic fluxes in the two children of the split parent. -/
def childPulse : Fin 9 → ℚ := ![1, 0, 0, 0, 0, 0, 0, 0, -1]

/-- The electric increment per unit duration for this magnetic midpoint. -/
def fineWave : Fin 18 → ℚ := (1 / 53 : ℚ) •
  ![15, -12, 9, 216, 9, -12, 6, 216, -3, -3, 0, 3, -6, 18, 21, -132, 3, -9]

private theorem pulse_coordinates :
    coarsen *ᵥ fineWave = 0 ∧ extract *ᵥ fineWave = (1 / 53 : ℚ) • ![-144, 216] := by
  decide +kernel

theorem pulse_curl : fineCurl *ᵥ fineWave = (360 / 53 : ℚ) • childPulse := by decide +kernel

theorem pulse_load : fineMass *ᵥ fineWave = fineCurlᵀ *ᵥ (fineMagnetic *ᵥ childPulse) := by
  simp only [fine_mass_split, add_mulVec, pullback, ← mulVec_mulVec, pulse_coordinates.1,
    pulse_coordinates.2, mulVec_zero, zero_add]
  decide +kernel

private def pulseArrival (h : ℚ) (before : State 18 9) (b : Fin 9 → ℚ) : State 18 9 :=
  ⟨before.electric + h • fineWave, b⟩

private theorem midpoint_increment {n : ℕ} (u v : Fin n → ℚ) (h : ℚ) :
    midpoint u (u + h • v) = u + (h / 2) • v := by
  funext i
  simp only [midpoint, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

private theorem pulse_step (h : ℚ) (before : State 18 9) (bAfter : Fin 9 → ℚ)
    (bMid : midpoint before.magnetic bAfter = childPulse)
    (faraday : bAfter - before.magnetic =
      -h • (fineCurl *ᵥ before.electric + (h / 2) • (fineCurl *ᵥ fineWave))) :
    VacuumMidpoint h before (pulseArrival h before bAfter) := by
  have increment : before.electric + h • fineWave - before.electric = h • fineWave := by
    abel
  constructor
  · change fineMass *ᵥ (before.electric + h • fineWave - before.electric) = _
    rw [increment, mulVec_smul, pulse_load]
    exact congrArg (fun b => h • (fineCurlᵀ *ᵥ (fineMagnetic *ᵥ b))) bMid.symm
  · change bAfter - before.magnetic = -h • (fineCurl *ᵥ midpoint before.electric (before.electric + h • fineWave))
    rw [midpoint_increment, mulVec_add, mulVec_smul, faraday]

def seededBefore : State 18 9 :=
  ⟨inject *ᵥ coarseHarmonic.col 0, (143 / 53 : ℚ) • childPulse⟩

def seededAfter : State 18 9 := pulseArrival 1 seededBefore ((-37 / 53 : ℚ) • childPulse)

private theorem seeded_initial_curl : fineCurl *ᵥ seededBefore.electric = 0 := by
  change fineCurl *ᵥ (inject *ᵥ coarseHarmonic.col 0) = _
  rw [mulVec_mulVec, electric_incidence.2, ← mulVec_mulVec, mulVec_col,
    coarse_harmonic_incidence.1]
  have zeroColumn : (0 : Mat 8 1).col 0 = 0 := rfl
  rw [zeroColumn, mulVec_zero]

theorem seeded_midpoint : VacuumMidpoint 1 seededBefore seededAfter := by
  apply pulse_step
  · decide +kernel
  · rw [seeded_initial_curl, pulse_curl]
    decide +kernel

theorem seeded_fine_energy : fineSquaredEnergy seededAfter = 877986622020786 / 60106013886577 := by
  have magneticEnergy : squaredEnergy fineMagnetic seededBefore.magnetic = 40898 / 2809 := by
    decide +kernel
  rw [vacuum_midpoint_energy seeded_midpoint, fineSquaredEnergy, magneticEnergy]
  change squaredEnergy fineMass (inject *ᵥ coarseHarmonic.col 0) + _ = _
  rw [← squaredEnergy_pullback inject, injection_isometry, harmonic_energy.1]
  decide +kernel

private theorem nested_period : finePeriod * inject = period := by
  rw [period_nested, Matrix.mul_assoc, detail_coordinates.1, Matrix.mul_one]

theorem seeded_fine_readings :
    (finePeriod *ᵥ seededAfter.electric) 0 = 44 / 53 ∧
      (fineAmplitude *ᵥ seededAfter.electric) 0 = 1 := by
  have wavePeriod : finePeriod *ᵥ fineWave = ![-9 / 53] := by decide +kernel
  constructor
  · change (finePeriod *ᵥ (inject *ᵥ coarseHarmonic.col 0 + (1 : ℚ) • fineWave)) 0 = _
    rw [mulVec_add, mulVec_mulVec, nested_period, mulVec_col, coarse_harmonic_incidence.2.1,
      mulVec_smul, one_smul, wavePeriod]
    decide +kernel
  · rw [vacuum_midpoint_amplitude seeded_midpoint]
    change (fineAmplitude *ᵥ (inject *ᵥ coarseHarmonic.col 0)) 0 = _
    rw [mulVec_mulVec, amplitude_injects, mulVec_col, coarse_harmonic_incidence.2.2.1]
    decide +kernel

private theorem writer_on_pulse :
    writer rawDetailRow *ᵥ fineWave = (-9 / 53 : ℚ) • coarseHarmonic.col 0 ∧
      writer harmonicDetailRow *ᵥ fineWave = 0 := by
  simp only [writer_vec, pulse_coordinates.1, pulse_coordinates.2, zero_add]
  decide +kernel

theorem seeded_coarse_fields :
    (applyWriter rawDetailRow seededAfter).electric = (44 / 53 : ℚ) • coarseHarmonic.col 0 ∧
      (applyWriter harmonicDetailRow seededAfter).electric = coarseHarmonic.col 0 ∧
      ∀ row, (applyWriter row seededAfter).magnetic = 0 := by
  have transfer (row : Mat 1 2) : (applyWriter row seededAfter).electric =
      coarseHarmonic.col 0 + writer row *ᵥ fineWave := by
    change writer row *ᵥ (inject *ᵥ coarseHarmonic.col 0 + (1 : ℚ) • fineWave) = _
    rw [one_smul, mulVec_add, mulVec_mulVec, writer_reproduces, one_mulVec]
  refine ⟨?_, by rw [transfer, writer_on_pulse.2, add_zero], ?_⟩
  · rw [transfer, writer_on_pulse.1]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · intro row
    change sumFlux *ᵥ seededAfter.magnetic = 0
    decide +kernel

theorem seeded_coarse_readings :
    (period *ᵥ (applyWriter rawDetailRow seededAfter).electric) 0 = 44 / 53 ∧
      (coarseAmplitude *ᵥ (applyWriter rawDetailRow seededAfter).electric) 0 = 44 / 53 ∧
      (period *ᵥ (applyWriter harmonicDetailRow seededAfter).electric) 0 = 1 ∧
      (coarseAmplitude *ᵥ (applyWriter harmonicDetailRow seededAfter).electric) 0 = 1 := by
  rw [seeded_coarse_fields.1, seeded_coarse_fields.2.1]
  simp only [mulVec_smul, mulVec_col, coarse_harmonic_incidence.2.1, coarse_harmonic_incidence.2.2.1]
  decide +kernel

private def coarseCurlAdjustment : Mat 1 8 := (1 / 286888356 : ℚ) •
  !![143395835, 205763499, 103550230, 204000480, 110517168, 207006750, 93416502, 216626814]

theorem coarse_period_on_closed {e : Fin 16 → ℚ} (closed : coarseCurl *ᵥ e = 0) :
    coarseAmplitude *ᵥ e = period *ᵥ e := by
  have relation : coarseAmplitude = period + coarseCurlAdjustment * coarseCurl := by decide +kernel
  rw [relation, add_mulVec, ← mulVec_mulVec, closed, mulVec_zero, add_zero]

private def fineCurlAdjustment : Mat 1 9 := (1 / 5737767120 : ℚ) •
  !![2939638789, 4115269980, 2071004600, 4080009600, 2210343360, 4140135000, 1868330040,
    4332536280, 2796194611]

theorem fine_period_on_closed {e : Fin 18 → ℚ} (closed : fineCurl *ᵥ e = 0) :
    fineAmplitude *ᵥ e = finePeriod *ᵥ e := by
  have relation : fineAmplitude = finePeriod + fineCurlAdjustment * fineCurl := by decide +kernel
  rw [relation, add_mulVec, ← mulVec_mulVec, closed, mulVec_zero, add_zero]

theorem seeded_signed_curl :
    fineCurl *ᵥ seededAfter.electric = (360 / 53 : ℚ) • childPulse ∧
      sumFlux *ᵥ (fineCurl *ᵥ seededAfter.electric) = 0 := by
  have signedCurl : fineCurl *ᵥ seededAfter.electric = (360 / 53 : ℚ) • childPulse := by
    change fineCurl *ᵥ (seededBefore.electric + (1 : ℚ) • fineWave) = _
    rw [one_smul, mulVec_add, seeded_initial_curl, zero_add, pulse_curl]
  exact ⟨signedCurl, by rw [signedCurl]; decide +kernel⟩

theorem seeded_observations_incompatible (e : Fin 16 → ℚ)
    (curl : coarseCurl *ᵥ e = sumFlux *ᵥ (fineCurl *ᵥ seededAfter.electric)) :
    ¬ ((period *ᵥ e) 0 = (finePeriod *ᵥ seededAfter.electric) 0 ∧
      (coarseAmplitude *ᵥ e) 0 = (fineAmplitude *ᵥ seededAfter.electric) 0) := by
  rw [seeded_signed_curl.2] at curl
  rw [coarse_period_on_closed curl, seeded_fine_readings.1, seeded_fine_readings.2]
  rintro ⟨raw, harmonic⟩
  linarith only [raw, harmonic]

private def coarseEdgeSeed : Fin 16 → ℚ := fun e => if e = 2 then 2 else 0

def signedBefore : State 18 9 :=
  ⟨inject *ᵥ coarseEdgeSeed, (1 / 53 : ℚ) • ![360, 0, 0, 0, 0, 0, 0, 106, -466]⟩

def signedAfter : State 18 9 :=
  pulseArrival 2 signedBefore ((1 / 53 : ℚ) • ![-254, 0, 0, 0, 0, 0, 0, -106, 360])

private theorem signed_seed_curl : fineCurl *ᵥ signedBefore.electric = ![-1, 0, 0, 0, 0, 0, 0, 2, -1] := by
  change fineCurl *ᵥ (inject *ᵥ coarseEdgeSeed) = _
  rw [mulVec_mulVec, electric_incidence.2]
  decide +kernel

theorem signed_midpoint : VacuumMidpoint 2 signedBefore signedAfter := by
  apply pulse_step
  · decide +kernel
  · rw [signed_seed_curl, pulse_curl]
    decide +kernel

theorem signed_coarse_fields (row : Mat 1 2) :
    coarseCurl *ᵥ (applyWriter row signedAfter).electric = ![-2, 0, 0, 0, 0, 0, 0, 2] ∧
      (applyWriter row signedAfter).magnetic = ![2, 0, 0, 0, 0, 0, 0, -2] := by
  refine ⟨(writer_observations row signedAfter).1.trans ?_, ?_⟩
  · change sumFlux *ᵥ (fineCurl *ᵥ (signedBefore.electric + (2 : ℚ) • fineWave)) = _
    rw [mulVec_add, mulVec_smul, signed_seed_curl, pulse_curl]
    decide +kernel
  · change sumFlux *ᵥ signedAfter.magnetic = _
    decide +kernel

theorem signed_coarse_readings :
    (period *ᵥ (applyWriter rawDetailRow signedAfter).electric) 0 = -18 / 53 ∧
      (coarseAmplitude *ᵥ (applyWriter harmonicDetailRow signedAfter).electric) 0 = 73230979 / 143444178 := by
  constructor
  · change (period *ᵥ (rawWriter *ᵥ (inject *ᵥ coarseEdgeSeed + (2 : ℚ) • fineWave))) 0 = _
    rw [mulVec_mulVec, raw_writer_period, mulVec_add, mulVec_mulVec, nested_period, mulVec_smul]
    decide +kernel
  · rw [harmonic_time_amplitude signed_midpoint]
    change (fineAmplitude *ᵥ (inject *ᵥ coarseEdgeSeed)) 0 = _
    rw [mulVec_mulVec, amplitude_injects]
    decide +kernel

end Max.RemeshingWhitneyAnnulusTimeEdge

/-- info: 'Max.RemeshingWhitneyAnnulusTimeEdge.harmonic_representatives' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusTimeEdge.harmonic_representatives

/-- info: 'Max.RemeshingWhitneyAnnulusTimeEdge.writer_time_gauss' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusTimeEdge.writer_time_gauss

/-- info: 'Max.RemeshingWhitneyAnnulusTimeEdge.raw_writer_period' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusTimeEdge.raw_writer_period

/-- info: 'Max.RemeshingWhitneyAnnulusTimeEdge.harmonic_time_amplitude' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusTimeEdge.harmonic_time_amplitude

/-- info: 'Max.RemeshingWhitneyAnnulusTimeEdge.coarse_electric_energy_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusTimeEdge.coarse_electric_energy_pos

/-- info: 'Max.RemeshingWhitneyAnnulusTimeEdge.coarse_squared_energy_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusTimeEdge.coarse_squared_energy_eq_zero

/-- info: 'Max.RemeshingWhitneyAnnulusTimeEdge.vacuum_midpoint_energy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusTimeEdge.vacuum_midpoint_energy

/-- info: 'Max.RemeshingWhitneyAnnulusTimeEdge.vacuum_midpoint_difference' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusTimeEdge.vacuum_midpoint_difference

/-- info: 'Max.RemeshingWhitneyAnnulusTimeEdge.injected_vacuum_midpoint_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusTimeEdge.injected_vacuum_midpoint_unique

/-- info: 'Max.RemeshingWhitneyAnnulusTimeEdge.vacuum_time_edge_gains' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusTimeEdge.vacuum_time_edge_gains

/-- info: 'Max.RemeshingWhitneyAnnulusTimeEdge.seeded_midpoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusTimeEdge.seeded_midpoint

/-- info: 'Max.RemeshingWhitneyAnnulusTimeEdge.seeded_fine_energy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusTimeEdge.seeded_fine_energy

/-- info: 'Max.RemeshingWhitneyAnnulusTimeEdge.seeded_coarse_readings' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusTimeEdge.seeded_coarse_readings

/-- info: 'Max.RemeshingWhitneyAnnulusTimeEdge.seeded_observations_incompatible' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusTimeEdge.seeded_observations_incompatible

/-- info: 'Max.RemeshingWhitneyAnnulusTimeEdge.signed_midpoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusTimeEdge.signed_midpoint

/-- info: 'Max.RemeshingWhitneyAnnulusTimeEdge.signed_coarse_fields' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusTimeEdge.signed_coarse_fields

/-- info: 'Max.RemeshingWhitneyAnnulusTimeEdge.signed_coarse_readings' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusTimeEdge.signed_coarse_readings
