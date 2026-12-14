import Navier.Semantics.FreeSurfaceModePortCandidate

/-! Three-term air storage.

The air normal load of the gyroscopic normal form is `-m τ' - Γ J τ - Hs η + y`
with `τ` the surface normal velocity, `J` the phase turn and `y` a remainder
wind law. The gyroscopic term does no work, `⟨J τ, τ⟩ = 0`. The stiffness is the
stored weight `Hs`. With a square-integrable surface acceleration the added
mass does work `-m ⟨τ', τ⟩ = -(m / 2) (‖τ‖ ^ 2)'`, an exact derivative, and is
stored: the energy is `‖U‖ ^ 2 + Hs ‖η‖ ^ 2 + m ‖τ‖ ^ 2`, twice the physical one.
Against its kinetic part the trace constant `C₀` becomes `C₀ / (1 + m C₀)`, and
the remainder law is paid at the stored rate of that constant. -/

namespace Navier.Semantics.FreeSurfaceModeAirMass

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceModeTraction FreeSurfaceModeKineticTrace FreeSurfaceModeKineticStability
open FreeSurfaceModePortStability FreeSurfaceModePortCandidate FreeSurfaceModeSharpTrace
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative)
open FreeSurfaceModeWeakSolution (evolutionRhs)
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

/-! Gyroscopic load. -/

/-- Air normal law: the wind law minus the gyroscopic term `Γ J τ` of the
surface normal velocity `τ`. -/
def airNormal (p : Point) (k : Frequency) (Hc G β Γ : ℝ) : W p k →L[ℝ] PhaseVector :=
  windNormal p k Hc G β - Γ • phaseTurn.comp ((normalVelocityTrace p k).comp (formVelocity p k))

/-- Air normal law as a form-dual load. -/
def airLoad (p : Point) (k : Frequency) (Hc G β Γ : ℝ) : W p k →L[ℝ] StrongDual ℝ (V p k) :=
  (normalLoad p k).comp (airNormal p k Hc G β Γ)

/-- The gyroscopic term does no work on the velocity. -/
theorem gyro_work_zero (p : Point) (k : Frequency) (Hc G β Γ : ℝ) (w : W p k) :
    airLoad p k Hc G β Γ w (formVelocity p k w) = windLoad p k Hc G β w (formVelocity p k w) := by
  have turn := phaseTurn_orthogonal (normalVelocityTrace p k (formVelocity p k w))
  rw [real_inner_comm] at turn
  simp only [airLoad, airNormal, windLoad, ContinuousLinearMap.comp_apply, normalLoad_apply,
    sub_apply, smul_apply, inner_sub_left,
    inner_smul_left, turn, conj_trivial, mul_zero, sub_zero]

/-- Without the gyroscopic term the air law is the wind law. -/
theorem airLoad_zero (p : Point) (k : Frequency) (Hc G β : ℝ) :
    airLoad p k Hc G β 0 = windLoad p k Hc G β := by
  simp only [airLoad, airNormal, windLoad, zero_smul, sub_zero]

/-! Added mass in the kinetic energy. -/

/-- Trace constant against the kinetic energy with the added mass `m` stored. -/
def massTrace (C₀ m : ℝ) : ℝ := C₀ / (1 + m * C₀)

/-- The mass trace constant is positive. -/
theorem massTrace_pos {C₀ m : ℝ} (positive : 0 < C₀) (mass : 0 ≤ m) : 0 < massTrace C₀ m :=
  div_pos positive (by positivity)

/-- The added mass lowers the trace constant. -/
theorem massTrace_le {C₀ m : ℝ} (positive : 0 < C₀) (mass : 0 ≤ m) : massTrace C₀ m ≤ C₀ :=
  div_le_self positive.le (le_add_of_nonneg_right (mul_nonneg mass positive.le))

/-- Zero added mass keeps the trace constant. -/
theorem massTrace_zero (C₀ : ℝ) : massTrace C₀ 0 = C₀ := by
  rw [massTrace, zero_mul, add_zero, div_one]

/-- Energy with the stiffness `Hs` and the added mass `m` stored. -/
def massEnergy (p : Point) (k : Frequency) (m Hs : ℝ) (x : X p k) : ℝ :=
  storedEnergy p k Hs x + m * ‖normalTrace p k (velocity p k x)‖ ^ 2

/-- Kinetic, added-mass and restoring parts of the stored energy. -/
theorem massEnergy_eq (p : Point) (k : Frequency) (m Hs : ℝ) (x : X p k) :
    massEnergy p k m Hs x =
      ‖velocity p k x‖ ^ 2 + m * ‖normalTrace p k (velocity p k x)‖ ^ 2 +
        (restoringWeight p k + Hs) * ‖physicalHeight p k x‖ ^ 2 := by
  rw [massEnergy, storedEnergy_eq]
  ring

/-- Zero added mass gives the stored energy of the weight `Hs`. -/
theorem massEnergy_zero (p : Point) (k : Frequency) (Hs : ℝ) (x : X p k) :
    massEnergy p k 0 Hs x = storedEnergy p k Hs x := by
  rw [massEnergy, zero_mul, add_zero]

/-- The trace bound against the kinetic energy with the added mass stored. -/
theorem mass_trace_le (p : Point) (k : Frequency) {C₀ m : ℝ} (positive : 0 < C₀) (mass : 0 ≤ m)
    (trace : ∀ v : H p k, ‖normalTrace p k v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2) (v : H p k) :
    ‖normalTrace p k v‖ ^ 2 ≤ massTrace C₀ m * (‖v‖ ^ 2 + m * ‖normalTrace p k v‖ ^ 2) := by
  have denominator : 0 < 1 + m * C₀ := by positivity
  rw [massTrace, div_mul_eq_mul_div, le_div_iff₀ denominator]
  nlinarith [trace v]

/-- The sharp finite-depth instance. -/
theorem mass_trace_sharp_le (p : Point) (k : Frequency) {m : ℝ} (mass : 0 ≤ m) (v : H p k) :
    ‖normalTrace p k v‖ ^ 2 ≤
      massTrace (sharpTraceConstant p k) m * (‖v‖ ^ 2 + m * ‖normalTrace p k v‖ ^ 2) :=
  mass_trace_le p k (sharpTraceConstant_pos p k) mass (normalTrace_sharp_norm_sq_le p k) v

/-- Upper norm-equivalence constant of the energy with the added mass stored.
The lower one is `reactiveFloor`: the added mass only raises the energy. -/
def massCeiling (p : Point) (k : Frequency) (C₀ m Hs : ℝ) : ℝ :=
  max (1 + m * C₀) ((restoringWeight p k + Hs) / restoringWeight p k)

/-- Zero added mass gives the reactive ceiling. -/
theorem massCeiling_zero (p : Point) (k : Frequency) (C₀ Hs : ℝ) :
    massCeiling p k C₀ 0 Hs = reactiveCeiling p k Hs := by
  rw [massCeiling, reactiveCeiling, zero_mul, add_zero]

/-- Lower norm equivalence at the reactive floor. -/
theorem massEnergy_lower (p : Point) (k : Frequency) {m Hs : ℝ} (mass : 0 ≤ m)
    (floor : 0 < restoringWeight p k + Hs) (x : X p k) :
    reactiveFloor p k Hs * ‖x‖ ^ 2 ≤ massEnergy p k m Hs x :=
  (storedEnergy_lower p k floor x).trans
    (le_add_of_nonneg_right (mul_nonneg mass (sq_nonneg _)))

/-- Upper norm equivalence at the mass ceiling. -/
theorem massEnergy_upper (p : Point) (k : Frequency) {C₀ m : ℝ} (mass : 0 ≤ m)
    (trace : ∀ v : H p k, ‖normalTrace p k v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2) (Hs : ℝ) (x : X p k) :
    massEnergy p k m Hs x ≤ massCeiling p k C₀ m Hs * ‖x‖ ^ 2 := by
  have weight := restoringWeight_pos p k
  have kinetic : 1 + m * C₀ ≤ massCeiling p k C₀ m Hs := le_max_left _ _
  have ratio : restoringWeight p k + Hs ≤ massCeiling p k C₀ m Hs * restoringWeight p k :=
    (div_le_iff₀ weight).mp (le_max_right _ _)
  have traced := mul_le_mul_of_nonneg_left (trace (velocity p k x)) mass
  rw [massEnergy_eq, physical_state_norm_sq]
  nlinarith [sq_nonneg ‖velocity p k x‖, sq_nonneg ‖physicalHeight p k x‖,
    mul_nonneg (sub_nonneg.2 kinetic) (sq_nonneg ‖velocity p k x‖),
    mul_nonneg (sub_nonneg.2 ratio) (sq_nonneg ‖physicalHeight p k x‖)]

/-- Work of the remainder air law against the energy with the added mass
stored. The gyroscopic term is free; the rate is the stored rate at the trace
constant `massTrace C₀ m`. -/
theorem mass_work_le (p : Point) (k : Frequency) {C₀ m : ℝ} (positive : 0 < C₀) (mass : 0 ≤ m)
    (trace : ∀ v : H p k, ‖normalTrace p k v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2)
    {Hs : ℝ} (Hc G β Γ : ℝ) (floor : 0 < restoringWeight p k + Hs) (w : W p k) :
    airLoad p k (Hc - Hs) G β Γ w (formVelocity p k w) ≤
      storedRate p k (massTrace C₀ m) Hs Hc G β * massEnergy p k m Hs (stateInclusion p k w) := by
  rw [gyro_work_zero]
  have positiveC := massTrace_pos positive mass
  set C := massTrace C₀ m with hC
  have rootC := Real.sqrt_pos.2 positiveC
  have rootSq := Real.sq_sqrt positiveC.le
  have rootR := Real.sqrt_pos.2 floor
  have rootRSq := Real.sq_sqrt floor.le
  set x := stateInclusion p k w with hx
  set τ := normalVelocityTrace p k (formVelocity p k w) with hτ
  set η := physicalHeight p k x with hη
  have traceEq : τ = normalTrace p k (velocity p k x) := by
    rw [hτ, normalVelocityTrace_inclusion, hx, stateInclusion_velocity]
  have traceBound : ‖τ‖ ^ 2 ≤ C * (‖velocity p k x‖ ^ 2 + m * ‖τ‖ ^ 2) := by
    rw [traceEq]
    exact mass_trace_le p k positive mass trace _
  have work : windLoad p k (Hc - Hs) G β w (formVelocity p k w) =
      -inner ℝ ((Hc - Hs) • η + G • phaseTurn η) τ - β * ‖τ‖ ^ 2 := by
    simp only [windLoad, windNormal, ContinuousLinearMap.comp_apply, normalLoad_apply,
      sub_apply, neg_apply, add_apply,
      smul_apply, inner_sub_left, inner_neg_left, inner_smul_left,
      real_inner_self_eq_norm_sq, conj_trivial, ← hx, ← hη, ← hτ]
  have cauchy : -inner ℝ ((Hc - Hs) • η + G • phaseTurn η) τ ≤
      Real.sqrt ((Hc - Hs) ^ 2 + G ^ 2) * ‖η‖ * ‖τ‖ := by
    have bound := abs_real_inner_le_norm ((Hc - Hs) • η + G • phaseTurn η) τ
    rw [height_response_norm] at bound
    exact (neg_le_abs _).trans bound
  set y := ‖τ‖ / Real.sqrt C with hy
  set z := Real.sqrt (restoringWeight p k + Hs) * ‖η‖ with hz
  have ySq : y ^ 2 ≤ ‖velocity p k x‖ ^ 2 + m * ‖τ‖ ^ 2 := by
    rw [hy, div_pow, rootSq]
    exact (div_le_iff₀ positiveC).mpr (by linarith)
  have zSq : z ^ 2 = (restoringWeight p k + Hs) * ‖η‖ ^ 2 := by
    rw [hz, mul_pow, rootRSq]
  have recoverτ : ‖τ‖ = y * Real.sqrt C := by
    rw [hy]
    field_simp
  have recoverη : ‖η‖ = z / Real.sqrt (restoringWeight p k + Hs) := by
    rw [hz]
    field_simp
  have quadratic := port_quadratic_le (Real.sqrt ((Hc - Hs) ^ 2 + G ^ 2) * Real.sqrt C /
    Real.sqrt (restoringWeight p k + Hs)) (β * C) z y
  have rewrite : Real.sqrt ((Hc - Hs) ^ 2 + G ^ 2) * ‖η‖ * ‖τ‖ - β * ‖τ‖ ^ 2 =
      Real.sqrt ((Hc - Hs) ^ 2 + G ^ 2) * Real.sqrt C / Real.sqrt (restoringWeight p k + Hs) *
        z * y - β * C * y ^ 2 := by
    rw [recoverη, recoverτ, mul_pow, rootSq]
    field_simp
  have rateNonneg := storedRate_nonneg p k C Hs Hc G β
  have energy : massEnergy p k m Hs x =
      ‖velocity p k x‖ ^ 2 + m * ‖τ‖ ^ 2 + (restoringWeight p k + Hs) * ‖η‖ ^ 2 := by
    rw [massEnergy_eq, ← traceEq]
  unfold storedRate at rateNonneg ⊢
  rw [work, energy, ← zSq]
  nlinarith [mul_le_mul_of_nonneg_left ySq rateNonneg]

/-- The port rate of `c √C` and `β C` grows with `C`. -/
private theorem portRate_scale_mono {c β C C' : ℝ} (nonnegative : 0 ≤ C) (order : C ≤ C') :
    portRate (c * Real.sqrt C) (β * C) ≤ portRate (c * Real.sqrt C') (β * C') := by
  have rootC := Real.sq_sqrt nonnegative
  have rootC' := Real.sq_sqrt (nonnegative.trans order)
  set S := Real.sqrt ((c * Real.sqrt C) ^ 2 + (β * C) ^ 2) with hS
  have squareS : S ^ 2 = c ^ 2 * C + β ^ 2 * C ^ 2 := by
    rw [hS, Real.sq_sqrt (by positivity), mul_pow, rootC]
    ring
  have positiveS : 0 ≤ S := Real.sqrt_nonneg _
  have lowerS : β * C ≤ S := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (c * Real.sqrt C)]
  have key : 2 * β * (S - β * C) ≤ c ^ 2 := by
    rcases le_or_gt β 0 with negative | positive
    · nlinarith [sq_nonneg c]
    · have product : (S - β * C) * (S + β * C) = c ^ 2 * C := by nlinarith
      have doubled : 2 * β * C ≤ S + β * C := by linarith
      have scaled : 2 * β * (S - β * C) * (S + β * C) ≤ c ^ 2 * (S + β * C) := by
        rw [mul_assoc, product]
        nlinarith [mul_le_mul_of_nonneg_left doubled (sq_nonneg c)]
      rcases (add_nonneg positiveS (mul_nonneg positive.le nonnegative)).eq_or_lt with zero | sum
      · have flat : S - β * C = 0 := by nlinarith [mul_nonneg positive.le nonnegative]
        rw [flat, mul_zero]
        exact sq_nonneg c
      · exact le_of_mul_le_mul_right scaled sum
  have target : S + β * (C' - C) ≤ Real.sqrt ((c * Real.sqrt C') ^ 2 + (β * C') ^ 2) := by
    apply (le_abs_self _).trans
    apply Real.abs_le_sqrt
    rw [mul_pow, rootC']
    nlinarith [mul_le_mul_of_nonneg_left key (sub_nonneg.2 order)]
  unfold portRate
  rw [← hS]
  linarith

/-- A smaller trace constant never raises the stored rate. -/
theorem storedRate_trace_mono (p : Point) (k : Frequency) {C C' : ℝ} (Hs Hc G β : ℝ)
    (nonnegative : 0 ≤ C) (order : C ≤ C') :
    storedRate p k C Hs Hc G β ≤ storedRate p k C' Hs Hc G β := by
  unfold storedRate
  rw [mul_div_right_comm, mul_div_right_comm _ (Real.sqrt C')]
  exact portRate_scale_mono nonnegative order

/-- The added mass never raises the stored rate. -/
theorem massRate_le (p : Point) (k : Frequency) {C₀ m : ℝ} (Hs Hc G β : ℝ) (positive : 0 < C₀)
    (mass : 0 ≤ m) : storedRate p k (massTrace C₀ m) Hs Hc G β ≤ storedRate p k C₀ Hs Hc G β :=
  storedRate_trace_mono p k Hs Hc G β (massTrace_pos positive mass).le (massTrace_le positive mass)

/-- The rate inequality of a checking kernel with the added mass stored, cleared
of the denominator `1 + m C₀`. -/
theorem massRate_le_of_check (p : Point) (k : Frequency) {C₀ m Hs Hc G β Z κ : ℝ}
    (positive : 0 < C₀) (mass : 0 ≤ m) (floor : 0 < restoringWeight p k + Hs)
    (response : (Hc - Hs) ^ 2 + G ^ 2 ≤ Z ^ 2)
    (shifted : 0 ≤ 2 * κ * (1 + m * C₀) + β * C₀)
    (check : Z ^ 2 * C₀ ≤ 4 * κ * (κ * (1 + m * C₀) + β * C₀) * (restoringWeight p k + Hs)) :
    storedRate p k (massTrace C₀ m) Hs Hc G β ≤ κ := by
  have denominator : 0 < 1 + m * C₀ := by positivity
  apply storedRate_le_of_check p k (massTrace_pos positive mass) floor response
  · have identity : 2 * κ + β * massTrace C₀ m =
        (2 * κ * (1 + m * C₀) + β * C₀) / (1 + m * C₀) := by
      rw [massTrace]
      field_simp
    rw [identity]
    exact div_nonneg shifted denominator.le
  · have left : Z ^ 2 * massTrace C₀ m = Z ^ 2 * C₀ / (1 + m * C₀) := by
      rw [massTrace]
      ring
    have right : 4 * κ * (κ + β * massTrace C₀ m) * (restoringWeight p k + Hs) =
        4 * κ * (κ * (1 + m * C₀) + β * C₀) * (restoringWeight p k + Hs) / (1 + m * C₀) := by
      rw [massTrace]
      field_simp
    rw [left, right]
    exact div_le_div_of_nonneg_right check denominator.le

/-! Added-mass load. -/

/-- The surface normal velocity of the state is the primitive of a
square-integrable `α` on `[a, b]`: its time derivative in the sense the
added-mass work identity needs. A weak solution does not supply it. -/
def SurfaceVelocityH1 (p : Point) (k : Frequency) (a b : ℝ) (U : ℝ → X p k)
    (α : ℝ → PhaseVector) : Prop :=
  MemLp α 2 (timeMeasure a b) ∧
    ∀ t ∈ Icc a b, normalTrace p k (velocity p k (U t)) =
      normalTrace p k (velocity p k (U a)) + ∫ y in a..t, α y

/-- A classical derivative continuous up to the ends gives the premise. -/
theorem surfaceVelocityH1_of_hasDerivAt (p : Point) (k : Frequency) {a b : ℝ}
    {U : ℝ → X p k} {α : ℝ → PhaseVector} (continuousU : ContinuousOn U (Icc a b))
    (derivative : ∀ t ∈ Ioo a b,
      HasDerivAt (fun s => normalTrace p k (velocity p k (U s))) (α t) t)
    (continuousα : ContinuousOn α (Icc a b)) : SurfaceVelocityH1 p k a b U α := by
  have continuousτ : ContinuousOn (fun s => normalTrace p k (velocity p k (U s))) (Icc a b) :=
    (normalTrace p k).continuous.comp_continuousOn
      ((velocity p k).continuous.comp_continuousOn continuousU)
  refine ⟨?_, fun t ht => ?_⟩
  · obtain ⟨bound, bounded⟩ := isCompact_Icc.exists_bound_of_continuousOn continuousα
    apply MemLp.of_bound (continuousα.aestronglyMeasurable measurableSet_Icc) bound
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact bounded s hs
  · have sub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
    have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (continuousτ.mono sub)
      (fun s hs => derivative s ⟨hs.1, hs.2.trans_le ht.2⟩)
      ((continuousα.mono sub).intervalIntegrable_of_Icc ht.1)
    rw [ftc]
    abel

/-- Added-mass load `-m α` of the surface acceleration `α`. -/
def addedMassLoad (p : Point) (k : Frequency) (m : ℝ) (α : ℝ → PhaseVector) (t : ℝ) :
    StrongDual ℝ (V p k) :=
  -m • normalLoad p k (α t)

/-- A square-integrable acceleration gives a square-integrable load. -/
theorem addedMassLoad_memL2 (p : Point) (k : Frequency) {a b : ℝ} (m : ℝ) {α : ℝ → PhaseVector}
    (hα : MemLp α 2 (timeMeasure a b)) : MemLp (addedMassLoad p k m α) 2 (timeMeasure a b) :=
  ((normalLoad p k).comp_memLp' hα).const_smul (-m)

/-- Square of a primitive of an integrable function. -/
private theorem square_primitive {s x : ℝ} (order : s ≤ x) {f φ : ℝ → ℝ}
    (integrable : IntervalIntegrable φ volume s x)
    (primitive : ∀ y ∈ Icc s x, f y = f s + ∫ z in s..y, φ z) :
    f x ^ 2 - f s ^ 2 = 2 * ∫ y in s..x, f y * φ y := by
  let F : ℝ → ℝ := fun y => f s + ∫ z in s..y, φ z
  have absolute : AbsolutelyContinuousOnInterval F s x :=
    (contDiffOn_const (c := f s)).absolutelyContinuousOnInterval.fun_add
      (integrable.absolutelyContinuousOnInterval_intervalIntegral (c := s) (by simp))
  have parts := absolute.integral_deriv_mul_eq_sub absolute
  have derivative : ∀ᵐ y, y ∈ uIoc s x →
      deriv F y * F y + F y * deriv F y = 2 * (f y * φ y) := by
    filter_upwards [integrable.ae_hasDerivAt_integral] with y hy member
    have inside : y ∈ uIcc s x := uIoc_subset_uIcc member
    have slope : deriv F y = φ y := ((hy inside s (by simp)).const_add (f s)).deriv
    have same : F y = f y := by
      rw [uIcc_of_le order] at inside
      exact (primitive y inside).symm
    rw [slope, same]
    ring
  rw [intervalIntegral.integral_congr_ae derivative, intervalIntegral.integral_const_mul] at parts
  have atX : F x = f x := (primitive x ⟨order, le_rfl⟩).symm
  have atS : F s = f s := by simp [F]
  rw [atX, atS] at parts
  rw [sq, sq]
  linarith

/-- Phase component as a functional. -/
private def phase (i : Fin 2) : PhaseVector →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i

private theorem phase_apply (i : Fin 2) (v : PhaseVector) : phase i v = v i := rfl

private theorem phase_intervalIntegrable {s x : ℝ} {α : ℝ → PhaseVector}
    (integrable : IntervalIntegrable α volume s x) (i : Fin 2) :
    IntervalIntegrable (fun y => α y i) volume s x :=
  ⟨(phase i).integrable_comp integrable.1, (phase i).integrable_comp integrable.2⟩

/-- Square of a primitive in the phase plane. -/
private theorem trace_square_primitive {s x : ℝ} (order : s ≤ x) {τ α : ℝ → PhaseVector}
    (continuousτ : ContinuousOn τ (Icc s x)) (integrable : IntervalIntegrable α volume s x)
    (primitive : ∀ y ∈ Icc s x, τ y = τ s + ∫ z in s..y, α z) :
    ‖τ x‖ ^ 2 - ‖τ s‖ ^ 2 = 2 * ∫ y in s..x, inner ℝ (α y) (τ y) := by
  have component (i : Fin 2) :
      (τ x i) ^ 2 - (τ s i) ^ 2 = 2 * ∫ y in s..x, τ y i * α y i := by
    apply square_primitive order (phase_intervalIntegrable integrable i)
    intro y hy
    have inside : IntervalIntegrable α volume s y :=
      integrable.mono_set (by
        rw [uIcc_of_le order, uIcc_of_le hy.1]
        exact Icc_subset_Icc le_rfl hy.2)
    have commute := (phase i).intervalIntegral_comp_comm inside
    simp only [phase_apply] at commute
    rw [primitive y hy, PiLp.add_apply, commute]
  have continuousI (i : Fin 2) : ContinuousOn (fun y => τ y i) (uIcc s x) := by
    rw [uIcc_of_le order]
    exact (phase i).continuous.comp_continuousOn continuousτ
  have productI (i : Fin 2) : IntervalIntegrable (fun y => τ y i * α y i) volume s x :=
    (phase_intervalIntegrable integrable i).continuousOn_mul (continuousI i)
  have pairing : (fun y => inner ℝ (α y) (τ y)) = fun y => τ y 0 * α y 0 + τ y 1 * α y 1 := by
    funext y
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  rw [pairing, intervalIntegral.integral_add (productI 0) (productI 1),
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two]
  linarith [component 0, component 1]

/-- The added-mass work over `[s, x]` is the decrease of `m ‖τ‖ ^ 2`, the
stored added mass in the normalisation of `‖U‖ ^ 2`, twice the physical
energy: `∫ -m ⟨α, τ⟩` is the decrease of `m ‖τ‖ ^ 2 / 2`. -/
theorem addedMass_work_eq (p : Point) (k : Frequency) {a b : ℝ} (m : ℝ)
    {α : ℝ → PhaseVector} {u : ℝ → W p k} (U : ℝ → X p k)
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (surface : SurfaceVelocityH1 p k a b U α) :
    ∀ s ∈ Icc a b, ∀ x ∈ Icc a b, s ≤ x →
      2 * ∫ y in s..x, addedMassLoad p k m α y (formVelocity p k (u y)) =
        m * ‖normalTrace p k (velocity p k (U s))‖ ^ 2 -
          m * ‖normalTrace p k (velocity p k (U x))‖ ^ 2 := by
  intro s hs x hx order
  let τ : ℝ → PhaseVector := fun y => normalTrace p k (velocity p k (U y))
  have continuousτ : ContinuousOn τ (Icc a b) :=
    (normalTrace p k).continuous.comp_continuousOn
      ((velocity p k).continuous.comp_continuousOn continuousU)
  have small : Icc s x ⊆ Icc a b := Icc_subset_Icc hs.1 hx.2
  have integrableα : Integrable α (timeMeasure a b) := surface.1.integrable one_le_two
  have interval := intervalIntegrable_of_time integrableα hs hx
  have primitive : ∀ y ∈ Icc s x, τ y = τ s + ∫ z in s..y, α z := by
    intro y hy
    have atY := surface.2 y (small hy)
    have atS := surface.2 s hs
    have split := intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_of_time integrableα ⟨le_rfl, hs.1.trans hs.2⟩ (small hy))
      (intervalIntegrable_of_time integrableα ⟨le_rfl, hs.1.trans hs.2⟩ hs)
    change τ y = τ a + ∫ z in a..y, α z at atY
    change τ s = τ a + ∫ z in a..s, α z at atS
    rw [← split, atY, atS]
    abel
  have square := trace_square_primitive order (continuousτ.mono small) interval primitive
  have agree : (fun y => addedMassLoad p k m α y (formVelocity p k (u y)))
      =ᵐ[volume.restrict (uIoc s x)] fun y => -m * inner ℝ (α y) (τ y) := by
    have restricted : U =ᵐ[volume.restrict (uIoc s x)] fun y => stateInclusion p k (u y) :=
      ae_restrict_of_ae_restrict_of_subset
        ((uIoc_of_le order).trans_subset (Ioc_subset_Icc_self.trans small)) aeU
    filter_upwards [restricted] with y hy
    change ((-m) • normalLoad p k (α y)) (formVelocity p k (u y)) = _
    rw [smul_apply, normalLoad_apply, normalVelocityTrace_inclusion,
      ← stateInclusion_velocity, ← hy, smul_eq_mul]
  rw [intervalIntegral.integral_congr_ae_restrict agree, intervalIntegral.integral_const_mul]
  change 2 * (-m * ∫ y in s..x, inner ℝ (α y) (τ y)) = m * ‖τ s‖ ^ 2 - m * ‖τ x‖ ^ 2
  have scaled : m * (‖τ x‖ ^ 2 - ‖τ s‖ ^ 2) = m * (2 * ∫ y in s..x, inner ℝ (α y) (τ y)) := by
    rw [square]
  linarith

/-- State tube under the three-term air law and residual forcing, in the energy
with the stiffness `Hs` and the added mass `m` stored. The gyroscopic term
costs nothing; the remainder law is paid at the stored rate of the trace
constant `massTrace C₀ m`; the kinetic forcing enters at factor one. -/
theorem mass_wind_state_bound (p : Point) (k : Frequency) {a b C₀ : ℝ} (ordered : a < b)
    (positive : 0 < C₀) (trace : ∀ v : H p k, ‖normalTrace p k v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2)
    {m Hs : ℝ} (Hc G β Γ : ℝ) (mass : 0 ≤ m) (floor : 0 < restoringWeight p k + Hs)
    {u : ℝ → W p k} {h : ℝ → H p k} {r : ℝ → StrongDual ℝ (V p k)} {α : ℝ → PhaseVector}
    (U : ℝ → X p k)
    (hu : MemLp u 2 (timeMeasure a b)) (hh : MemLp h 2 (timeMeasure a b))
    (hr : MemLp r 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u
      (evolutionRhs p k (portLoad p k h r
        (fun t => airLoad p k Hc G β Γ (u t) + addedMassLoad p k m α t)) u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (surface : SurfaceVelocityH1 p k a b U α) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      Real.sqrt (massEnergy p k m Hs (U t)) ≤
        Real.exp (storedRate p k (massTrace C₀ m) Hs Hc G β * (t - s)) *
          (Real.sqrt (massEnergy p k m Hs (U s) + (1 / 2 : ℝ) * ∫ x in s..t, ‖r x‖ ^ 2) +
            ∫ x in s..t,
              Real.exp (-(storedRate p k (massTrace C₀ m) Hs Hc G β * (x - s))) * ‖h x‖) := by
  set κ := storedRate p k (massTrace C₀ m) Hs Hc G β with hκ
  have hAir : MemLp (fun t => airLoad p k Hc G β Γ (u t)) 2 (timeMeasure a b) :=
    (airLoad p k Hc G β Γ).comp_memLp' hu
  have hMass := addedMassLoad_memL2 p k m surface.1
  have hg : MemLp (fun t => airLoad p k Hc G β Γ (u t) + addedMassLoad p k m α t) 2
      (timeMeasure a b) := hAir.add hMass
  have hf := portLoad_memL2 p k hh hr hg
  let η : ℝ → PhaseVector := fun y => physicalHeight p k (U y)
  let τ : ℝ → PhaseVector := fun y => normalTrace p k (velocity p k (U y))
  let Φ : ℝ → ℝ := fun y => Hs * ‖η y‖ ^ 2 + m * ‖τ y‖ ^ 2
  have continuousη : ContinuousOn η (Icc a b) :=
    (physicalHeight p k).continuous.comp_continuousOn continuousU
  have continuousτ : ContinuousOn τ (Icc a b) :=
    (normalTrace p k).continuous.comp_continuousOn
      ((velocity p k).continuous.comp_continuousOn continuousU)
  have continuousΦ : ContinuousOn Φ (Icc a b) :=
    (continuousOn_const.mul (continuousη.norm.pow 2)).add
      (continuousOn_const.mul (continuousτ.norm.pow 2))
  have energyEq (y : ℝ) : massEnergy p k m Hs (U y) = ‖U y‖ ^ 2 + Φ y := by
    simp only [massEnergy, storedEnergy, Φ, η, τ]
    ring
  have airIntegrable : Integrable
      (fun y => airLoad p k Hc G β Γ (u y) (formVelocity p k (u y))) (timeMeasure a b) :=
    FreeSurfaceHilbertWeakEnergy.dual_action_integrable (timeMeasure a b) u
      (fun y => momentumInsert p k (airLoad p k Hc G β Γ (u y))) hu
      ((momentumInsert p k).comp_memLp' hAir)
  have massIntegrable : Integrable
      (fun y => addedMassLoad p k m α y (formVelocity p k (u y))) (timeMeasure a b) :=
    FreeSurfaceHilbertWeakEnergy.dual_action_integrable (timeMeasure a b) u
      (fun y => momentumInsert p k (addedMassLoad p k m α y)) hu
      ((momentumInsert p k).comp_memLp' hMass)
  have bound := storage_forcing_state_bound p k ordered (storedRate_nonneg _ _ _ _ _ _ _)
    U Φ hu hh hr hg weak continuousU aeU continuousΦ (by
      intro t _
      have stored := storedEnergy_eq p k Hs (U t)
      rw [storedEnergy] at stored
      change ‖velocity p k (U t)‖ ^ 2 ≤ ‖U t‖ ^ 2 + (Hs * ‖η t‖ ^ 2 + m * ‖τ t‖ ^ 2)
      nlinarith [mul_nonneg floor.le (sq_nonneg ‖physicalHeight p k (U t)‖),
        mul_nonneg mass (sq_nonneg ‖τ t‖)]) (by
      intro s hs x hx order
      have small : Icc s x ⊆ Icc a b := Icc_subset_Icc hs.1 hx.2
      have airSmall := intervalIntegrable_of_time airIntegrable hs hx
      have massSmall := intervalIntegrable_of_time massIntegrable hs hx
      have reactive : IntervalIntegrable (fun y => -Hs * inner ℝ (η y) (τ y)) volume s x :=
        (continuousOn_const.mul ((continuousη.mono small).inner
          (continuousτ.mono small))).intervalIntegrable_of_Icc order
      have stored : IntervalIntegrable (fun y => κ * (‖U y‖ ^ 2 + Φ y)) volume s x :=
        (continuousOn_const.mul (((continuousU.mono small).norm.pow 2).add
          (continuousΦ.mono small))).intervalIntegrable_of_Icc order
      have agree : U =ᵐ[volume.restrict (Icc s x)] fun y => stateInclusion p k (u y) :=
        ae_restrict_of_ae_restrict_of_subset small aeU
      have pointwise : (fun y => airLoad p k Hc G β Γ (u y) (formVelocity p k (u y)))
          ≤ᵐ[volume.restrict (Icc s x)] fun y => -Hs * inner ℝ (η y) (τ y) +
            κ * (‖U y‖ ^ 2 + Φ y) := by
        filter_upwards [agree] with y hy
        have remainder := mass_work_le p k positive mass trace Hc G β Γ floor (u y)
        rw [gyro_work_zero] at remainder
        rw [← hy, energyEq] at remainder
        rw [gyro_work_zero, windLoad_shift p k Hs, normalVelocityTrace_inclusion,
          ← stateInclusion_velocity, ← hy]
        exact add_le_add le_rfl remainder
      have comparison := intervalIntegral.integral_mono_ae_restrict order airSmall
        (reactive.add stored) pointwise
      rw [intervalIntegral.integral_add reactive stored,
        intervalIntegral.integral_const_mul] at comparison
      have square := physicalHeight_square p k U hf hu weak continuousU aeU s hs x hx order
      change ‖η x‖ ^ 2 - ‖η s‖ ^ 2 = 2 * ∫ y in s..x, inner ℝ (η y) (τ y) at square
      have added := addedMass_work_eq p k m U continuousU aeU surface s hs x hx order
      change 2 * _ = m * ‖τ s‖ ^ 2 - m * ‖τ x‖ ^ 2 at added
      have split : (∫ y in s..x,
          (airLoad p k Hc G β Γ (u y) + addedMassLoad p k m α y) (formVelocity p k (u y))) =
          (∫ y in s..x, airLoad p k Hc G β Γ (u y) (formVelocity p k (u y))) +
            ∫ y in s..x, addedMassLoad p k m α y (formVelocity p k (u y)) := by
        simp only [add_apply]
        exact intervalIntegral.integral_add airSmall massSmall
      rw [split]
      have scaled : Hs * (‖η x‖ ^ 2 - ‖η s‖ ^ 2) =
          Hs * (2 * ∫ y in s..x, inner ℝ (η y) (τ y)) := by rw [square]
      change 2 * _ ≤ (Hs * ‖η s‖ ^ 2 + m * ‖τ s‖ ^ 2) - (Hs * ‖η x‖ ^ 2 + m * ‖τ x‖ ^ 2) + _
      linarith)
  intro s hs t ht order
  rw [energyEq, energyEq]
  exact bound s hs t ht order

/-- The tube in the state norm: the ceiling enters once at the start, the
floor once at the end. -/
theorem mass_wind_norm_bound (p : Point) (k : Frequency) {a b C₀ : ℝ} (ordered : a < b)
    (positive : 0 < C₀) (trace : ∀ v : H p k, ‖normalTrace p k v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2)
    {m Hs : ℝ} (Hc G β Γ : ℝ) (mass : 0 ≤ m) (floor : 0 < restoringWeight p k + Hs)
    {u : ℝ → W p k} {h : ℝ → H p k} {r : ℝ → StrongDual ℝ (V p k)} {α : ℝ → PhaseVector}
    (U : ℝ → X p k)
    (hu : MemLp u 2 (timeMeasure a b)) (hh : MemLp h 2 (timeMeasure a b))
    (hr : MemLp r 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u
      (evolutionRhs p k (portLoad p k h r
        (fun t => airLoad p k Hc G β Γ (u t) + addedMassLoad p k m α t)) u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (surface : SurfaceVelocityH1 p k a b U α) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖U t‖ ≤ (Real.sqrt (reactiveFloor p k Hs))⁻¹ *
        (Real.exp (storedRate p k (massTrace C₀ m) Hs Hc G β * (t - s)) *
          (Real.sqrt (massCeiling p k C₀ m Hs * ‖U s‖ ^ 2 +
              (1 / 2 : ℝ) * ∫ x in s..t, ‖r x‖ ^ 2) +
            ∫ x in s..t,
              Real.exp (-(storedRate p k (massTrace C₀ m) Hs Hc G β * (x - s))) * ‖h x‖)) := by
  have floorPos := reactiveFloor_pos p k floor
  have rootFloor := Real.sqrt_pos.2 floorPos
  have tube := mass_wind_state_bound p k ordered positive trace Hc G β Γ mass floor U hu hh hr
    weak continuousU aeU surface
  intro s hs t ht order
  have bound := tube s hs t ht order
  have initial : Real.sqrt (massEnergy p k m Hs (U s) + (1 / 2 : ℝ) * ∫ x in s..t, ‖r x‖ ^ 2) ≤
      Real.sqrt (massCeiling p k C₀ m Hs * ‖U s‖ ^ 2 + (1 / 2 : ℝ) * ∫ x in s..t, ‖r x‖ ^ 2) :=
    Real.sqrt_le_sqrt (add_le_add (massEnergy_upper p k mass trace Hs _) le_rfl)
  have widened := bound.trans (mul_le_mul_of_nonneg_left (add_le_add initial le_rfl)
    (Real.exp_pos _).le)
  have lower := massEnergy_lower p k mass floor (U t)
  have terminal : ‖U t‖ ≤
      (Real.sqrt (reactiveFloor p k Hs))⁻¹ * Real.sqrt (massEnergy p k m Hs (U t)) := by
    rw [inv_mul_eq_div, le_div_iff₀ rootFloor, ← Real.sqrt_sq (norm_nonneg _),
      ← Real.sqrt_mul' _ floorPos.le]
    apply Real.sqrt_le_sqrt
    linarith
  exact terminal.trans (mul_le_mul_of_nonneg_left widened (inv_nonneg.2 rootFloor.le))

end
end Navier.Semantics.FreeSurfaceModeAirMass
