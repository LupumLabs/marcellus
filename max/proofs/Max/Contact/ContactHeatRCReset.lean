import Max.Contact.ContactHeatReset

/-! # Finite RC resets between switched heat episodes

Each reset follows its own constant, nonnegative contact conductances on
the existing capacitor register. Integrating all contact powers recovers
the electrical energy removed. The marked-contact integral also depends
on how those conductances distribute power among the named contacts.
-/

namespace Max.ContactHeatRCReset

open Max.ContactHeatRC Max.ContactHeatSchedule Max.ContactHeatReset Matrix

set_option autoImplicit false

universe u v w
variable {N : Type u} {E : Type v} {M : Type w} [Fintype N] [DecidableEq N] [Fintype E] [Fintype M]

/-- A positive-duration source-free RC process connecting two switch states.
A zero conductance opens the corresponding contact during this reset. -/
structure Reset (family : CheckedModes N E M) (before after : N → ℝ) where
  rates : E → ℝ
  rates_nonnegative : ∀ edge, 0 ≤ rates edge
  duration : ℝ
  duration_pos : 0 < duration
  voltage : ℝ → N → ℝ
  evolves : Follows family.capacity (family.graph.laplacian rates) voltage
  starts_at : voltage 0 = before
  ends_at : voltage duration = after

variable {family : CheckedModes N E M} {before after : N → ℝ}

namespace Reset

noncomputable def markedHeat (r : Reset family before after) : ℝ :=
  ∫ t in 0..r.duration, r.rates family.marked * (family.graph.incidence family.marked ⬝ᵥ r.voltage t)^2

noncomputable def totalHeat (r : Reset family before after) : ℝ :=
  ∫ t in 0..r.duration, family.graph.loss r.rates (r.voltage t)

/-- The family's shared witness passes the marked-contact equation at the reset's own rates. -/
def WitnessExact (r : Reset family before after) : Prop :=
  ExactForm (family.graph.laplacian r.rates) family.capacity family.witness
    (r.rates family.marked) (family.graph.incidence family.marked)

end Reset

omit [DecidableEq N] in
private theorem voltage_continuous {c : N → ℝ} {L : Matrix N N ℝ} {path : ℝ → N → ℝ}
    (ode : Follows c L path) : Continuous path :=
  continuous_pi fun i => continuous_iff_continuousAt.mpr fun t => (ode t i).continuousAt

private theorem markedPower_continuous (family : CheckedModes N E M) (rates : E → ℝ)
    {path : ℝ → N → ℝ} (hv : Continuous path) :
    Continuous (fun t => rates family.marked * (family.graph.incidence family.marked ⬝ᵥ path t)^2) := by
  unfold dotProduct
  fun_prop

private theorem totalPower_continuous (family : CheckedModes N E M) (rates : E → ℝ)
    {path : ℝ → N → ℝ} (hv : Continuous path) :
    Continuous (fun t => family.graph.loss rates (path t)) := by
  unfold Contacts.loss
  fun_prop

private theorem witnessPower_continuous (family : CheckedModes N E M) (rates : E → ℝ)
    {path : ℝ → N → ℝ} (hv : Continuous path) :
    Continuous (fun t => dissipation (family.graph.laplacian rates) family.capacity family.witness (path t)) := by
  unfold dissipation mulVec dotProduct
  fun_prop

private theorem integral_eq_drop {f power : ℝ → ℝ} (continuous : Continuous power)
    (derivative : ∀ t, HasDerivAt f (-power t) t) (duration : ℝ) :
    ∫ t in 0..duration, power t = f 0 - f duration := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := duration)
    (fun t _ => derivative t) (continuous.neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg] at h
  linarith

namespace Reset

/-- Every unit of electrical energy removed during this process appears in the total contact heat. -/
theorem totalHeat_eq_energyDrop (r : Reset family before after) :
    r.totalHeat = energyDrop family.capacity before after := by
  have hp := totalPower_continuous family r.rates (voltage_continuous r.evolves)
  have hd (t : ℝ) : HasDerivAt (fun s => storedEnergy family.capacity (r.voltage s))
      (-(family.graph.loss r.rates (r.voltage t))) t := by
    have half : -2 * family.graph.loss r.rates (r.voltage t) / 2 =
        -(family.graph.loss r.rates (r.voltage t)) := by ring
    simpa only [storedEnergy, half] using
      (family.graph.energy_deriv family.capacity_pos r.evolves t).div_const (2 : ℝ)
  simpa only [totalHeat, energyDrop, r.starts_at, r.ends_at] using integral_eq_drop hp hd r.duration

theorem markedHeat_nonnegative (r : Reset family before after) : 0 ≤ r.markedHeat :=
  intervalIntegral.integral_nonneg r.duration_pos.le (fun _ _ => mul_nonneg (r.rates_nonnegative _) (sq_nonneg _))

theorem markedHeat_le_totalHeat (r : Reset family before after) : r.markedHeat ≤ r.totalHeat := by
  have hv := voltage_continuous r.evolves
  apply intervalIntegral.integral_mono r.duration_pos.le
    ((markedPower_continuous family r.rates hv).intervalIntegrable _ _)
    ((totalPower_continuous family r.rates hv).intervalIntegrable _ _)
  intro t
  change r.rates family.marked * ((family.graph.incidence *ᵥ r.voltage t) family.marked)^2 ≤ _
  rw [family.graph.incidence_mulVec]
  exact Finset.single_le_sum
    (f := fun edge => r.rates edge * (r.voltage t (family.graph.tail edge) - r.voltage t (family.graph.head edge))^2)
    (fun edge _ => mul_nonneg (r.rates_nonnegative edge) (sq_nonneg _)) (Finset.mem_univ family.marked)

/-- The actual trajectory supplies both passive endpoint conditions. -/
theorem passive (r : Reset family before after) : PassiveReset family.capacity before after := by
  constructor
  · have h := family.graph.charge_conserved family.capacity_pos r.evolves r.duration
    simpa only [totalCharge, r.starts_at, r.ends_at] using h
  · have h : 0 ≤ r.totalHeat := intervalIntegral.integral_nonneg r.duration_pos.le
      (fun t _ => family.graph.loss_nonneg r.rates r.rates_nonnegative (r.voltage t))
    rw [r.totalHeat_eq_energyDrop] at h
    exact sub_nonneg.mp h

/-- The error of the endpoint witness is the integral of actual marked power minus
the witness dissipation along the reset trajectory. -/
theorem markedHeat_sub_witnessDrop (r : Reset family before after) :
    r.markedHeat - witnessDrop family before after =
      ∫ t in 0..r.duration, r.rates family.marked * (family.graph.incidence family.marked ⬝ᵥ r.voltage t)^2 -
        dissipation (family.graph.laplacian r.rates) family.capacity family.witness (r.voltage t) := by
  have hv := voltage_continuous r.evolves
  have hm := markedPower_continuous family r.rates hv
  have hd := witnessPower_continuous family r.rates hv
  have drop := integral_eq_drop hd (potential_deriv_form family.witness family.capacity_pos r.evolves) r.duration
  rw [intervalIntegral.integral_sub (hm.intervalIntegrable _ _) (hd.intervalIntegrable _ _), drop,
    r.starts_at, r.ends_at]
  rfl

theorem markedHeat_eq_of_witnessExact (r : Reset family before after) (h : r.WitnessExact) :
    r.markedHeat = witnessDrop family before after := by
  simpa only [markedHeat, witnessDrop, r.starts_at, r.ends_at] using
    exact_integral family.capacity_pos (family.graph.laplacian_transpose _) h r.evolves 0 r.duration

/-- The common initial voltage and Laplacian determine the RC trajectory. -/
theorem voltage_eq_of_same_laplacian {otherAfter : N → ℝ} (r : Reset family before after)
    (s : Reset family before otherAfter)
    (sameLaplacian : family.graph.laplacian r.rates = family.graph.laplacian s.rates) :
    r.voltage = s.voltage := by
  apply follows_unique r.evolves
  · rw [sameLaplacian]
    exact s.evolves
  · exact r.starts_at.trans s.starts_at.symm

/-- On the same trajectory and duration, the marked rate determines
marked heat whenever the marked voltage difference is nonzero somewhere. -/
theorem markedHeat_eq_iff_of_same_laplacian {otherAfter : N → ℝ} (r : Reset family before after)
    (s : Reset family before otherAfter)
    (sameLaplacian : family.graph.laplacian r.rates = family.graph.laplacian s.rates)
    (sameDuration : r.duration = s.duration) :
    r.markedHeat = s.markedHeat ↔ r.rates family.marked = s.rates family.marked ∨
      ∀ t ∈ Set.Icc 0 r.duration, family.graph.incidence family.marked ⬝ᵥ r.voltage t = 0 := by
  let contrast (t : ℝ) := family.graph.incidence family.marked ⬝ᵥ r.voltage t
  have hv := voltage_continuous r.evolves
  have continuousContrast : Continuous contrast :=
    continuous_finsetSum Finset.univ (fun i _ =>
      ((continuous_apply i).comp hv).const_mul (family.graph.incidence family.marked i))
  have integralZero : (∫ t in 0..r.duration, (contrast t)^2) = 0 ↔
      ∀ t ∈ Set.Icc 0 r.duration, contrast t = 0 := by
    constructor
    · intro integral_eq t inside
      by_contra nonzero
      have positive := intervalIntegral.integral_pos r.duration_pos (continuousContrast.pow 2).continuousOn
        (fun u _ => sq_nonneg (contrast u)) ⟨t, inside, sq_pos_of_ne_zero nonzero⟩
      exact positive.ne' integral_eq
    · intro zero
      calc
        (∫ t in 0..r.duration, (contrast t)^2) = ∫ t in 0..r.duration, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t inside
          rw [Set.uIcc_of_le r.duration_pos.le] at inside
          simp [zero t inside]
        _ = 0 := by simp
  have sameVoltage := r.voltage_eq_of_same_laplacian s sameLaplacian
  unfold markedHeat
  rw [← sameDuration, ← sameVoltage, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  change r.rates family.marked * (∫ t in 0..r.duration, (contrast t)^2) =
    s.rates family.marked * (∫ t in 0..r.duration, (contrast t)^2) ↔ _
  rw [mul_eq_mul_right_iff, integralZero]

end Reset

private theorem symmetric_ext_of_quadratic {A B : Matrix N N ℝ} (ha : Aᵀ = A) (hb : Bᵀ = B)
    (value : ∀ x, x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (B *ᵥ x)) : A = B := by
  ext i j
  -- The two basis vectors and their sum determine each symmetric cross term.
  have pair := value (Pi.single i 1 + Pi.single j 1)
  have left := value (Pi.single i 1)
  have right := value (Pi.single j 1)
  simp only [mulVec_add, add_dotProduct, dotProduct_add, mulVec_single_one, single_one_dotProduct,
    col_apply] at pair left right
  have aij : A j i = A i j := congrFun (congrFun ha i) j
  have bij : B j i = B i j := congrFun (congrFun hb i) j
  linarith

private theorem exactForm_of_pointwise (family : CheckedModes N E M) (rates : E → ℝ)
    (value : ∀ x, dissipation (family.graph.laplacian rates) family.capacity family.witness x =
      rates family.marked * (family.graph.incidence family.marked ⬝ᵥ x)^2) :
    ExactForm (family.graph.laplacian rates) family.capacity family.witness
      (rates family.marked) (family.graph.incidence family.marked) := by
  let L := family.graph.laplacian rates
  let W := family.witness
  let C := diagonal family.capacity
  let b := family.graph.incidence family.marked
  have symL : Lᵀ = L := family.graph.laplacian_transpose rates
  have symW : Wᵀ = W := family.witness_symmetric
  have symC : Cᵀ = C := diagonal_transpose _
  change L * W * C + C * W * L = rates family.marked • vecMulVec b b
  apply symmetric_ext_of_quadratic
  · simp only [transpose_add, transpose_mul, symC, symW, symL, Matrix.mul_assoc, add_comm]
  · rw [transpose_smul, transpose_vecMulVec]
  · intro x
    have move (A : Matrix N N ℝ) (u v : N → ℝ) : (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Aᵀ *ᵥ v) := by
      rw [dotProduct_mulVec, vecMul_transpose]
    have d := value x
    change (L *ᵥ x) ⬝ᵥ (W *ᵥ (C *ᵥ x)) + (C *ᵥ x) ⬝ᵥ (W *ᵥ (L *ᵥ x)) =
      rates family.marked * (b ⬝ᵥ x)^2 at d
    rw [move L, symL, move C, symC] at d
    simp only [mulVec_mulVec, ← Matrix.mul_assoc] at d
    rw [add_mulVec, dotProduct_add, d, smul_mulVec, vecMulVec_mulVec, dotProduct_smul, dotProduct_smul,
      dotProduct_comm x b]
    simp only [op_smul_eq_smul, smul_eq_mul]
    ring

/-- For fixed nonnegative conductances, the marked-contact matrix check is necessary
and sufficient for exactness from every starting voltage for every positive duration. -/
theorem exactForm_iff_all_resets (family : CheckedModes N E M) (rates : E → ℝ)
    (nonnegative : ∀ edge, 0 ≤ rates edge) :
    ExactForm (family.graph.laplacian rates) family.capacity family.witness
      (rates family.marked) (family.graph.incidence family.marked) ↔
    ∀ (before after : N → ℝ) (r : Reset family before after), r.rates = rates →
      r.markedHeat = witnessDrop family before after := by
  constructor
  · intro exactAtRates before after r same
    apply r.markedHeat_eq_of_witnessExact
    simpa only [Reset.WitnessExact, same] using exactAtRates
  · intro exactForAll
    apply exactForm_of_pointwise
    intro x
    obtain ⟨path, initial, ode⟩ := follows_exists family.capacity x (family.graph.laplacian rates)
    let error (t : ℝ) := rates family.marked * (family.graph.incidence family.marked ⬝ᵥ path t)^2 -
      dissipation (family.graph.laplacian rates) family.capacity family.witness (path t)
    have hv := voltage_continuous ode
    have he : Continuous error := (markedPower_continuous family rates hv).sub
      (witnessPower_continuous family rates hv)
    have zero (t : ℝ) (ht : t ∈ Set.Ici (0 : ℝ)) : (∫ s in 0..t, error s) = 0 := by
      change 0 ≤ t at ht
      rcases eq_or_lt_of_le ht with h | pos
      · subst t
        exact intervalIntegral.integral_same
      · let r : Reset family (path 0) (path t) := ⟨rates, nonnegative, t, pos, path, ode, rfl, rfl⟩
        have diff := r.markedHeat_sub_witnessDrop
        rw [exactForAll _ _ r rfl, sub_self] at diff
        exact diff.symm
    -- The right derivative of the identically zero error integral is the instantaneous error at zero.
    have d := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := 0) (he.intervalIntegrable _ _)
      he.aestronglyMeasurable.stronglyMeasurableAtFilter he.continuousAt
    have d0 : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) (error 0) (Set.Ici 0) 0 :=
      d.hasDerivWithinAt.congr_of_mem (fun t ht => (zero t ht).symm) Set.self_mem_Ici
    have atZero := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ d0
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt
    dsimp only [error] at atZero
    rw [initial] at atZero
    exact (sub_eq_zero.mp atZero).symm

/-- A concrete RC reset joins each pair of actual adjacent episode endpoints. -/
inductive Processes : Schedule family → Type (max u v w) where
  | single (e : Episode family) : Processes (.single e)
  | snoc {s : Schedule family} (earlier : Processes s) (e : Episode family)
      (r : Reset family s.terminal e.initial) : Processes (.snoc s e)

namespace Processes

variable {s : Schedule family}

noncomputable def resetMarkedHeat : {s : Schedule family} → Processes s → ℝ
  | _, .single _ => 0
  | _, .snoc earlier _ r => earlier.resetMarkedHeat + r.markedHeat

noncomputable def resetTotalHeat : {s : Schedule family} → Processes s → ℝ
  | _, .single _ => 0
  | _, .snoc earlier _ r => earlier.resetTotalHeat + r.totalHeat

/-- Marked contact heat integrated over all episodes and all intervening resets. -/
noncomputable def markedHeat (p : Processes s) : ℝ := s.heat + p.resetMarkedHeat

/-- Sum of the signed errors of the marked-contact endpoint witness over the resets. -/
noncomputable def discrepancy : {s : Schedule family} → Processes s → ℝ
  | _, .single _ => 0
  | _, .snoc (s := s) earlier e r => earlier.discrepancy + (r.markedHeat - witnessDrop family s.terminal e.initial)

def WitnessExact : {s : Schedule family} → Processes s → Prop
  | _, .single _ => True
  | _, .snoc earlier _ r => earlier.WitnessExact ∧ r.WitnessExact

theorem admitted (p : Processes s) : AdmitsResets s := by
  induction p with
  | single _ => trivial
  | snoc _ _ r ih => exact ⟨ih, r.passive⟩

theorem resetTotalHeat_eq_resetLoss (p : Processes s) : p.resetTotalHeat = resetLoss s := by
  induction p with
  | single _ => rfl
  | snoc _ _ r ih => rw [resetTotalHeat, resetLoss, ih, r.totalHeat_eq_energyDrop]

private theorem discrepancy_eq (p : Processes s) : p.discrepancy = p.resetMarkedHeat + s.jumpSum := by
  induction p with
  | single _ => simp only [discrepancy, resetMarkedHeat, Schedule.jumpSum, add_zero]
  | snoc _ _ _ ih =>
    simp only [discrepancy, resetMarkedHeat, Schedule.jumpSum, ih, witnessDrop]
    ring

theorem markedHeat_balance (p : Processes s) :
    p.markedHeat = family.uncenteredPotential s.initial - family.uncenteredPotential s.terminal +
      p.discrepancy := by
  rw [markedHeat, s.heat_balance, p.discrepancy_eq]
  ring

theorem endpoint_iff (p : Processes s) :
    p.markedHeat = family.uncenteredPotential s.initial - family.uncenteredPotential s.terminal ↔
      p.discrepancy = 0 := by
  rw [p.markedHeat_balance]
  exact add_eq_left

theorem endpoint_of_witnessExact (p : Processes s) (h : p.WitnessExact) :
    p.markedHeat = family.uncenteredPotential s.initial - family.uncenteredPotential s.terminal := by
  apply p.endpoint_iff.mpr
  induction p with
  | single _ => rfl
  | snoc _ _ r ih =>
    rw [discrepancy, ih h.1, r.markedHeat_eq_of_witnessExact h.2, sub_self, add_zero]

end Processes

end Max.ContactHeatRCReset

/-- info: 'Max.ContactHeatRCReset.Reset.totalHeat_eq_energyDrop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatRCReset.Reset.totalHeat_eq_energyDrop

/-- info: 'Max.ContactHeatRCReset.Reset.passive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatRCReset.Reset.passive

/-- info: 'Max.ContactHeatRCReset.Reset.markedHeat_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatRCReset.Reset.markedHeat_nonnegative

/-- info: 'Max.ContactHeatRCReset.Reset.markedHeat_le_totalHeat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatRCReset.Reset.markedHeat_le_totalHeat

/-- info: 'Max.ContactHeatRCReset.Reset.markedHeat_sub_witnessDrop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatRCReset.Reset.markedHeat_sub_witnessDrop

/-- info: 'Max.ContactHeatRCReset.Reset.markedHeat_eq_of_witnessExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatRCReset.Reset.markedHeat_eq_of_witnessExact

/-- info: 'Max.ContactHeatRCReset.Reset.markedHeat_eq_iff_of_same_laplacian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatRCReset.Reset.markedHeat_eq_iff_of_same_laplacian

/-- info: 'Max.ContactHeatRCReset.exactForm_iff_all_resets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatRCReset.exactForm_iff_all_resets

/-- info: 'Max.ContactHeatRCReset.Processes.admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatRCReset.Processes.admitted

/-- info: 'Max.ContactHeatRCReset.Processes.resetTotalHeat_eq_resetLoss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatRCReset.Processes.resetTotalHeat_eq_resetLoss

/-- info: 'Max.ContactHeatRCReset.Processes.markedHeat_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatRCReset.Processes.markedHeat_balance

/-- info: 'Max.ContactHeatRCReset.Processes.endpoint_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatRCReset.Processes.endpoint_iff

/-- info: 'Max.ContactHeatRCReset.Processes.endpoint_of_witnessExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatRCReset.Processes.endpoint_of_witnessExact
