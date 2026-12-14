import Max.Whitney.WhitneyAnnulusObservationReplay

/-!
# Joint signed loop observations along a finite annulus midpoint word

Every prefix refers to one original fine trajectory and the coarse arrivals supplied for
its steps. The pullback uses a fixed signed pulse oscillator. A sum of outer products
of the selected rows gives a two-dimensional test for their total squared error.
-/

namespace Max.RemeshingAnnulusLoopWord

open Matrix RemeshingAnnulusJointObservation
open RemeshingAnnulusObservationCoordinates
open RemeshingWhitneyAnnulusTimeEdge
open RemeshingWhitneyAnnulusMemory (physicalProjection fineGauss loopRead coarseInjection
  CoarseVacuumMidpoint injected_midpoint projected_midpoint coarse_projection_left_inverse)
open WhitneyAnnulusObservationReplay (accepted_coarse_arrival baseCharge visibleLoop)

set_option autoImplicit false

abbrev Plane := Matrix (Fin 2) (Fin 2) ℚ

def frequencySquared (H : Mass) : ℚ := H.magnetic / H.electric

def cayleyCos (k h : ℚ) : ℚ := (1 - k * (h / 2) ^ 2) / (1 + k * (h / 2) ^ 2)

def cayleySin (k h : ℚ) : ℚ := h / (1 + k * (h / 2) ^ 2)

def block (k a s : ℚ) : Plane := !![a, k * s; -s, a]

def stepMatrix (k h : ℚ) : Plane := block k (cayleyCos k h) (cayleySin k h)

/-- The update of the signed electric and magnetic coefficients of a row. -/
def rowStep (k h : ℚ) (r : Pair) : Pair :=
  let c := cayleyCos k h
  let s := cayleySin k h
  ![r 0 * c - r 1 * s, r 0 * (k * s) + r 1 * c]

theorem rowStep_vecMul (k h : ℚ) (r : Pair) : rowStep k h r = r ᵥ* stepMatrix k h := by
  funext i
  fin_cases i <;> simp [rowStep, stepMatrix, block, vecMul, dotProduct, Fin.sum_univ_two,
    sub_eq_add_neg]

theorem block_mul (k a s b t : ℚ) :
    block k a s * block k b t = block k (a * b - k * s * t) (a * t + s * b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem block_commute (k a s b t : ℚ) :
    block k a s * block k b t = block k b t * block k a s := by
  rw [block_mul, block_mul]
  congr 1 <;> ring

def wordMatrix (k : ℚ) (hs : List ℚ) : Plane := (hs.map (stepMatrix k)).prod

theorem wordMatrix_shape (k : ℚ) (hs : List ℚ) : ∃ a s, wordMatrix k hs = block k a s := by
  induction hs with
  | nil =>
    refine ⟨1, 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [wordMatrix, block]
  | cons h hs ih =>
    obtain ⟨a, s, eq⟩ := ih
    change ∃ _ _, stepMatrix k h * wordMatrix k hs = _
    rw [eq]
    exact ⟨_, _, block_mul k _ _ _ _⟩

theorem wordMatrix_entries (H : Mass) (hs : List ℚ) :
    ∃ a b, wordMatrix (frequencySquared H) hs = !![a, b; -b / frequencySquared H, a] := by
  let k := frequencySquared H
  have nonzero : k ≠ 0 := (div_pos H.magnetic_pos H.electric_pos).ne'
  obtain ⟨a, s, shape⟩ := wordMatrix_shape k hs
  refine ⟨a, k * s, ?_⟩
  change wordMatrix k hs = !![a, k * s; -(k * s) / k, a]
  rw [shape, show -(k * s) / k = -s by field_simp]
  rfl

theorem wordMatrix_commute (k : ℚ) (xs ys : List ℚ) :
    wordMatrix k xs * wordMatrix k ys = wordMatrix k ys * wordMatrix k xs := by
  obtain ⟨a, s, left⟩ := wordMatrix_shape k xs
  obtain ⟨b, t, right⟩ := wordMatrix_shape k ys
  rw [left, right, block_commute]

theorem wordMatrix_append (k : ℚ) (xs ys : List ℚ) :
    wordMatrix k (xs ++ ys) = wordMatrix k xs * wordMatrix k ys := by simp [wordMatrix]

/-- Appending a declared duration advances the actual column state from its previous
    endpoint. The equality uses the common generator at every factor. -/
theorem wordMatrix_snoc (k : ℚ) (hs : List ℚ) (h : ℚ) :
    wordMatrix k (hs ++ [h]) = stepMatrix k h * wordMatrix k hs := by
  rw [wordMatrix_append, wordMatrix_commute]
  simp [wordMatrix]

theorem wordMatrix_reverse (k : ℚ) (hs : List ℚ) :
    wordMatrix k hs.reverse = wordMatrix k hs := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    rw [List.reverse_cons, wordMatrix_snoc, ih]
    rfl

def rowWord (k : ℚ) (hs : List ℚ) (r : Pair) : Pair :=
  hs.foldl (fun row h => rowStep k h row) r

theorem rowWord_snoc (k : ℚ) (hs : List ℚ) (h : ℚ) (r : Pair) :
    rowWord k (hs ++ [h]) r = rowStep k h (rowWord k hs r) := by simp [rowWord]

theorem rowWord_vecMul (k : ℚ) (hs : List ℚ) (r : Pair) :
    rowWord k hs r = r ᵥ* wordMatrix k hs := by
  induction hs generalizing r with
  | nil => simp [rowWord, wordMatrix]
  | cons h hs ih =>
    change rowWord k hs (rowStep k h r) = r ᵥ* (stepMatrix k h * wordMatrix k hs)
    rw [ih, rowStep_vecMul, vecMul_vecMul]

theorem rowWord_read (k : ℚ) (hs : List ℚ) (r x : Pair) :
    read (rowWord k hs r) x = read r (wordMatrix k hs *ᵥ x) := by
  have dot (v w : Pair) : read v w = v ⬝ᵥ w := by
    simp [RemeshingAnnulusJointObservation.read, dotProduct, Fin.sum_univ_two]
  rw [dot, dot, rowWord_vecMul, dotProduct_mulVec]

/-- The signed child-curl and pulse coordinates of the assembled fine system evolve
    by this matrix at every rational duration. -/
theorem advance_eq_mulVec (h : ℚ) (x : Pair) :
    advance h x = stepMatrix (frequencySquared mass) h *ᵥ x := by
  change ![(360 / 53 : ℚ) * (RemeshingWhitneyAnnulusMemory.hiddenStep h *ᵥ
    ![(53 / 360 : ℚ) * x 0, x 1]) 0, (RemeshingWhitneyAnnulusMemory.hiddenStep h *ᵥ
    ![(53 / 360 : ℚ) * x 0, x 1]) 1] = _
  funext i
  fin_cases i <;>
    simp [stepMatrix, frequencySquared, mass, block, cayleyCos, cayleySin,
      RemeshingWhitneyAnnulusMemory.hiddenStep, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

def prefixRow (hs : List ℚ) (i : Fin (hs.length + 1)) : Pair :=
  rowWord (frequencySquared mass) (hs.take i.val) currentRow

theorem prefixRow_succ (hs : List ℚ) (i : Fin hs.length) :
    prefixRow hs i.succ = rowStep (frequencySquared mass) hs[i] (prefixRow hs i.castSucc) := by
  unfold prefixRow
  rw [Fin.val_succ, List.take_succ_eq_append_getElem i.isLt, rowWord_snoc]
  rfl

def prefixPulse (hs : List ℚ) (i : Fin (hs.length + 1)) (x : Pair) : Pair :=
  wordMatrix (frequencySquared mass) (hs.take i.val) *ᵥ x

@[simp] theorem prefixPulse_zero (hs : List ℚ) (x : Pair) : prefixPulse hs 0 x = x := by
  simp [prefixPulse, wordMatrix]

theorem prefixPulse_succ (hs : List ℚ) (j : Fin hs.length) (x : Pair) :
    prefixPulse hs j.succ x = advance hs[j] (prefixPulse hs j.castSucc x) := by
  unfold prefixPulse
  rw [Fin.val_succ, List.take_succ_eq_append_getElem j.isLt, wordMatrix_snoc,
    advance_eq_mulVec, mulVec_mulVec]
  rfl

/-- A single declared word, its original fine states and every supplied lifted coarse
    step. Reachable prefix indices include capture at zero and the final arrival. -/
structure History (hs : List ℚ) where
  fine : Fin (hs.length + 1) → State 18 9
  coarse : Fin (hs.length + 1) → State 16 8
  positive (i : Fin hs.length) : 0 < hs[i]
  initial : coarse 0 = physicalProjection (fine 0)
  fineStep (i : Fin hs.length) : VacuumMidpoint hs[i] (fine i.castSucc) (fine i.succ)
  coarseStep (i : Fin hs.length) :
    VacuumMidpoint hs[i] (coarseInjection (coarse i.castSucc)) (coarseInjection (coarse i.succ))

/-- Every independently assembled coarse midpoint history lifts to an original fine
    history for any initial signed oscillator coordinates and stationary amplitude. -/
def assemble {hs : List ℚ} (coarse : Fin (hs.length + 1) → State 16 8)
    (positive : ∀ i : Fin hs.length, 0 < hs[i])
    (steps : ∀ i : Fin hs.length, CoarseVacuumMidpoint hs[i] (coarse i.castSucc) (coarse i.succ))
    (η : ℚ) (x : Pair) : History hs where
  fine i := field (coarse i) η (prefixPulse hs i x)
  coarse := coarse
  positive := positive
  initial := (field_projection _ _ _).symm
  fineStep i := (field_midpoint_iff (steps i) _ _ _).mpr (prefixPulse_succ hs i x)
  coarseStep i := injected_midpoint (steps i)

theorem History.coarse_eq {hs : List ℚ} (path : History hs) (i : Fin (hs.length + 1)) :
    path.coarse i = physicalProjection (path.fine i) := by
  induction i using Fin.induction with
  | zero => exact path.initial
  | succ j ih =>
    apply accepted_coarse_arrival (path.fineStep j)
    rw [← ih]
    exact path.coarseStep j

def History.stationaryAmplitude {hs : List ℚ} (path : History hs) : ℚ :=
  amplitude (physicalProjection (path.fine 0)) (fineGauss (path.fine 0) 8)

def History.pulse {hs : List ℚ} (path : History hs) (i : Fin (hs.length + 1)) : Pair :=
  prefixPulse hs i (coordinates (path.fine 0))

theorem History.pulse_succ {hs : List ℚ} (path : History hs) (j : Fin hs.length) :
    path.pulse j.succ = advance hs[j] (path.pulse j.castSucc) :=
  prefixPulse_succ hs j _

private theorem amplitude_field (p : State 16 8) (η : ℚ) (x : Pair) :
    amplitude (physicalProjection (field p η x)) (fineGauss (field p η x) 8) = η := by
  rw [field_projection, field_gauss, amplitude]
  ring

/-- The same capture decomposes each actual fine prefix into its supplied coarse field,
    the original stationary amplitude, and the chronologically advanced signed pair. -/
theorem History.field_at {hs : List ℚ} (path : History hs) (i : Fin (hs.length + 1)) :
    path.fine i = field (path.coarse i) path.stationaryAmplitude (path.pulse i) := by
  induction i using Fin.induction with
  | zero =>
    simpa only [History.pulse, prefixPulse_zero, path.initial, History.stationaryAmplitude] using
      (decompose (path.fine 0)).symm
  | succ j ih =>
    have arrival := (history (path.fineStep j)).2.1
    rw [← path.coarse_eq j.succ, ih, amplitude_field, field_coordinates] at arrival
    rwa [path.pulse_succ]

theorem History.coordinates_at {hs : List ℚ} (path : History hs) (i : Fin (hs.length + 1)) :
    coordinates (path.fine i) = path.pulse i :=
  (congrArg coordinates (path.field_at i)).trans (field_coordinates _ _ _)

/-- On the assembled annulus, the complete initial fine state and lifted coarse
    steps determine the unique fine midpoint history. -/
theorem original_existsUnique {hs : List ℚ} (before : State 18 9)
    (coarse : Fin (hs.length + 1) → State 16 8) (initial : coarse 0 = physicalProjection before)
    (positive : ∀ i : Fin hs.length, 0 < hs[i])
    (lifted : ∀ i : Fin hs.length, VacuumMidpoint hs[i]
      (coarseInjection (coarse i.castSucc)) (coarseInjection (coarse i.succ))) :
    ∃! fine : Fin (hs.length + 1) → State 18 9,
      fine 0 = before ∧ ∀ i : Fin hs.length, VacuumMidpoint hs[i] (fine i.castSucc) (fine i.succ) := by
  have typed (i : Fin hs.length) : CoarseVacuumMidpoint hs[i] (coarse i.castSucc) (coarse i.succ) := by
    simpa only [coarse_projection_left_inverse _] using projected_midpoint (lifted i)
  let η := amplitude (physicalProjection before) (fineGauss before 8)
  let path := assemble coarse positive typed η (coordinates before)
  have start : path.fine 0 = before := by
    change field (coarse 0) η (prefixPulse hs 0 (coordinates before)) = before
    rw [prefixPulse_zero, initial]
    exact decompose before
  refine ⟨path.fine, ⟨start, path.fineStep⟩, ?_⟩
  rintro fine ⟨same, steps⟩
  let actual : History hs := ⟨fine, coarse, positive, same.symm ▸ initial, steps, lifted⟩
  funext i
  have state := actual.field_at i
  change fine i = field (coarse i) (amplitude (physicalProjection (fine 0)) (fineGauss (fine 0) 8))
    (prefixPulse hs i (coordinates (fine 0))) at state
  rw [same] at state
  exact state

theorem History.loop_at {hs : List ℚ} (path : History hs) (i : Fin (hs.length + 1)) :
    loopRead (path.fine i) = visibleLoop (path.fine 0) (path.coarse i) +
      read (prefixRow hs i) (coordinates (path.fine 0)) := by
  calc
    _ = loopRead (field (path.coarse i) path.stationaryAmplitude (path.pulse i)) :=
      congrArg loopRead (path.field_at i)
    _ = _ := by rw [field_loop]; unfold prefixRow; rw [rowWord_read]; rfl

theorem capture_energy (u : State 18 9) :
    fineSquaredEnergy u = baseCharge u + energy mass (coordinates u) :=
  (congrArg fineSquaredEnergy (decompose u).symm).trans (field_energy _ _ _)

section Joint

variable {ι : Type*}

/-- Independent entries of the hidden-space Gram, the sum of the outer products
    of the requested rows in the two original signed coordinates. -/
def hiddenGram (selected : Finset ι) (rows : ι → Pair) : Gram :=
  ⟨∑ i ∈ selected, (rows i 0) ^ 2, ∑ i ∈ selected, rows i 0 * rows i 1,
    ∑ i ∈ selected, (rows i 1) ^ 2⟩

theorem hiddenGram_quadratic (selected : Finset ι) (rows : ι → Pair) (x : Pair) :
    (hiddenGram selected rows).quadratic (x 0) (x 1) =
      ∑ i ∈ selected, (read (rows i) x) ^ 2 := by
  simp only [hiddenGram, Gram.quadratic, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold RemeshingAnnulusJointObservation.read
  ring

/-- Principal minors of tolerance times the original hidden mass minus the remaining
    squared energy times the hidden-space Gram. -/
def HiddenAdmits (H : Mass) (g : Gram) (remaining tolerance : ℚ) : Prop :=
  0 ≤ tolerance * H.electric - remaining * g.first ∧
  0 ≤ tolerance * H.magnetic - remaining * g.second ∧
  (-(remaining * g.cross)) ^ 2 ≤
    (tolerance * H.electric - remaining * g.first) *
    (tolerance * H.magnetic - remaining * g.second)

instance (H : Mass) (g : Gram) (remaining tolerance : ℚ) :
    Decidable (HiddenAdmits H g remaining tolerance) := by unfold HiddenAdmits; infer_instance

theorem hiddenAdmits_iff (H : Mass) (g : Gram) (remaining tolerance : ℚ) :
    HiddenAdmits H g remaining tolerance ↔
      ∀ x : Pair, remaining * g.quadratic (x 0) (x 1) ≤ tolerance * energy H x := by
  rw [HiddenAdmits, PlanarWhitneyRemesh.principal_minors_iff]
  constructor
  · intro check x
    unfold energy Gram.quadratic
    linarith only [check (x 0) (x 1)]
  · intro check a b
    have atPair := check ![a, b]
    simp only [energy, Gram.quadratic, cons_val_zero, cons_val_one] at atPair
    linarith only [atPair]

theorem zero_admits (H : Mass) (g : Gram) (remaining tolerance : ℚ)
    (zero : remaining = 0 ∨ g = ⟨0, 0, 0⟩) :
    HiddenAdmits H g remaining tolerance ↔ 0 ≤ tolerance := by
  rcases zero with rfl | rfl <;>
    simp only [HiddenAdmits, mul_zero, zero_mul, sub_zero, neg_zero, zero_pow (by decide : 2 ≠ 0)] <;>
    exact ⟨fun h => nonneg_of_mul_nonneg_left h.1 H.electric_pos,
      fun h => ⟨mul_nonneg h H.electric_pos.le, mul_nonneg h H.magnetic_pos.le,
        mul_nonneg (mul_nonneg h H.electric_pos.le) (mul_nonneg h H.magnetic_pos.le)⟩⟩

private theorem energy_zero {H : Mass} {x : Pair} (zero : energy H x = 0) : x = 0 := by
  have entries := (add_eq_zero_iff_of_nonneg
    (mul_nonneg H.electric_pos.le (sq_nonneg (x 0)))
    (mul_nonneg H.magnetic_pos.le (sq_nonneg (x 1)))).mp zero
  funext i
  fin_cases i
  · exact sq_eq_zero_iff.mp ((mul_eq_zero.mp entries.1).resolve_left H.electric_pos.ne')
  · exact sq_eq_zero_iff.mp ((mul_eq_zero.mp entries.2).resolve_left H.magnetic_pos.ne')

/-- The hidden-space test bounds the joint squared error for every field in the
    residual original-energy ellipsoid, also at zero radius. -/
theorem joint_error_le (H : Mass) (selected : Finset ι) (rows : ι → Pair) (x : Pair)
    {remaining tolerance : ℚ} (radius : energy H x ≤ remaining)
    (admitted : HiddenAdmits H (hiddenGram selected rows) remaining tolerance) :
    ∑ i ∈ selected, (read (rows i) x) ^ 2 ≤ tolerance := by
  have nonneg := (energy_nonneg H x).trans radius
  have tNonneg : 0 ≤ tolerance := nonneg_of_mul_nonneg_left
    ((mul_nonneg nonneg (Finset.sum_nonneg (fun i (_ : i ∈ selected) => sq_nonneg (rows i 0)))).trans
      (sub_nonneg.mp admitted.1)) H.electric_pos
  rcases nonneg.eq_or_lt with zero | pos
  · have xZero := energy_zero (le_antisymm (radius.trans_eq zero.symm) (energy_nonneg H x))
    simpa [xZero, RemeshingAnnulusJointObservation.read] using tNonneg
  · apply le_of_mul_le_mul_left _ pos
    calc
      _ = remaining * (hiddenGram selected rows).quadratic (x 0) (x 1) := by rw [hiddenGram_quadratic]
      _ ≤ tolerance * energy H x := (hiddenAdmits_iff _ _ _ _).mp admitted x
      _ ≤ tolerance * remaining := mul_le_mul_of_nonneg_left radius tNonneg
      _ = _ := mul_comm _ _

def residualRow (H : Mass) (r u : Pair) : Pair := r - (pair H r u / pair H u u) • u

theorem residualRow_read (H : Mass) (r x : Pair) {u : Pair} (hu : 0 < pair H u u) :
    read (residualRow H r u) (x - minimumLift H u (read u x)) =
      read r x - prediction H r u (read u x) := by
  have sub_right (w a b : Pair) : read w (a - b) = read w a - read w b := by
    simp only [RemeshingAnnulusJointObservation.read, Pi.sub_apply]
    ring
  have sub_left (y : Pair) (a : ℚ) : read (r - a • u) y = read r y - a * read u y := by
    simp only [RemeshingAnnulusJointObservation.read, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [residualRow, sub_left, sub_right, minimumLift_read, retained_read_exact H hu,
    sub_self, mul_zero, sub_zero]

theorem retained_joint_error_le (H : Mass) (selected : Finset ι) (rows : ι → Pair) (u x : Pair)
    {base budget tolerance : ℚ} (hu : 0 < pair H u u) (total : base + energy H x ≤ budget)
    (admitted : HiddenAdmits H (hiddenGram selected (fun i => residualRow H (rows i) u))
      (budget - base - charge H u (read u x)) tolerance) :
    ∑ i ∈ selected, (read (rows i) x - prediction H (rows i) u (read u x)) ^ 2 ≤ tolerance := by
  have split := retained_energy_split H hu x
  have radius : energy H (x - minimumLift H u (read u x)) ≤ budget - base - charge H u (read u x) := by
    linarith only [total, split]
  simpa only [residualRow_read H _ _ hu] using
    joint_error_le H selected (fun i => residualRow H (rows i) u) _ radius admitted

/-- One stored scalar can combine any of the requested signed departure rows. -/
def weightedRow (selected : Finset ι) (rows : ι → Pair) (weights : ι → ℚ) : Pair :=
  fun j => ∑ i ∈ selected, weights i * rows i j

theorem weightedRow_read (selected : Finset ι) (rows : ι → Pair) (weights : ι → ℚ) (x : Pair) :
    read (weightedRow selected rows weights) x = ∑ i ∈ selected, weights i * read (rows i) x := by
  simp only [weightedRow, RemeshingAnnulusJointObservation.read, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem weighted_prediction_exact (H : Mass) (selected : Finset ι) (rows : ι → Pair)
    (weights : ι → ℚ) (v : ℚ) (hu : 0 < pair H (weightedRow selected rows weights)
      (weightedRow selected rows weights)) :
    ∑ i ∈ selected, weights i * prediction H (rows i) (weightedRow selected rows weights) v = v := by
  let u := weightedRow selected rows weights
  change ∑ i ∈ selected, weights i * prediction H (rows i) u v = v
  simp_rw [← minimumLift_read]
  rw [← weightedRow_read]
  exact (minimumLift_read H u u v).trans (retained_read_exact H hu v)

end Joint

variable {hs : List ℚ}

theorem History.original_omitted (path : History hs) (selected : Finset (Fin (hs.length + 1)))
    {budget tolerance : ℚ} (total : fineSquaredEnergy (path.fine 0) ≤ budget)
    (admitted : HiddenAdmits mass (hiddenGram selected (prefixRow hs))
      (budget - baseCharge (path.fine 0)) tolerance) :
    ∑ i ∈ selected, (loopRead (path.fine i) - visibleLoop (path.fine 0) (path.coarse i)) ^ 2 ≤
      tolerance := by
  rw [capture_energy] at total
  simp only [path.loop_at, add_sub_cancel_left]
  exact joint_error_le _ _ _ _ (by linarith only [total]) admitted

theorem History.original_retained (path : History hs) (selected : Finset (Fin (hs.length + 1)))
    (u : Pair) {budget tolerance : ℚ} (hu : 0 < pair mass u u)
    (total : fineSquaredEnergy (path.fine 0) ≤ budget)
    (admitted : HiddenAdmits mass (hiddenGram selected (fun i => residualRow mass (prefixRow hs i) u))
      (budget - baseCharge (path.fine 0) - charge mass u (read u (coordinates (path.fine 0)))) tolerance) :
    let captured := read u (coordinates (path.fine 0))
    ∑ i ∈ selected, (loopRead (path.fine i) -
      (visibleLoop (path.fine 0) (path.coarse i) + prediction mass (prefixRow hs i) u captured)) ^ 2 ≤
      tolerance := by
  rw [capture_energy] at total
  dsimp only
  simp only [path.loop_at, add_sub_add_left_eq_sub]
  exact retained_joint_error_le _ _ _ _ _ hu total admitted

/-- A weighted sum of the predicted full circulations reproduces the same sum along
    the original fine history, including each prefix's actual affine contribution. -/
theorem History.weighted_loop_exact (path : History hs) (selected : Finset (Fin (hs.length + 1)))
    (weights : Fin (hs.length + 1) → ℚ) :
    let u := weightedRow selected (prefixRow hs) weights
    let captured := read u (coordinates (path.fine 0))
    0 < pair mass u u →
      (∑ i ∈ selected, weights i * (visibleLoop (path.fine 0) (path.coarse i) +
        prediction mass (prefixRow hs i) u captured)) =
      ∑ i ∈ selected, weights i * loopRead (path.fine i) := by
  dsimp only
  intro hu
  simp only [path.loop_at, mul_add, Finset.sum_add_distrib, add_right_inj]
  rw [weighted_prediction_exact _ _ _ _ _ hu, weightedRow_read]

theorem History.both_exact (path : History hs) (selected : Finset (Fin (hs.length + 1)))
    (held : Pair) (electric : held 0 = coordinates (path.fine 0) 0)
    (magnetic : held 1 = coordinates (path.fine 0) 1) :
    ∑ i ∈ selected, (loopRead (path.fine i) -
      (visibleLoop (path.fine 0) (path.coarse i) + read (prefixRow hs i) held)) ^ 2 = 0 := by
  have exactPair : held = coordinates (path.fine 0) := by
    funext j
    fin_cases j
    · exact electric
    · exact magnetic
  simp [path.loop_at, exactPair]

namespace Controls

/-- These unequal positive durations have complementary Cayley half angles. -/
def durations : List ℚ := [1, 53 / 90]

abbrev Prefix := Fin (durations.length + 1)

def rows : Prefix → Pair := prefixRow durations

def endpoints : Finset Prefix := {0, 2}

theorem mixed_rows :
    rows 0 = ![-1 / 40, 0] ∧ rows 1 = ![37 / 5720, -9 / 143] ∧
      rows 2 = ![1 / 40, 0] ∧
      prefixRow durations.reverse 1 = ![-37 / 5720, -9 / 143] ∧
      rowStep (frequencySquared mass) durations.sum currentRow = ![15679 / 1008760, -1287 / 25219] := by
  decide +kernel

/-- Both components contribute to the signed middle read. Any coarse and stationary
    contributions in this history are evaluated at that same prefix. -/
theorem mixed_affine_reads (path : History durations) (captured : coordinates (path.fine 0) = ![1, 1]) :
    loopRead (path.fine 0) = visibleLoop (path.fine 0) (path.coarse 0) - 1 / 40 ∧
      loopRead (path.fine 1) = visibleLoop (path.fine 0) (path.coarse 1) - 323 / 5720 ∧
      loopRead (path.fine 2) = visibleLoop (path.fine 0) (path.coarse 2) + 1 / 40 := by
  have zero : read (prefixRow durations 0) ![1, 1] = -(1 / 40 : ℚ) := by decide +kernel
  have one : read (prefixRow durations 1) ![1, 1] = -(323 / 5720 : ℚ) := by decide +kernel
  have two : read (prefixRow durations 2) ![1, 1] = (1 / 40 : ℚ) := by decide +kernel
  simp only [path.loop_at, captured, zero, one, two, sub_eq_add_neg, and_self]

theorem order_controls :
    rows 1 ≠ prefixRow durations.reverse 1 ∧
      wordMatrix (frequencySquared mass) durations = -(1 : Plane) ∧
      wordMatrix (frequencySquared mass) durations.reverse = wordMatrix (frequencySquared mass) durations ∧
      rows 2 ≠ rowStep (frequencySquared mass) durations.sum currentRow := by
  decide +kernel

/-- Changing the generator removes the commutation used to append a step on the row's right. -/
theorem different_generators :
    stepMatrix 1 1 * stepMatrix 4 1 ≠ stepMatrix 4 1 * stepMatrix 1 1 := by decide +kernel

theorem mixed_grams :
    hiddenGram Finset.univ rows = ⟨42267 / 32718400, -333 / 817960, 81 / 20449⟩ ∧
      hiddenGram Finset.univ (fun i => residualRow mass (rows i) currentRow) = ⟨0, 0, 81 / 20449⟩ ∧
      hiddenGram endpoints rows = ⟨1 / 800, 0, 0⟩ ∧
      hiddenGram endpoints (fun i => residualRow mass (rows i) currentRow) = ⟨0, 0, 0⟩ := by
  decide +kernel

/-- Single-prefix admission at the unit-energy gain does not certify the joint tolerance.
    At 1/225 the diagonal slacks are positive and the determinant fails. -/
theorem joint_controls :
    (∀ i : Prefix, HiddenAdmits mass (hiddenGram {i} rows) 1 (9 / 4240)) ∧
      ¬ HiddenAdmits mass (hiddenGram Finset.univ rows) 1 (9 / 4240) ∧
      (0 < (1 / 225) * mass.electric - (hiddenGram Finset.univ rows).first ∧
       0 < (1 / 225) * mass.magnetic - (hiddenGram Finset.univ rows).second ∧
       ¬ HiddenAdmits mass (hiddenGram Finset.univ rows) 1 (1 / 225)) ∧
      HiddenAdmits mass (hiddenGram Finset.univ rows) 1 (1 / 220) := by
  decide +kernel

theorem one_admits {remaining tolerance : ℚ} (radius : 0 ≤ remaining) :
    HiddenAdmits mass (hiddenGram Finset.univ (fun i => residualRow mass (rows i) currentRow))
      remaining tolerance ↔ remaining * (81 / 40898) ≤ tolerance := by
  rw [mixed_grams.2.1]
  simp only [HiddenAdmits, mass, mul_zero, sub_zero, neg_zero, zero_pow (by decide : 2 ≠ 0)]
  constructor
  · intro h
    linarith only [h.2.1]
  · intro feasible
    have tNonneg := (mul_nonneg radius (by norm_num : (0 : ℚ) ≤ 81 / 40898)).trans feasible
    have electric := mul_nonneg tNonneg (by norm_num : (0 : ℚ) ≤ 53 / 180)
    have magnetic : 0 ≤ tolerance * 2 - remaining * (81 / 20449) := by linarith only [feasible]
    exact ⟨electric, magnetic, mul_nonneg electric magnetic⟩

private def zeroCoarse : State 16 8 := ⟨0, 0⟩

private def witnessPath : History durations :=
  assemble (fun _ => zeroCoarse) (by decide +kernel)
    (fun _ => by simp [zeroCoarse, CoarseVacuumMidpoint, RemeshingWhitneyAnnulusTimeEdge.midpoint])
    0 ![9 / 5, 0]

/-- An actual fine vacuum history within the unit original energy budget has individually
    admissible loop errors whose sum exceeds the common single-prefix tolerance. -/
theorem original_joint_counterexample :
    ∃ path : History durations, fineSquaredEnergy (path.fine 0) = 477 / 500 ∧
      (∀ i : Prefix, (loopRead (path.fine i) - visibleLoop (path.fine 0) (path.coarse i)) ^ 2 ≤ 9 / 4240) ∧
      (∑ i : Prefix, (loopRead (path.fine i) - visibleLoop (path.fine 0) (path.coarse i)) ^ 2) =
        3423627 / 817960000 ∧ (9 / 4240 : ℚ) < 3423627 / 817960000 := by
  have start : witnessPath.fine 0 = field zeroCoarse 0 ![9 / 5, 0] := by
    change field _ _ (prefixPulse _ 0 _) = _
    rw [prefixPulse_zero]
  have coord : coordinates (witnessPath.fine 0) = ![9 / 5, 0] := by rw [start, field_coordinates]
  have err (i : Prefix) : loopRead (witnessPath.fine i) -
      visibleLoop (witnessPath.fine 0) (witnessPath.coarse i) = read (rows i) ![9 / 5, 0] := by
    rw [witnessPath.loop_at, add_sub_cancel_left, coord]
    rfl
  refine ⟨witnessPath, ?_, ?_⟩
  · rw [start, field_energy]
    decide +kernel
  · simp only [err]
    decide +kernel

end Controls

end Max.RemeshingAnnulusLoopWord

/-- info: 'Max.RemeshingAnnulusLoopWord.original_existsUnique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingAnnulusLoopWord.original_existsUnique

/-- info: 'Max.RemeshingAnnulusLoopWord.History.original_omitted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingAnnulusLoopWord.History.original_omitted

/-- info: 'Max.RemeshingAnnulusLoopWord.History.original_retained' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingAnnulusLoopWord.History.original_retained

/-- info: 'Max.RemeshingAnnulusLoopWord.History.both_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingAnnulusLoopWord.History.both_exact

/-- info: 'Max.RemeshingAnnulusLoopWord.Controls.original_joint_counterexample' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingAnnulusLoopWord.Controls.original_joint_counterexample
