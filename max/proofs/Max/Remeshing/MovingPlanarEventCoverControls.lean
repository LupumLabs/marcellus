import Max.Remeshing.MovingPlanarEventCover

namespace Max.MovingPlanar.EventCoverControls

open BranchHeatRootCover Polynomial
open scoped BigOperators

set_option autoImplicit false


private def emptyColumns : Columns 0 := Fin.elim0
private def columns : Columns 2 := unitStepColumns emptyColumns
private def guards : UnitStepGuards columns := unitStepGuards emptyColumns

private theorem col0 : columns 0 = X := guards.lower_eq
private theorem col1 : columns 1 = 1 - X := guards.upper_eq

private def records (i : Fin 2) : Isolator 2 :=
  if i = 0 then ⟨0, -1 / 4, 1 / 4, by norm_num⟩ else ⟨1, 3 / 4, 5 / 4, by norm_num⟩

private theorem seed_eq (i : Fin 2) : (records i).seed = i := by
  fin_cases i <;> decide +kernel

private theorem nonzero_column (j : Fin 2) : columns j ≠ 0 := by
  fin_cases j
  · change columns 0 ≠ 0
    rw [col0]
    exact X_ne_zero
  · change columns 1 ≠ 0
    rw [col1]
    intro h
    have h0 := congrArg (fun p : ℚ[X] => p.eval 0) h
    simp at h0

private noncomputable def endpoint (j : Fin 2) : ℝ := if j = 0 then 0 else 1

private theorem roots_eq (j : Fin 2) : realRoots (columns j) = {endpoint j} := by
  classical
  ext t
  rw [mem_realRoots (nonzero_column j), Finset.mem_singleton]
  fin_cases j
  · change realEval (columns 0) t = 0 ↔ t = endpoint 0
    simp [col0, realEval, endpoint]
  · change realEval (columns 1) t = 0 ↔ t = endpoint 1
    rw [show realEval (columns 1) t = 1 - t by simp [col1, realEval]]
    change 1 - t = 0 ↔ t = 1
    exact sub_eq_zero.trans eq_comm

private theorem endpoint_mem (i j : Fin 2) : endpoint j ∈ (records i).interval ↔ i = j := by
  fin_cases i <;> fin_cases j <;> norm_num [endpoint, records, Isolator.interval]

private def count (i j : Fin 2) : ℕ := if i = j then 1 else 0

private theorem count_correct (i j : Fin 2) :
    count i j = (intervalRoots (columns j) (records i)).card := by
  classical
  unfold intervalRoots
  rw [roots_eq, Finset.filter_singleton]
  by_cases h : i = j
  · have hmem := (endpoint_mem i j).mpr h
    simp only [count, if_pos h, if_pos hmem, Finset.card_singleton]
  · have hmem : endpoint j ∉ (records i).interval := fun hi => h ((endpoint_mem i j).mp hi)
    simp only [count, if_neg h, if_neg hmem, Finset.card_empty]

private def cover : VerifiedCover columns 2 where
  records := records
  nonzero := nonzero_column
  ordered := by
    intro i j h
    change i.val < j.val at h
    have hi : i = 0 := Fin.ext (by have := j.isLt; omega)
    have hj : j = 1 := Fin.ext (by have := j.isLt; omega)
    rw [hi, hj]
    norm_num [records]
  endpoints := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [records, col0, col1]
  total := fun _ => 1
  localCount := count
  gcdCount := count
  total_correct := fun j => by classical simp [roots_eq j]
  local_correct := count_correct
  gcd_correct := by
    intro i j h
    have eq : i = j := by simpa [count] using h
    subst j
    rw [seed_eq, EuclideanDomain.gcd_self]
    exact count_correct i i
  seed_count := by intro i; simp [seed_eq, count]
  local_le_one := by intro i j; by_cases h : i = j <;> simp [count, h]
  gcd_count := fun _ _ h => h
  count_sum := by intro j; simp [count]

private def requiresLowerPositive (signs : Fin 2 → SignType) : Bool := decide (0 < signs 0)
private def requiresUpperPositive (signs : Fin 2 → SignType) : Bool := decide (0 < signs 1)

private theorem exactLeftRoot : cover.root 0 = 0 := by
  symm
  apply cover.eq_root_of_seed
  · change realEval (columns 0) 0 = 0
    simp [realEval, col0]
  · norm_num [cover, records, Isolator.interval]

private theorem exactRightRoot : cover.root 1 = 1 := by
  symm
  apply cover.eq_root_of_seed
  · change realEval (columns 1) 1 = 0
    simp [realEval, col1]
  · norm_num [cover, records, Isolator.interval]

private theorem includedSector (s : Fin 3) :
    guards.includes (cover.sectorSigns s) = true ↔
      0 ≤ (cover.sectorSample s : ℝ) ∧ (cover.sectorSample s : ℝ) ≤ 1 :=
  cover.cellIncluded_iff guards (i := .inr s) (cover.sample_mem_sector s)

private theorem eq_false_of_not_true {b : Bool} (h : ¬ b = true) : b = false := by
  cases b <;> simp_all

theorem selectedCells :
    (∀ i : Fin 2, guards.includes (cover.sectionSigns i) = true) ∧
      guards.includes (cover.sectorSigns 0) = false ∧
      guards.includes (cover.sectorSigns 1) = true ∧
      guards.includes (cover.sectorSigns 2) = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    apply (cover.cellIncluded_iff guards
      (show cover.root i ∈ cover.cell (.inl i) from rfl)).mpr
    fin_cases i
    · change 0 ≤ cover.root 0 ∧ cover.root 0 ≤ 1
      simp [exactLeftRoot]
    · change 0 ≤ cover.root 1 ∧ cover.root 1 ≤ 1
      simp [exactRightRoot]
  · apply eq_false_of_not_true
    rw [includedSector]
    rw [show cover.sectorSample 0 = -5 / 4 by decide +kernel]
    norm_num
  · apply (includedSector 1).mpr
    rw [show cover.sectorSample 1 = 1 / 2 by decide +kernel]
    norm_num
  · apply eq_false_of_not_true
    rw [includedSector]
    rw [show cover.sectorSample 2 = 9 / 4 by decide +kernel]
    norm_num

theorem endpointsAreTested :
    cover.checkGuardedUnitStep guards (fun signs => guards.includes signs) = true ∧
      cover.checkGuardedUnitStep guards requiresLowerPositive = false ∧
      cover.checkGuardedUnitStep guards requiresUpperPositive = false := by
  refine ⟨(cover.checkGuardedUnitStep_eq_true_iff guards _).mpr ?_, ?_, ?_⟩
  · intro t h0 h1
    exact (guards.includes_signsAt_eq_true_iff t).mpr ⟨h0, h1⟩
  · apply eq_false_of_not_true
    intro h
    have endpoint := (cover.checkGuardedUnitStep_eq_true_iff guards _).mp h 0 (by norm_num) (by norm_num)
    simp [requiresLowerPositive, signsAt, realEval, col0] at endpoint
  · apply eq_false_of_not_true
    intro h
    have endpoint := (cover.checkGuardedUnitStep_eq_true_iff guards _).mp h 1 (by norm_num) (by norm_num)
    simp [requiresUpperPositive, signsAt, realEval, col1] at endpoint

theorem originalColumnAdapter : checkUnitStep cover (fun _ => true) = true :=
  (checkUnitStep_eq_true_iff cover _).mpr (fun _ _ _ => rfl)

private def zeroInput : Columns 1 := fun _ => (⟨0, 0, 0⟩ : Quadratic).toPolynomial

private theorem zeroInput_eq (i : Fin 1) : zeroInput i = 0 := by
  simp [zeroInput, Quadratic.toPolynomial_eq]

private def zeroColumns : Columns 3 := unitStepColumns zeroInput

private theorem zeroColumns_original (i : Fin 1) : zeroColumns (i.castAdd 2) = 1 :=
  unitStepColumns_zero zeroInput i (zeroInput_eq i)

private theorem zeroColumns_guard (i : Fin 2) : zeroColumns (Fin.natAdd 1 i) = columns i := by
  calc
    _ = unitStepColumns emptyColumns (Fin.natAdd 0 i) := by
      simp only [zeroColumns, unitStepColumns, Fin.addCases_right]
    _ = _ := congrArg columns (Fin.ext (zero_add i.val))

private theorem one_roots : realRoots (1 : ℚ[X]) = ∅ := by
  classical
  ext t
  rw [mem_realRoots one_ne_zero]
  simp [realEval]

private def zeroRecords (i : Fin 2) : Isolator 3 :=
  let r := cover.records i
  ⟨Fin.natAdd 1 r.seed, r.lo, r.hi, r.proper⟩

private theorem zeroRecords_seed (i : Fin 2) :
    (zeroRecords i).seed = Fin.natAdd 1 (cover.records i).seed :=
  rfl

private theorem zeroRecords_intervalRoots (p : ℚ[X]) (i : Fin 2) :
    intervalRoots p (zeroRecords i) = intervalRoots p (cover.records i) := rfl

private def withNoRoots (f : Fin 2 → ℕ) (j : Fin 3) : ℕ :=
  Fin.addCases (motive := fun _ => ℕ) (fun _ : Fin 1 => 0) f j

@[simp] private theorem withNoRoots_left (f : Fin 2 → ℕ) (i : Fin 1) :
    withNoRoots f (i.castAdd 2) = 0 := by simp [withNoRoots]

@[simp] private theorem withNoRoots_right (f : Fin 2 → ℕ) (i : Fin 2) :
    withNoRoots f (Fin.natAdd 1 i) = f i := by simp [withNoRoots]

private def zeroCover : VerifiedCover zeroColumns 2 where
  records := zeroRecords
  nonzero := unitStepColumns_nonzero zeroInput
  ordered := cover.ordered
  endpoints := by
    intro i j
    refine Fin.addCases (m := 1) (n := 2) ?_ ?_ j
    · intro l
      simp [zeroColumns_original l]
    · intro r
      rw [zeroColumns_guard r]
      exact cover.endpoints i r
  total := withNoRoots cover.total
  localCount i := withNoRoots (cover.localCount i)
  gcdCount i := withNoRoots (cover.gcdCount i)
  total_correct := by
    intro j
    refine Fin.addCases (m := 1) (n := 2) ?_ ?_ j
    · intro l
      simp [zeroColumns_original l, one_roots]
    · intro r
      simpa only [withNoRoots_right, zeroColumns_guard r] using cover.total_correct r
  local_correct := by
    intro i j
    refine Fin.addCases (m := 1) (n := 2) ?_ ?_ j
    · intro l
      simp [zeroColumns_original l, intervalRoots, one_roots]
    · intro r
      simpa only [withNoRoots_right, zeroColumns_guard r, zeroRecords_intervalRoots] using
        cover.local_correct i r
  gcd_correct := by
    intro i j
    refine Fin.addCases (m := 1) (n := 2) ?_ ?_ j
    · intro l h
      simp at h
    · intro r h
      have h' : cover.localCount i r = 1 := by simpa only [withNoRoots_right] using h
      simpa only [withNoRoots_right, zeroRecords_seed, zeroColumns_guard, zeroRecords_intervalRoots] using
        cover.gcd_correct i r h'
  seed_count := by
    intro i
    simpa only [zeroRecords_seed, withNoRoots_right] using cover.seed_count i
  local_le_one := by
    intro i j
    refine Fin.addCases (m := 1) (n := 2) ?_ ?_ j
    · intro l
      simp
    · intro r
      simpa only [withNoRoots_right] using cover.local_le_one i r
  gcd_count := by
    intro i j
    refine Fin.addCases (m := 1) (n := 2) ?_ ?_ j
    · intro l h
      simp at h
    · intro r h
      have h' : cover.localCount i r = 1 := by simpa only [withNoRoots_right] using h
      simpa only [withNoRoots_right] using cover.gcd_count i r h'
  count_sum := by
    intro j
    refine Fin.addCases (m := 1) (n := 2) ?_ ?_ j
    · intro l
      simp
    · intro r
      simpa only [withNoRoots_right] using cover.count_sum r

private def requiresZero (signs : Fin 1 → SignType) : Bool := decide (signs 0 = 0)
private def requiresPositive (signs : Fin 1 → SignType) : Bool := decide (0 < signs 0)

theorem persistentZeroAdapter :
    checkUnitStep zeroCover requiresZero = true ∧ checkUnitStep zeroCover requiresPositive = false := by
  constructor
  · apply (checkUnitStep_eq_true_iff zeroCover _).mpr
    intro t _ _
    simp [requiresZero, signsAt, zeroInput_eq, realEval]
  · apply eq_false_of_not_true
    intro h
    have h0 := (checkUnitStep_eq_true_iff zeroCover _).mp h 0 (by norm_num) (by norm_num)
    simp [requiresPositive, signsAt, zeroInput_eq, realEval] at h0

end Max.MovingPlanar.EventCoverControls
