import Max.Remeshing.MovingPlanarCountedEventCover

namespace Max.MovingPlanar.CountedEventCoverControls

open BranchHeatRootCover

set_option autoImplicit false

private def irrationalColumn : Columns 1 := fun _ => (⟨-1, 0, 2⟩ : Quadratic).toPolynomial

private def irrationalRecords : Fin 4 → Isolator 3 :=
  ![⟨0, -3 / 4, -7 / 10, by norm_num⟩,
    ⟨1, -1 / 8, 1 / 8, by norm_num⟩,
    ⟨0, 7 / 10, 3 / 4, by norm_num⟩,
    ⟨2, 7 / 8, 9 / 8, by norm_num⟩]

private def acceptsNonzero (signs : Fin 1 → SignType) : Bool := decide (signs 0 ≠ 0)

private theorem confirmedResult {k n : ℕ} {p : Columns k} {records : Fin n → Isolator (k + 2)}
    (present : (checkDegreeTwoCover (unitStepColumns p) records).isSome = true)
    (accept : (Fin k → SignType) → Bool) (result : Bool)
    (expected : result = true ↔ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → accept (signsAt p t) = true) :
    checkCountedUnitStep p records accept = some result := by
  obtain ⟨cover, replayed⟩ := Option.isSome_iff_exists.mp present
  simp only [checkCountedUnitStep, replayed, Option.map_some, Option.some.injEq]
  exact Bool.eq_iff_iff.mpr ((checkUnitStep_eq_true_iff cover accept).trans expected.symm)

theorem interior_root_sign_forwarding :
    (checkDegreeTwoCover (unitStepColumns irrationalColumn) irrationalRecords).map
      (fun cover =>
        (unitStepOriginalSigns irrationalColumn (cover.sectorSigns 2) 0,
          unitStepOriginalSigns irrationalColumn (cover.sectionSigns 2) 0,
          unitStepOriginalSigns irrationalColumn (cover.sectorSigns 3) 0)) = some (-1, 0, 1) ∧
    checkCountedUnitStep irrationalColumn irrationalRecords acceptsNonzero = some false := by
  constructor
  · let p := unitStepColumns irrationalColumn
    have degree : (p 0).natDegree ≤ 2 := by decide +kernel
    have original (signs : Fin 3 → SignType) :
        unitStepOriginalSigns irrationalColumn signs 0 = signs 0 := by
      have nonzero : (irrationalColumn 0).support.Nonempty := by decide +kernel
      simp only [unitStepOriginalSigns, if_pos nonzero]
      rfl
    have computed : (checkDegreeTwoCover p irrationalRecords).map (fun cover =>
        (SignType.sign (evalDegreeTwo (p 0) (cover.sectorSample 2)), cover.sectionSigns 2 0,
          SignType.sign (evalDegreeTwo (p 0) (cover.sectorSample 3)))) = some (-1, 0, 1) := by
      decide +kernel
    simpa only [p, original, VerifiedCover.sectorSigns, evalDegreeTwo_eq_eval degree] using computed
  · apply confirmedResult (by decide +kernel) acceptsNonzero false
    simp only [Bool.false_eq_true, false_iff]
    intro h
    let t := Real.sqrt (1 / 2)
    have square : t ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have lower : 0 ≤ t := Real.sqrt_nonneg _
    have upper : t ≤ 1 := by nlinarith
    have root : realEval (irrationalColumn 0) t = 0 := by
      rw [irrationalColumn, Quadratic.realEval_toPolynomial]
      norm_num [Quadratic.eval]
      nlinarith
    simpa [acceptsNonzero, signsAt, root] using h t lower upper

theorem omitted_outside_root_rejected :
    checkCountedUnitStep irrationalColumn (fun i : Fin 3 => irrationalRecords i.succ) (fun _ => true) =
      none := by
  decide +kernel

private def repeatedColumn : Columns 1 := fun _ => (⟨1, -4, 4⟩ : Quadratic).toPolynomial

private def repeatedRecords : Fin 3 → Isolator 3 :=
  ![⟨1, -1 / 8, 1 / 8, by norm_num⟩,
    ⟨0, 3 / 8, 5 / 8, by norm_num⟩,
    ⟨2, 7 / 8, 9 / 8, by norm_num⟩]

theorem repeated_root_is_one_section :
    (checkDegreeTwoCover (unitStepColumns repeatedColumn) repeatedRecords).map
      (fun cover => (cover.total 0, cover.sectionSigns 1 0)) = some (1, 0) := by
  decide +kernel

private def sharedColumns : Columns 2 := fun i =>
  if i = 0 then (⟨-1, 1, 2⟩ : Quadratic).toPolynomial else (⟨-2, 3, 2⟩ : Quadratic).toPolynomial

private def sharedRecords : Fin 5 → Isolator 4 :=
  ![⟨1, -9 / 4, -7 / 4, by norm_num⟩,
    ⟨0, -5 / 4, -3 / 4, by norm_num⟩,
    ⟨2, -1 / 8, 1 / 8, by norm_num⟩,
    ⟨0, 3 / 8, 5 / 8, by norm_num⟩,
    ⟨3, 7 / 8, 9 / 8, by norm_num⟩]

theorem distinct_quadratics_share_a_section :
    (checkDegreeTwoCover (unitStepColumns sharedColumns) sharedRecords).map
      (fun cover => (cover.sectionSigns 3 0, cover.sectionSigns 3 1)) = some (0, 0) := by
  decide +kernel

private def separateColumns : Columns 2 := fun i =>
  if i = 0 then (⟨-1, 2, 0⟩ : Quadratic).toPolynomial else (⟨-2, 3, 0⟩ : Quadratic).toPolynomial

private def mergedRecords : Fin 3 → Isolator 4 :=
  ![⟨2, -1 / 8, 1 / 8, by norm_num⟩,
    ⟨0, 3 / 8, 3 / 4, by norm_num⟩,
    ⟨3, 7 / 8, 9 / 8, by norm_num⟩]

private def separatedRecords : Fin 4 → Isolator 4 :=
  ![⟨2, -1 / 8, 1 / 8, by norm_num⟩,
    ⟨0, 3 / 8, 7 / 12, by norm_num⟩,
    ⟨1, 7 / 12, 3 / 4, by norm_num⟩,
    ⟨3, 7 / 8, 9 / 8, by norm_num⟩]

theorem distinct_roots_must_have_separate_sections :
    checkCountedUnitStep separateColumns mergedRecords (fun _ => true) = none ∧
    checkCountedUnitStep separateColumns separatedRecords (fun _ => true) = some true := by
  constructor
  · decide +kernel
  · apply confirmedResult (by decide +kernel) (fun _ => true) true
    simp

end Max.MovingPlanar.CountedEventCoverControls
