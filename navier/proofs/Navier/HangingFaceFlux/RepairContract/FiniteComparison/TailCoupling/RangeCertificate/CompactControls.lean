import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate.CompactKernel

/-! Exact order-one controls on both native hanging subfaces. All coefficient checks reduce
sparse rational expressions in the Lean kernel. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate

open Matrix PhysicalRTk PhysicalRTk.Analytic
open RectangularSweep (Cell)

private def terms {ι : Type*} [DecidableEq ι] (ts : List (ι × ℚ)) : ι → ℚ :=
  (ts.map fun (i, x) => Pi.single i x).sum

private theorem mulVec_terms {ι ρ : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ρ ι ℚ)
    (ts : List (ι × ℚ)) (i : ρ) : (M *ᵥ terms ts) i = (ts.map (fun p => M i p.1 * p.2)).sum := by
  induction ts with
  | nil => simp [terms]
  | cons p ts ih =>
    rcases p with ⟨j, x⟩
    unfold terms at ih ⊢
    simp only [List.map_cons, List.sum_cons, mulVec_add, mulVec_single, Pi.add_apply, ih]
    rfl

private abbrev Pad := Fin (fieldSize five.rects.length 1)

private def pad (r : Fin 5) (c : Fin 2) (a b : Fin 3) : Pad :=
  ⟨((r.val * 2 + c.val) * 3 + a.val) * 3 + b.val, by change _ < 90; omega⟩

private def sx (r : Cell) (a : Fin 3) (b : Fin 2) : Slot 1 := (r, .inl (a,b))
private def sy (r : Cell) (a : Fin 2) (b : Fin 3) : Slot 1 := (r, .inr (a,b))

private def compactTerms (upper : Bool) : List (Slot 1 × ℚ) :=
  let r := packetCellToSweep (if upper then 3 else 1)
  [(sx r 0 1, -1), (sx r 1 1, 1), (sy r 0 0, 1 / 3), (sy r 0 2, -1 / 3)]

/-- Physical curl of `(1-X)Y(1-Y)` on just the selected fine cell. Its east, north and south
normal vanish, and its west normal is affine with zero mean. -/
def halfDefect (upper : Bool) : Slot 1 → ℚ := terms (compactTerms upper)

private def paddedTerms (upper : Bool) : List (Pad × ℚ) :=
  let r : Fin 5 := if upper then 2 else 1
  [(pad r 0 0 0, 2), (pad r 0 1 0, -2), (pad r 0 0 1, -4), (pad r 0 1 1, 4),
   (pad r 1 0 1, 2), (pad r 1 0 2, -2)]

private theorem half_convert (upper : Bool) :
    legendreToPadded 1 *ᵥ halfDefect upper = terms (paddedTerms upper) := by
  funext i
  rw [halfDefect, mulVec_terms]
  revert i upper
  decide +kernel

/-- Apply the raw native functional after the compact basis change. -/
private theorem apply_compact {k : ℕ} (y : Slot k → ℚ) (i : RangeCertificate.Row k) :
    (compactNativeMatrix k *ᵥ y) i = (rowMatrix five k (nativeRows five k) *ᵥ
      (legendreToPadded k *ᵥ y)) (rawRowIndex k i) := by
  rw [mulVec_mulVec]
  rfl

/-- On the selected half the native coarse-minus-fine polynomial is `-2 + 4t`.
Every other row of the intact matrix, including the opposite half, gives zero. -/
theorem halfDefect_rows (upper : Bool) (i : RangeCertificate.Row 1) :
    (compactNativeMatrix 1 *ᵥ halfDefect upper) i =
      let j := if upper then 1 else 0
      if rawNativeRow 1 i = .vtrace 0 (j+1) (some j) 0 0 then -2
      else if rawNativeRow 1 i = .vtrace 0 (j+1) (some j) 0 1 then 4 else 0 := by
  rw [apply_compact, half_convert, mulVec_terms]
  revert i upper
  decide +kernel

/-- The two selected residuals occur at different positions of the typed row array. -/
theorem halfDefect_slots :
    rawNativeRow 1 20 = .vtrace 0 1 (some 0) 0 0 ∧ rawNativeRow 1 21 = .vtrace 0 1 (some 0) 0 1 ∧
    rawNativeRow 1 22 = .vtrace 0 2 (some 1) 0 0 ∧ rawNativeRow 1 23 = .vtrace 0 2 (some 1) 0 1 := by
  decide +kernel


/-- Removing just the selected subface family admits the localized defect. The complete
matrix detects it at the constant coefficient of that same subface. -/
theorem halfDefect_omission (upper : Bool) :
    let j := if upper then 1 else 0
    (∀ i : RangeCertificate.Row 1, (∀ m, rawNativeRow 1 i ≠ .vtrace 0 (j+1) (some j) 0 m) →
      (compactNativeMatrix 1 *ᵥ halfDefect upper) i = 0) ∧
    (compactNativeMatrix 1 *ᵥ halfDefect upper) (if upper then 22 else 20) = -2 := by
  dsimp only
  constructor
  · intro i h
    simp only [halfDefect_rows, if_neg (h 0), if_neg (h 1)]
  · cases upper <;> simp [halfDefect_rows, halfDefect_slots.1, halfDefect_slots.2.2.1]

private def traceCoeff (v : Pad → ℚ) (r : ℕ) (east : Bool) (b : ℕ) : ℚ :=
  if east then ∑ a ∈ Finset.range 3, fc v r 0 a b else fc v r 0 0 b

private theorem affine_trace (v : Pad → ℚ) (r : ℕ) (east : Bool) (t : ℝ) (c d : ℚ)
    (h : traceCoeff v r east 0 = c ∧ traceCoeff v r east 1 = d ∧ traceCoeff v r east 2 = 0) :
    fieldPoly 1 v r 0 (if east then 1 else 0) t = (c : ℝ) + (d : ℝ) * t := by
  have hpoly : fieldPoly 1 v r 0 (if east then 1 else 0) t =
      ∑ b ∈ Finset.range 3, (traceCoeff v r east b : ℝ) * t ^ b := by
    cases east <;> simp [traceCoeff, fieldPoly_one_X, fieldPoly_zero_X]
  rw [hpoly]
  simp [Finset.sum_range_succ, h.1, h.2.1, h.2.2]

/-- The actual positive-x normal on the selected fine west face is nonconstant. -/
theorem halfDefect_trace (upper : Bool) (t : ℝ) :
    fieldPoly 1 (legendreToPadded 1 *ᵥ halfDefect upper) (if upper then 2 else 1) 0 0 t =
      2 - 4 * t := by
  rw [half_convert]
  have hc : ∀ u : Bool,
      let f := traceCoeff (terms (paddedTerms u)) (if u then 2 else 1) false
      f 0 = 2 ∧ f 1 = -4 ∧ f 2 = 0 := by decide +kernel
  have h := affine_trace _ _ false t 2 (-4) (hc upper)
  push_cast at h
  linarith

private def matchingTerms : List (Slot 1 × ℚ) :=
  let c := packetCellToSweep 0
  let l := packetCellToSweep 1
  let u := packetCellToSweep 3
  [(sx c 0 1, -1 / 2), (sx c 1 1, -1 / 2), (sy c 0 0, -1 / 6), (sy c 0 2, 1 / 6),
   (sx l 0 0, 1 / 4), (sx l 1 0, -1 / 4), (sx l 0 1, -1 / 4), (sx l 1 1, 1 / 4),
   (sy l 0 0, 1 / 3), (sy l 0 1, 1 / 4), (sy l 0 2, -1 / 12),
   (sx u 0 0, -1 / 4), (sx u 1 0, 1 / 4), (sx u 0 1, -1 / 4), (sx u 1 1, 1 / 4),
   (sy u 0 0, 1 / 3), (sy u 0 1, -1 / 4), (sy u 0 2, -1 / 12)]

/-- A compact field whose positive-x normal matches across both hanging halves. -/
def matchingField : Slot 1 → ℚ := terms matchingTerms

private def matchingPaddedTerms : List (Pad × ℚ) :=
  [(pad 0 0 1 0, 1), (pad 0 0 1 1, -2), (pad 0 1 0 1, -1), (pad 0 1 0 2, 1),
   (pad 1 0 0 0, 1), (pad 1 0 1 0, -1), (pad 1 0 0 1, -1), (pad 1 0 1 1, 1),
   (pad 1 1 0 1, 1), (pad 1 1 0 2, -1 / 2), (pad 2 0 0 1, -1), (pad 2 0 1 1, 1),
   (pad 2 1 0 0, 1 / 2), (pad 2 1 0 2, -1 / 2)]

private theorem matching_convert : legendreToPadded 1 *ᵥ matchingField = terms matchingPaddedTerms := by
  funext i
  rw [matchingField, mulVec_terms]
  revert i
  decide +kernel

theorem matchingField_rows : compactNativeMatrix 1 *ᵥ matchingField = 0 := by
  funext i
  rw [apply_compact, matching_convert, mulVec_terms]
  revert i
  decide +kernel

/-- For the conforming field, the coarse and fine positive-x normals agree as polynomials
on each entire half. Their respective values at the two exterior endpoints are `1` and `-1`. -/
theorem matchingField_traces (t : ℝ) :
    let f := fieldPoly 1 (legendreToPadded 1 *ᵥ matchingField)
    f 0 0 1 (t/2) = 1 - t ∧ f 1 0 0 t = 1 - t ∧
    f 0 0 1 ((1+t)/2) = -t ∧ f 2 0 0 t = -t := by
  rw [matching_convert]
  let v := terms matchingPaddedTerms
  have hc : traceCoeff v 0 true 0 = 1 ∧ traceCoeff v 0 true 1 = -2 ∧ traceCoeff v 0 true 2 = 0 := by
    decide +kernel
  have hl : traceCoeff v 1 false 0 = 1 ∧ traceCoeff v 1 false 1 = -1 ∧ traceCoeff v 1 false 2 = 0 := by
    decide +kernel
  have hu : traceCoeff v 2 false 0 = 0 ∧ traceCoeff v 2 false 1 = -1 ∧ traceCoeff v 2 false 2 = 0 := by
    decide +kernel
  dsimp only
  have h₀ := affine_trace v 0 true (t/2) _ _ hc
  have h₁ := affine_trace v 1 false t _ _ hl
  have h₂ := affine_trace v 0 true ((1+t)/2) _ _ hc
  have h₃ := affine_trace v 2 false t _ _ hu
  norm_num at h₀ h₁ h₂ h₃
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Each single-half defect gives an actual field outside the physical weak kernel. -/
theorem halfDefect_not_mem_weakKernel (upper : Bool) :
    evaluate 1 (fun s => (halfDefect upper s : ℝ)) ∉ RectangularSweep.RT0Weak.weakKernel := by
  intro hmem
  have hzero := (compactNativeMatrix_rat_iff 1 (halfDefect upper)).mpr hmem
  have h := (halfDefect_omission upper).2
  rw [hzero] at h
  norm_num at h

/-- The measured conforming field with its two nonzero traces belongs to the weak kernel. -/
theorem matchingField_mem_weakKernel :
    evaluate 1 (fun s => (matchingField s : ℝ)) ∈ RectangularSweep.RT0Weak.weakKernel :=
  (compactNativeMatrix_rat_iff 1 matchingField).mp matchingField_rows

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate
