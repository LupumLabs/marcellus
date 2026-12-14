import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate.BasisConversion
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate.FiveCell

/-! Native divergence, jump and exterior rows on compact Legendre inputs. The defect on each
cell or segment is expressed in local monomials, in `PhysicalRTk.nativeRows five k` order.
A multiplier array expressed in another residual basis requires its own conversion. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate

open Matrix PhysicalRTk

private theorem length_flatMap_fixed {α β : Type*} (l : List α) (f : α → List β)
    (n : ℕ) (h : ∀ x, (f x).length = n) : (l.flatMap f).length = l.length * n := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, h, Nat.succ_mul, Nat.add_comm]

private theorem divRows_length_five (k : ℕ) :
    (divRows five.rects.length k).length = 5 * (k + 1) * (k + 1) := by
  unfold divRows
  rw [length_flatMap_fixed _ _ ((k + 1) * (k + 1))]
  · simp [five, Nat.mul_assoc]
  · intro r
    rw [length_flatMap_fixed _ _ (k + 1)]
    · simp
    · simp

/-- Five divergence blocks of `(k+1)²` rows and fifteen face blocks of `k+1` rows. -/
theorem nativeRows_length (k : ℕ) : (nativeRows five k).length = 5 * (k + 1) * (k + 4) := by
  simp only [nativeRows, List.length_append, divRows_length_five, vtraceRows, htraceRows, normalRows]
  rw [length_flatMap_fixed _ _ (k + 1) (by simp),
    length_flatMap_fixed _ _ (k + 1) (by simp), length_flatMap_fixed _ _ (k + 1) (by simp)]
  simp [five]
  ring

/-- The flat index reads the actual native row list. Both hanging subfaces occur in its
vertical-face block, after the five divergence blocks. -/
def rawRowIndex (k : ℕ) : RangeCertificate.Row k ≃ Fin (nativeRows five k).length :=
  finCongr (nativeRows_length k).symm

def rawNativeRow (k : ℕ) (i : RangeCertificate.Row k) : PhysicalRTk.Row :=
  (nativeRows five k).get (rawRowIndex k i)

/-- Native residual position of mode `m` on the lower or upper hanging half. -/
def hangingRowIndex (k : ℕ) (upper : Bool) (m : Fin (k+1)) : RangeCertificate.Row k :=
  ⟨5 * (k+1) * (k+1) + (if upper then k+1 else 0) + m.val, by
    rw [show 5 * (k+1) * (k+4) = 5 * (k+1) * (k+1) + 15 * (k+1) by ring]
    cases upper <;> simp <;> omega⟩

private def hangingBlock (k : ℕ) (upper : Bool) : List PhysicalRTk.Row :=
  (List.range (k+1)).map fun m =>
    if upper then .vtrace 0 2 (some 1) 0 m else .vtrace 0 1 (some 0) 0 m

/-- The first two native face blocks read all normal coefficients on the two different
hanging subfaces after the five divergence blocks, at every order including zero. -/
theorem rawNativeRow_hanging (k : ℕ) (upper : Bool) (m : Fin (k+1)) :
    rawNativeRow k (hangingRowIndex k upper m) =
      if upper then .vtrace 0 2 (some 1) 0 m.val else .vtrace 0 1 (some 0) 0 m.val := by
  have hprefix : ∃ tail, nativeRows five k = divRows five.rects.length k ++
      (hangingBlock k false ++ (hangingBlock k true ++ tail)) := by
    refine ⟨vtraceRows [(1, 3, none), (2, 4, none)] 0 k ++ htraceRows five.hfaces 1 k ++
      normalRows five.exterior k, ?_⟩
    simp [nativeRows, five, vtraceRows, hangingBlock, List.append_assoc]
  obtain ⟨tail, ht⟩ := hprefix
  suffices h : (nativeRows five k)[(hangingRowIndex k upper m).val]? =
      some (if upper then .vtrace 0 2 (some 1) 0 m.val else .vtrace 0 1 (some 0) 0 m.val) by
    exact (List.getElem?_eq_some_iff.mp h).choose_spec
  have hlen (u : Bool) : (hangingBlock k u).length = k+1 := by simp [hangingBlock]
  rw [ht, List.getElem?_append_right (by rw [divRows_length_five]; simp only [hangingRowIndex, Fin.val_mk]; omega),
    divRows_length_five]
  change (_ ++ _)[5 * (k+1) * (k+1) + (if upper then k+1 else 0) + m.val -
      5 * (k+1) * (k+1)]? = _
  rw [show 5 * (k+1) * (k+1) + (if upper then k+1 else 0) + m.val - 5 * (k+1) * (k+1) =
      (if upper then k+1 else 0) + m.val by omega]
  cases upper
  · simp only [Bool.false_eq_true, if_false, zero_add]
    rw [List.getElem?_append_left (by rw [hlen]; exact m.isLt)]
    simp [hangingBlock, List.getElem?_range m.isLt]
  · simp only [if_true]
    rw [List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [hlen]; exact m.isLt)]
    simp [hangingBlock, List.getElem?_range m.isLt]

/-- Each entry applies one named physical defect to a converted tensor mode. -/
def compactNativeMatrix (k : ℕ) : Matrix (RangeCertificate.Row k) (Slot k) ℚ :=
  fun i => (rowMatrix five k (nativeRows five k) * legendreToPadded k) (rawRowIndex k i)

theorem compactNativeMatrix_entry (k : ℕ) (i : RangeCertificate.Row k) (s : Slot k) :
    compactNativeMatrix k i s = rowValue five k (rawNativeRow k i) ((legendreToPadded k).col s) :=
  rfl

private theorem pad_mul_conversion (k : ℕ) :
    rowMatrix five k (padRows five.rects.length k) * legendreToPadded k = 0 := by
  ext i s
  change rowValue five k ((padRows five.rects.length k).get i) ((legendreToPadded k).col s) = 0
  generalize he : (padRows five.rects.length k).get i = row
  have hi := (padRows five.rects.length k).get_mem i
  rw [he] at hi
  simp only [padRows, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_map] at hi
  obtain ⟨r, hr, ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩⟩ := hi
  · rw [rowValue_pad _ _ _ _ _ hr (by decide) ha (by omega),
      fc_conversion s hr (by decide) ha (by omega)]
    rcases s with ⟨i, ⟨p, q⟩ | ⟨p, q⟩⟩
    · simp [componentNumber, degrees, modeCoeff, show ¬ k + 1 < q.val + 1 by omega]
    · simp [componentNumber]
  · rw [rowValue_pad _ _ _ _ _ hr (by decide) (by omega) hb,
      fc_conversion s hr (by decide) (by omega) hb]
    rcases s with ⟨i, ⟨p, q⟩ | ⟨p, q⟩⟩
    · simp [componentNumber]
    · simp [componentNumber, degrees, modeCoeff, show ¬ k + 1 < p.val + 1 by omega]

private theorem cast_mulVec_comp {α β γ : Type*} [Fintype β] [Fintype γ]
    (U : Matrix α β ℚ) (T : Matrix β γ ℚ) (y : γ → ℝ) :
    U.map (Rat.castHom ℝ) *ᵥ (T.map (Rat.castHom ℝ) *ᵥ y) =
      (U * T).map (Rat.castHom ℝ) *ᵥ y := by
  rw [mulVec_mulVec]
  congr 1
  ext i j
  exact (RingHom.map_matrix_mul U T i j (Rat.castHom ℝ)).symm

/-- Every compact real input has zero padding. Its residual is the complete original native
residual on the very same converted field. -/
theorem compact_rows_zero_iff_padded (k : ℕ) (y : Slot k → ℝ) :
    (compactNativeMatrix k).map (Rat.castHom ℝ) *ᵥ y = 0 ↔
      (padded five k (nativeRows five k)).map (Rat.castHom ℝ) *ᵥ
        ((legendreToPadded k).map (Rat.castHom ℝ) *ᵥ y) = 0 := by
  have hpad : (rowMatrix five k (padRows five.rects.length k)).map (Rat.castHom ℝ) *ᵥ
      ((legendreToPadded k).map (Rat.castHom ℝ) *ᵥ y) = 0 := by
    rw [cast_mulVec_comp, pad_mul_conversion]
    simp
  rw [padded, fromRows_map, fromRows_mulVec, hpad, cast_mulVec_comp]
  constructor
  · intro h
    funext i
    cases i with
    | inl j => rfl
    | inr j =>
      obtain ⟨r, rfl⟩ := (rawRowIndex k).surjective j
      exact congrFun h r
  · intro h
    funext r
    exact congrFun h (.inr (rawRowIndex k r))

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate
