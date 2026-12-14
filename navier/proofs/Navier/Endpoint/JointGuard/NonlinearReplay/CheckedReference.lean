import Navier.Endpoint.JointGuard.NonlinearReplay.AcceptedReplay
import Mathlib.Tactic.Eval

/-! Exact flat-initial 88-cell reference through time five eighths, with one switch at one half.
The elaborator proposes checkpoints. The kernel verifies the transitions, tubes and affine bounds. -/

namespace Navier.Endpoint.JointGuard.NonlinearReplay.CheckedReference

open DirectionalBenchmark.Replay
open Finset MeasureTheory

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
set_option Elab.async false

abbrev blocks : ℕ+ := 11

noncomputable def parameter : ReplayParameter := ⟨1 / 20, by norm_num, le_rfl⟩

def shiftedAt (tick : ℕ) : Bool := decide (44 ≤ tick)

noncomputable def initialValues : ReplayCells blocks false := registeredReplayInitial blocks 0 0

private abbrev Cells := Vector ℚ 88
private abbrev Words := Vector ℤ 88
private abbrev Sample := Words × Cells
private abbrev Raw := Array ℤ × Array ℚ

private def wordScale : ℤ := 2 ^ (80 : ℕ)
private def stateScale : ℤ := 12 * wordScale
private def idealDen : ℤ := 80 * (2 * 264 ^ 2) * stateScale ^ 2

private def record (v : Sample) : Raw := (v.1.toArray, v.2.toArray)
private def restore (v : Raw) (size : v.1.size = 88 ∧ v.2.size = 88) : Sample :=
  (⟨v.1, size.1⟩, ⟨v.2, size.2⟩)
private def first : Sample := (Vector.ofFn (fun _ => stateScale), Vector.ofFn (fun _ => 1))
private def xQ (shifted : Bool) (i : Fin 89) : ℚ := (registeredFace 88 shifted i.val : ℚ) / 264

private def idealNum (shifted : Bool) (v : Words) (i : Fin 87) : ℤ :=
  let x : ℤ := registeredFace 88 shifted i.succ.castSucc.val
  let l := v.get i.castSucc
  let r := v.get i.succ
  x * (264 - x) * (80 * stateScale ^ 2 + 2 * ((l - stateScale) ^ 2 + (r - stateScale) ^ 2)) -
    (2 * 264 ^ 2) * stateScale * (r - l)

/-- Round the scaled ideal flux to the nearest word, taking the even word at a tie. -/
private def roundWord (numerator : ℤ) : ℤ :=
  let scaled := numerator * wordScale
  let lower := scaled / idealDen
  let r := scaled % idealDen
  if 2 * r < idealDen ∨ 2 * r = idealDen ∧ lower % 2 = 0 then lower else lower + 1

private theorem roundWord_le (numerator : ℤ) :
    2 * |roundWord numerator * idealDen - wordScale * numerator| ≤ idealDen := by
  let n := numerator * wordScale
  let l := n / idealDen
  let r := n % idealDen
  have pos : 0 < idealDen := by decide
  have r₀ : 0 ≤ r := Int.emod_nonneg n pos.ne'
  have rd : r < idealDen := Int.emod_lt_of_pos n pos
  have decomp : r + l * idealDen = n := Int.emod_add_ediv_mul _ _
  rw [mul_comm wordScale numerator]
  change 2 * |(if 2 * r < idealDen ∨ 2 * r = idealDen ∧ l % 2 = 0 then l else l + 1) * idealDen - n| ≤ idealDen
  split
  · rename_i chooseLower
    have error : l * idealDen - n = -r := by linarith only [decomp]
    rw [error, abs_neg, abs_of_nonneg r₀]
    exact chooseLower.elim le_of_lt (fun h => h.1.le)
  · rename_i chooseUpper
    have larger : idealDen ≤ 2 * r := le_of_not_gt fun h => chooseUpper (Or.inl h)
    have error : (l + 1) * idealDen - n = idealDen - r := by linarith only [decomp]
    rw [error, abs_of_nonneg (sub_nonneg.mpr rd.le)]
    linarith only [larger]

private def fluxWords (shifted : Bool) (v : Words) (f : Fin 89) : ℤ :=
  if h : 0 < f.val ∧ f.val < 88 then
    roundWord (idealNum shifted v ⟨f.val - 1, by omega⟩)
  else 0

private def width (shifted : Bool) (i : Fin 88) : ℕ :=
  registeredFace 88 shifted (i.val + 1) - registeredFace 88 shifted i.val
private theorem width_eq (shifted : Bool) (i : Fin 88) :
    width shifted i = (registeredCell 88 (by decide) shifted i).right -
      (registeredCell 88 (by decide) shifted i).left := by
  obtain ⟨left, right⟩ := registeredCell_endpoints 88 (by decide) shifted i
  unfold width
  rw [left, right]

private def wordAfter (shifted : Bool) (v : Words) (i : Fin 88) : ℤ :=
  v.get i + ((36 / width shifted i : ℕ) : ℤ) *
    (fluxWords shifted v i.castSucc - fluxWords shifted v i.succ)
private def valueAfter (shifted : Bool) (v : Cells) (i : Fin 88) : ℚ :=
  v.get i + (1 / 88) * ((xQ shifted i.castSucc + xQ shifted i.succ - 1) / 2)
private def advanceWords (shifted : Bool) (v : Words) : Words := Vector.ofFn (wordAfter shifted v)
private def advanceCells (shifted : Bool) (v : Cells) : Cells := Vector.ofFn (valueAfter shifted v)
private def advanceQ (shifted : Bool) (v : Sample) : Sample :=
  (advanceWords shifted v.1, advanceCells shifted v.2)

private def weightQ (shifted : Bool) (j i : Fin 88) : ℚ :=
  let target := registeredCell 88 (by decide) (!shifted) j
  let old := registeredCell 88 (by decide) shifted i
  (overlapUnits old target : ℚ) / ((target.right - target.left : ℕ) : ℚ)
private def blendQ (shifted : Bool) (v : Fin 88 → ℚ) (j : Fin 88) : ℚ :=
  weightQ shifted j j * v j +
    (neighborIndex shifted j).elim 0 (fun i => weightQ shifted j i * v i)
private def blendWord (shifted : Bool) (v : Words) (j : Fin 88) : ℤ :=
  (blendQ shifted (fun i => (v.get i : ℚ)) j).floor
private def remapQ (shifted : Bool) (v : Sample) : Sample :=
  (Vector.ofFn (blendWord shifted v.1), Vector.ofFn (blendQ shifted v.2.get))

private abbrev Tube (k : ℕ) (v : Sample) : Prop :=
  ∀ i : Fin 88, 8800 * |v.1.get i - stateScale| ≤ stateScale * (528 + 51 * (k : ℤ))
private abbrev RemapOK (shifted : Bool) (v : Sample) : Prop :=
  ∀ j : Fin 88, (blendWord shifted v.1 j : ℚ) = blendQ shifted (fun i => (v.1.get i : ℚ)) j

noncomputable section

private def decode (shifted : Bool) (v : Sample) : ReplayStates blocks shifted :=
  ⟨fun i => (v.1.get i : ℝ) / (stateScale : ℝ), fun i => (v.2.get i : ℝ)⟩
private theorem xQ_cast (shifted : Bool) (f : Fin 89) :
    (xQ shifted f : ℝ) = scheduledFacePosition blocks shifted f := by
  change (((registeredFace 88 shifted f.val : ℚ) / 264 : ℚ) : ℝ) =
    (registeredFace 88 shifted f.val : ℝ) / 264
  push_cast
  rfl
private theorem idealNum_eq (shifted : Bool) (v : Sample) (i : Fin 87) :
    (idealNum shifted v.1 i : ℝ) / (idealDen : ℝ) =
      idealInteriorFlux parameter (decode shifted v) i := by
  let x : ℝ := (registeredFace 88 shifted i.succ.castSucc.val : ℝ) / 264
  let q := x * (1 - x) / 2
  change (idealNum shifted v.1 i : ℝ) / (idealDen : ℝ) = q +
    laxFriedrichsAdditional (1 / 20) q
      ((v.1.get i.castSucc : ℝ) / (stateScale : ℝ)) ((v.1.get i.succ : ℝ) / (stateScale : ℝ))
  unfold idealNum idealDen laxFriedrichsAdditional
  dsimp only [x, q]
  push_cast
  norm_num [stateScale, wordScale]
  ring

private theorem read_ofFn {A : Type} {n : ℕ} (f : Fin n → A) (i : Fin n) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

private theorem checkedAdvance (shifted : Bool) (before next : Sample)
    (correct : ∀ i : Fin 88, wordAfter shifted before.1 i = next.1.get i ∧
      valueAfter shifted before.2 i = next.2.get i) : advanceQ shifted before = next := by
  apply Prod.ext
  · apply Vector.ext
    intro i hi
    change (Vector.ofFn (wordAfter shifted before.1)).get ⟨i, hi⟩ = next.1.get ⟨i, hi⟩
    rw [read_ofFn]
    exact (correct ⟨i, hi⟩).1
  · apply Vector.ext
    intro i hi
    change (Vector.ofFn (valueAfter shifted before.2)).get ⟨i, hi⟩ = next.2.get ⟨i, hi⟩
    rw [read_ofFn]
    exact (correct ⟨i, hi⟩).2

private def checkedStep {k : ℕ} {shifted : Bool} (v : Sample) (horizon : k < 88)
    (tube : Tube k v) : AcceptedStep blocks parameter k shifted (decode shifted v) where
  beforeHorizon := horizon
  flux f := (fluxWords shifted v.1 f : ℝ) / (wordScale : ℝ)
  left_zero := by
    change (fluxWords shifted v.1 (Fin.castSucc (0 : Fin 88)) : ℝ) / _ = 0
    norm_num [fluxWords]
  right_zero := by
    change (fluxWords shifted v.1 (Fin.last 88) : ℝ) / _ = 0
    norm_num [fluxWords]
  tube i := by
    let j : Fin 88 := i
    have positive : (0 : ℝ) < (stateScale : ℝ) := by norm_num [stateScale, wordScale]
    change |(v.1.get j : ℝ) / (stateScale : ℝ) - 1| ≤
      (3 / 50 : ℝ) + (51 / 100) * ((k : ℝ) / 88)
    rw [div_sub_one positive.ne', abs_div, abs_of_pos positive]
    apply (div_le_iff₀ positive).2
    have bound : 8800 * |(v.1.get j : ℝ) - (stateScale : ℝ)| ≤
        (stateScale : ℝ) * (528 + 51 * (k : ℝ)) := by exact_mod_cast tube j
    linarith only [bound]
  rounding f := by
    let i : Fin 87 := f
    change |(fluxWords shifted v.1 i.succ.castSucc : ℝ) / (wordScale : ℝ) -
      idealInteriorFlux parameter (decode shifted v) i| ≤ fluxRounding
    have inside : 0 < i.val + 1 ∧ i.val + 1 < 88 :=
      ⟨Nat.zero_lt_succ _, Nat.succ_lt_succ i.isLt⟩
    have reading : fluxWords shifted v.1 i.succ.castSucc = roundWord (idealNum shifted v.1 i) := by
      simp only [fluxWords, Fin.val_castSucc, Fin.val_succ, dif_pos inside]
      exact congrArg (fun j => roundWord (idealNum shifted v.1 j))
        (Fin.ext (show i.val + 1 - 1 = i.val from Nat.add_sub_cancel i.val 1))
    rw [← idealNum_eq, reading]
    have denom : (0 : ℝ) < (wordScale : ℝ) * (idealDen : ℝ) := by
      norm_num [wordScale, idealDen, stateScale]
    rw [div_sub_div _ _ (by norm_num [wordScale]) (by norm_num [idealDen, stateScale, wordScale])]
    rw [abs_div, abs_of_pos denom]
    apply (div_le_iff₀ denom).2
    have bound : 2 * |(roundWord (idealNum shifted v.1 i) : ℝ) * (idealDen : ℝ) -
        (wordScale : ℝ) * (idealNum shifted v.1 i : ℝ)| ≤ (idealDen : ℝ) := by
      exact_mod_cast roundWord_le (idealNum shifted v.1 i)
    have scale : fluxRounding * ((wordScale : ℝ) * (idealDen : ℝ)) = (idealDen : ℝ) / 2 := by
      norm_num [fluxRounding, wordScale]
      ring
    rw [scale]
    linarith only [bound]

private theorem advanceWords_cast (shifted : Bool) (v : Words) (i : Fin 88) :
    ((advanceWords shifted v).get i : ℝ) / (stateScale : ℝ) =
      (v.get i : ℝ) / (stateScale : ℝ) + fluxIncrement (scheduledVolumeMesh blocks shifted)
        (replayWindow blocks) (fun f => (fluxWords shifted v f : ℝ) / (wordScale : ℝ)) i := by
  obtain ⟨positive, divides⟩ := registeredCell_width 88 (by decide) shifted i
  rw [← width_eq shifted i] at positive divides
  have hpos : (0 : ℝ) < width shifted i := Nat.cast_pos.mpr positive
  have hquot : ((36 / width shifted i : ℕ) : ℝ) = 36 / (width shifted i : ℝ) := by
    apply (eq_div_iff hpos.ne').mpr
    exact_mod_cast Nat.div_mul_cancel (divides.trans (by decide : 12 ∣ 36))
  have vol : (scheduledVolumeMesh blocks shifted).volume i = (width shifted i : ℝ) / 264 := by
    change (registeredOverlap 88 (by decide) shifted).oldMass i = _
    rw [registeredOverlap_oldMass, width_eq]
    norm_num
  simp only [advanceWords, read_ofFn, wordAfter, fluxIncrement, Int.cast_add, Int.cast_mul, Int.cast_sub,
    Int.cast_natCast]
  rw [hquot, vol]
  norm_num [stateScale, wordScale, replayWindow, blocks, cellCount]
  ring_nf; rfl
private theorem advanceCells_cast (shifted : Bool) (v : Cells) (i : Fin 88) :
    ((advanceCells shifted v).get i : ℝ) =
      (v.get i : ℝ) + fluxIncrement (scheduledVolumeMesh blocks shifted) (replayWindow blocks)
        (affineFaceFlux blocks shifted) i := by
  simp only [advanceCells, read_ofFn, valueAfter]
  push_cast
  rw [xQ_cast, xQ_cast]
  exact congrArg (fun y : ℝ => (v.get i : ℝ) + y)
    (affine_fluxIncrement_eq_source blocks shifted (replayWindow blocks) i).symm
private theorem fullStates_eq {k : ℕ} {shifted : Bool} (v : Sample)
    (horizon : k < 88) (tube : Tube k v) :
    (checkedStep v horizon tube).fullStates = decode shifted (advanceQ shifted v) := by
  change ReplayStates.mk
      ((decode shifted v).nonlinear + fluxIncrement _ (replayWindow blocks)
        (fun f => (fluxWords shifted v.1 f : ℝ) / (wordScale : ℝ)))
      ((decode shifted v).affine + fluxIncrement _ (replayWindow blocks) (affineFaceFlux blocks shifted))
    = decode shifted (advanceQ shifted v)
  unfold decode advanceQ
  congr 1
  · funext i
    exact (advanceWords_cast shifted v.1 i).symm
  · funext i
    exact (advanceCells_cast shifted v.2 i).symm

private theorem weightQ_cast (shifted : Bool) (j i : Fin 88) :
    (weightQ shifted j i : ℝ) = (registeredSwitch 87 shifted).overlap.weight j i := by
  change _ = (registeredOverlap 88 (by decide) shifted).weight j i
  rw [registeredOverlap_weight]
  unfold weightQ
  push_cast
  rfl
private theorem blendQ_cast (shifted : Bool) (v : Fin 88 → ℚ) (j : Fin 88) :
    (blendQ shifted v j : ℝ) =
      (registeredSwitch 87 shifted).overlap.remap (fun i => (v i : ℝ)) j := by
  have zero (i : Fin 88) (ne : i ≠ j) (off : neighborIndex shifted j ≠ some i) :
      weightQ shifted j i = 0 := by
    unfold weightQ
    have h : overlapUnits (registeredCell 88 (by decide) shifted i)
        (registeredCell 88 (by decide) (!shifted) j) = 0 := by
      by_contra nz
      rcases registeredOverlap_support 88 (by decide) shifted i j (Nat.pos_of_ne_zero nz) with h | h
      · exact ne (Fin.ext h)
      · exact off ((neighborIndex_some_iff shifted j i).mpr h)
    dsimp only
    rw [h, Nat.cast_zero, zero_div]
  have same : (∑ i : Fin 88, weightQ shifted j i * v i) = blendQ shifted v j := by
    cases hn : neighborIndex shifted j with
    | none =>
      unfold blendQ
      rw [hn, Option.elim_none, add_zero]
      exact sum_eq_single j (fun i _ hi => by rw [zero i hi (by simp [hn]), zero_mul]) (by simp)
    | some k =>
      have ne : k ≠ j := by
        intro equal
        subst k
        have h := (neighborIndex_some_iff shifted j j).mp hn
        cases shifted <;> simp at h
      unfold blendQ
      rw [hn, Option.elim_some]
      calc
        (∑ i : Fin 88, weightQ shifted j i * v i) =
            ∑ i ∈ ({j, k} : Finset (Fin 88)), weightQ shifted j i * v i :=
          (sum_subset (subset_univ _) fun i _ hi => by
            simp only [mem_insert, mem_singleton, not_or] at hi
            rw [zero i hi.1 (by simpa [hn] using Ne.symm hi.2), zero_mul]).symm
        _ = _ := sum_pair ne.symm
  rw [← same]
  unfold Overlap.remap
  push_cast
  simp only [weightQ_cast]
  rfl
private theorem remap_eq (shifted : Bool) (v : Sample) (checked : RemapOK shifted v) :
    (decode shifted v).remap = decode (!shifted) (remapQ shifted v) := by
  unfold ReplayStates.remap decode remapQ
  dsimp only
  congr 1
  · funext j
    rw [read_ofFn]
    have bound := congrArg (fun r : ℚ => (r : ℝ)) (checked j)
    rw [Rat.cast_intCast, blendQ_cast] at bound
    rw [bound, Overlap.remap, Overlap.remap, sum_div]
    apply sum_congr rfl
    intro i _
    rw [Rat.cast_intCast]
    exact (mul_div_assoc _ _ _).symm
  · funext j
    rw [read_ofFn]
    exact (blendQ_cast shifted v.2.get j).symm

private theorem first_eq : decode false first = ReplayStates.mk initialValues initialValues := by
  unfold decode first initialValues registeredReplayInitial registeredInitial
  simp [read_ofFn]
  norm_num [stateScale, wordScale]
private def acceptedFirst : AcceptedReplay blocks parameter initialValues 0 false (decode false first) := by
  rw [first_eq]
  exact .start
private def stayStep {k : ℕ} {shifted : Bool} {v next : Sample}
    (before : AcceptedReplay blocks parameter initialValues k shifted (decode shifted v))
    (horizon : k < 88) (tube : Tube k v)
    (transition : advanceQ shifted v = next) :
    AcceptedReplay blocks parameter initialValues (k + 1) shifted (decode shifted next) := by
  rw [← transition, ← fullStates_eq v horizon tube]
  exact before.stay (checkedStep v horizon tube)
private def switchStep {k : ℕ} {shifted : Bool} {v left next : Sample}
    (before : AcceptedReplay blocks parameter initialValues k shifted (decode shifted v))
    (interior : k + 1 < 88) (tube : Tube k v)
    (advance : advanceQ shifted v = left) (remapped : RemapOK shifted left)
    (transition : remapQ shifted left = next) :
    AcceptedReplay blocks parameter initialValues (k + 1) (!shifted) (decode (!shifted) next) := by
  have horizon := Nat.lt_of_succ_lt interior
  rw [← transition, ← remap_eq shifted _ remapped, ← advance, ← fullStates_eq v horizon tube]
  exact before.switch (checkedStep v horizon tube) interior

private def gapWeightQ (shifted : Bool) (i : Fin 88) : ℚ :=
  let l := xQ shifted i.castSucc
  let r := xQ shifted i.succ
  ((2 * l ^ 3 - 3 * l ^ 2 + l) - (2 * r ^ 3 - 3 * r ^ 2 + r)) / 16
private def leadingWeightQ (shifted : Bool) (i : Fin 88) : ℚ :=
  let l := xQ shifted i.castSucc
  let r := xQ shifted i.succ
  r - l + (r ^ 2 - l ^ 2) / 2
private def readQ (w : Fin 88 → ℚ) (bias : ℚ) (v : Cells) : ℚ :=
  bias + ∑ i, w i * v.get i
private def readR (w : Fin 88 → ℚ) (bias : ℝ) (v : Fin 88 → ℝ) : ℝ :=
  bias + ∑ i, (w i : ℝ) * v i
private theorem readQ_cast (w : Fin 88 → ℚ) (bias : ℚ) (v : Cells) :
    (readQ w bias v : ℝ) = readR w bias (fun i => (v.get i : ℝ)) := by
  unfold readQ readR
  push_cast
  rfl

private theorem physicalFaces_eq (shifted : Bool) (i : Fin 88) :
    physicalCellLeft 88 (by decide) shifted i = scheduledFacePosition blocks shifted i.castSucc ∧
    physicalCellRight 88 (by decide) shifted i = scheduledFacePosition blocks shifted i.succ := by
  obtain ⟨l, r⟩ := registeredCell_endpoints 88 (by decide) shifted i
  constructor
  · unfold physicalCellLeft
    rw [l]
    rfl
  · unfold physicalCellRight
    rw [r]
    rfl
private theorem gap_read (shifted : Bool) (v : Fin 88 → ℝ) :
    registeredGuardDifference 87 shifted v = readR (gapWeightQ shifted) (1 / 100) v := by
  rw [registeredGuardDifference_eq]
  unfold readR observeDensity registeredGapDensity
  congr 1
  apply sum_congr rfl
  intro i _
  have h := (registeredVolumeMesh 87 shifted).volume_pos i
  rw [mul_div_cancel₀ _ h.ne']
  change registeredGapWeight 88 (by decide) shifted i * v i = _
  rw [registeredGapWeight_is_cell_integral, integral_gap_weight]
  obtain ⟨l, r⟩ := physicalFaces_eq shifted i
  rw [l, r]
  unfold gapWeightQ
  push_cast
  rw [xQ_cast, xQ_cast]

private theorem leading_integral (l r : ℝ) :
    (∫ x in l..r, 1 + x) = r - l + (r ^ 2 - l ^ 2) / 2 := by
  have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume l r :=
    continuous_const.intervalIntegrable l r
  have hi : IntervalIntegrable (fun x : ℝ => x) volume l r := continuous_id.intervalIntegrable l r
  rw [intervalIntegral.integral_add hc hi, intervalIntegral.integral_const, integral_id, smul_eq_mul, mul_one]
private theorem leading_read (shifted : Bool) (v : Fin 88 → ℝ) :
    registeredLeadingGuard 87 shifted v = readR (leadingWeightQ shifted) (-(37 / 24)) v := by
  unfold registeredLeadingGuard cellGuardReading readR
  have same (i : Fin 88) : (∫ x in physicalCellLeft 88 (by decide) shifted i..
      physicalCellRight 88 (by decide) shifted i, 1 + x) = (leadingWeightQ shifted i : ℝ) := by
    obtain ⟨l, r⟩ := physicalFaces_eq shifted i
    rw [leading_integral, l, r]
    unfold leadingWeightQ
    push_cast
    rw [xQ_cast, xQ_cast]
  simp_rw [same]
  ring

private abbrev AffineOK (k : ℕ) (shifted : Bool) (v : Sample) : Prop :=
  |readQ (gapWeightQ shifted) (1 / 100) v.2 - 1 / 100| ≤ (1 / 1000000 : ℚ) ∧
    |readQ (leadingWeightQ shifted) (-(37 / 24)) v.2 - (((k : ℚ) / 88 - 1 / 2) / 12)| ≤ (1 / 1000 : ℚ)

private abbrev AffineBounds (k : ℕ) (shifted : Bool) (v : Fin 88 → ℝ) : Prop :=
  |registeredGuardDifference 87 shifted v - 1 / 100| ≤ affineAllowance blocks ∧
  |registeredLeadingGuard 87 shifted v - DirectionalBenchmark.physicalGuardOne 0 0 (tickTime blocks k)| ≤ 1 / 1000
private theorem affine_checked {k : ℕ} {shifted : Bool} {v : Sample} (h : AffineOK k shifted v) :
    AffineBounds k shifted (decode shifted v).affine := by
  have gap := (Rat.cast_le (K := ℝ)).mpr h.1
  have leading := (Rat.cast_le (K := ℝ)).mpr h.2
  push_cast at gap leading
  have gapBound : (1 / 1000000 : ℝ) ≤ affineAllowance blocks := by
    norm_num [affineAllowance, cellCount, blocks]
  have gapCast := readQ_cast (gapWeightQ shifted) (1 / 100) v.2
  have leadCast := readQ_cast (leadingWeightQ shifted) (-(37 / 24)) v.2
  push_cast at gapCast leadCast
  constructor
  · rw [gap_read]
    change |readR (gapWeightQ shifted) (1 / 100) (fun i : Fin 88 => (v.2.get i : ℝ)) - 1 / 100| ≤ _
    rw [← gapCast]
    exact gap.trans gapBound
  · rw [leading_read, DirectionalBenchmark.physical_guard_one]
    change |readR (leadingWeightQ shifted) (-(37 / 24)) (fun i : Fin 88 => (v.2.get i : ℝ)) -
      (((k : ℝ) / 88 - 1 / 2) / 12 + 0 / 6)| ≤ (1 / 1000 : ℝ)
    rw [← leadCast, zero_div, add_zero]
    exact leading

/-- The window contains its actual accepted prefix and the checked next step. -/
structure Window (tick : Fin 55) where
  states : ReplayStates blocks (shiftedAt tick.val)
  replay : AcceptedReplay blocks parameter initialValues tick.val (shiftedAt tick.val) states
  step : AcceptedStep blocks parameter tick.val (shiftedAt tick.val) states
  affineStart : AffineBounds tick.val (shiftedAt tick.val) states.affine
  affineFinish : AffineBounds (tick.val + 1) (shiftedAt tick.val) step.fullStates.affine
private def checkedWindow (k : Fin 55) (v : Sample)
    (replay : AcceptedReplay blocks parameter initialValues k.val (shiftedAt k.val) (decode (shiftedAt k.val) v))
    (tube : Tube k.val v) (start : AffineOK k.val (shiftedAt k.val) v)
    (finish : AffineOK (k.val + 1) (shiftedAt k.val) (advanceQ (shiftedAt k.val) v)) : Window k :=
  { states := decode (shiftedAt k.val) v
    replay
    step := checkedStep v (k.isLt.trans (by decide : 55 < 88)) tube
    affineStart := affine_checked start
    affineFinish := by rw [fullStates_eq]; exact affine_checked finish }

open Lean in
local elab "reference_raw " tick:num beforeCut:num : term => do
  let mut sample := first
  for k in [:tick.getNat] do
    sample := advanceQ (shiftedAt k) sample
    if k = 43 ∧ (beforeCut.getNat = 0 ∨ k + 1 < tick.getNat) then sample := remapQ false sample
  return toExpr (record sample)

open Lean in
local macro "certify_reference " n:num : command => do
  let count := n.getNat
  let named (stem : String) (k : Nat) := mkIdent (Name.mkSimple (stem ++ toString k))
  let state := named "state"
  let route := named "route"
  let endpoint := named "affineEndpoint"
  let left := mkIdent `switchLeftState
  let leftReached := mkIdent `switchLeftReached
  let remapChecked := mkIdent `checkedRemap
  let leftAffine := mkIdent `switchLeftAffine
  let mut commands := #[← `(command| private def $(state 0) := first),
    ← `(command| private def $(route 0) := acceptedFirst),
    ← `(command| private theorem $(endpoint 0) : AffineOK 0 false $(state 0) := by decide +kernel)]
  for k in [:count] do
    let tick := quote k
    let prior := state k
    let next := state (k + 1)
    let side := quote (decide (44 ≤ k))
    let nextSide := quote (decide (44 ≤ k + 1))
    let nextTick := quote (k + 1)
    let proposal := Syntax.mkNumLit (toString (k + 1))
    let tube := named "tube" k
    let reached := named "reached" k
    let full ← `(advanceQ $side $prior)
    if k = 43 then
      commands := commands.push (← `(command| private def $left : Sample :=
        restore (reference_raw $proposal 1) (by decide +kernel)))
      commands := commands.push (← `(command| private theorem $leftReached : $full = $left :=
        checkedAdvance $side $prior $left (by decide +kernel)))
    let outgoing ← if k = 43 then `(remapQ $side $left) else pure full
    commands := commands.push (← `(command| private def $next : Sample :=
      restore (reference_raw $proposal 0) (by decide +kernel)))
    commands := commands.push (← `(command| private theorem $tube : Tube $tick $prior := by decide +kernel))
    let checked ← if k = 43 then `((by decide +kernel)) else
      `(checkedAdvance $side $prior $next (by decide +kernel))
    commands := commands.push (← `(command| private theorem $reached : $outgoing = $next := $checked))
    commands := commands.push (← `(command| private theorem $(endpoint (k + 1)) :
      AffineOK $nextTick $nextSide $next := by decide +kernel))
    if k = 43 then
      commands := commands.push (← `(command| private theorem $remapChecked : RemapOK false $left := by decide +kernel))
      commands := commands.push (← `(command| private theorem $leftAffine : AffineOK $nextTick false $left := by decide +kernel))
      commands := commands.push (← `(command| private def $(route (k + 1)) :=
        switchStep $(route k) (by decide) $tube $leftReached $remapChecked $reached))
    else
      commands := commands.push (← `(command| private def $(route (k + 1)) :=
        stayStep $(route k) (by decide) $tube $reached))
    let window := named "window" k
    let finish ← if k = 43 then `(($leftReached).symm ▸ $leftAffine) else
      `(($reached).symm ▸ $(endpoint (k + 1)))
    commands := commands.push (← `(command| private def $window : Window $tick :=
      checkedWindow $tick $prior $(route k) $tube $(endpoint k) $finish))
  if count = 55 then
    let mut table ← `(fun tick : Fin 0 => Fin.elim0 tick)
    for k in [:55] do
      table ← `(Fin.cases $(named "window" (54 - k)) $table)
    let windows := mkIdent `referenceWindow
    let final := mkIdent `finalReference
    let switch := mkIdent `reference_switch
    commands := commands.push (← `(command| def $windows : (tick : Fin 55) → Window tick := $table))
    commands := commands.push (← `(command| def $final :
        Σ s : ReplayStates blocks true, AcceptedReplay blocks parameter initialValues 55 true s :=
      ⟨_, $(route 55)⟩))
    commands := commands.push (← `(command| theorem $switch :
        ($windows 44).states = ($windows 43).step.fullStates.remap := by
      change decode true $(state 44) =
        (checkedStep (shifted := false) $(state 43) (by decide : 43 < 88) $(named "tube" 43)).fullStates.remap
      rw [fullStates_eq, ($leftReached), remap_eq false _ $remapChecked]
      exact congrArg (decode true) ($(named "reached" 43)).symm))
  return ⟨mkNullNode (commands.map TSyntax.raw)⟩

certify_reference 55

/-- A certified prefix at any completed tick through the right bracket endpoint. -/
def referencePrefix (tick : Fin 56) :
    Σ states : ReplayStates blocks (shiftedAt tick.val),
      AcceptedReplay blocks parameter initialValues tick.val (shiftedAt tick.val) states :=
  Fin.lastCases (n := 55) (motive := fun k =>
    Σ states : ReplayStates blocks (shiftedAt k.val),
      AcceptedReplay blocks parameter initialValues k.val (shiftedAt k.val) states)
    finalReference (fun k => ⟨(referenceWindow k).states, (referenceWindow k).replay⟩) tick

private theorem readR_mix (w : Fin 88 → ℚ) (bias θ : ℝ) (u v : Fin 88 → ℝ) :
    readR w bias (fun i => (1 - θ) * u i + θ * v i) =
      (1 - θ) * readR w bias u + θ * readR w bias v := by
  have scale (a : ℝ) (x : Fin 88 → ℝ) :
      (∑ i, (w i : ℝ) * (a * x i)) = a * ∑ i, (w i : ℝ) * x i := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [readR, mul_add, sum_add_distrib, scale]
  ring
private theorem mixed_abs_le {θ x y c : ℝ} (lo : 0 ≤ θ) (hi : θ ≤ 1)
    (hx : |x| ≤ c) (hy : |y| ≤ c) : |(1 - θ) * x + θ * y| ≤ c := by
  calc
    _ ≤ |(1 - θ) * x| + |θ * y| := abs_add_le _ _
    _ ≤ (1 - θ) * c + θ * c := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hi), abs_of_nonneg lo]
      exact add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hi))
        (mul_le_mul_of_nonneg_left hy lo)
    _ = _ := by ring

/-- Exact affine endpoint checks cover every partial query, on each side of the switch. -/
private theorem Window.affine_bounds {k : Fin 55} (w : Window k)
    (elapsed : Set.Icc (0 : ℝ) (replayWindow blocks)) :
    |registeredGuardDifference 87 (shiftedAt k.val)
      (w.step.partialStates elapsed).affine - 1 / 100| ≤ affineAllowance blocks ∧
    |registeredLeadingGuard 87 (shiftedAt k.val) (w.step.partialStates elapsed).affine -
      DirectionalBenchmark.physicalGuardOne 0 0 (tickTime blocks k.val + (elapsed : ℝ))| ≤ 1 / 1000 := by
  let θ := (elapsed : ℝ) / replayWindow blocks
  have pos := replayWindow_pos blocks
  have lo : 0 ≤ θ := div_nonneg elapsed.property.1 pos.le
  have hi : θ ≤ 1 := (div_le_iff₀ pos).mpr (by simpa only [one_mul] using elapsed.property.2)
  have states : (w.step.partialStates elapsed).affine =
      fun i : Fin 88 => (1 - θ) * w.states.affine i + θ * w.step.fullStates.affine i := by
    funext i
    change w.states.affine i + fluxIncrement _ elapsed (affineFaceFlux blocks (shiftedAt k.val)) i =
      (1 - θ) * w.states.affine i + θ * (w.states.affine i +
        fluxIncrement _ (replayWindow blocks) (affineFaceFlux blocks (shiftedAt k.val)) i)
    rw [affine_fluxIncrement_eq_source, affine_fluxIncrement_eq_source]
    dsimp only [θ]
    field_simp [pos.ne']
    ring
  have time : tickTime blocks (k.val + 1) = tickTime blocks k.val + replayWindow blocks := by
    simp only [tickTime, replayWindow, Nat.cast_add, Nat.cast_one, add_div]
  have physical : DirectionalBenchmark.physicalGuardOne 0 0 (tickTime blocks k.val + (elapsed : ℝ)) =
      (1 - θ) * DirectionalBenchmark.physicalGuardOne 0 0 (tickTime blocks k.val) +
        θ * DirectionalBenchmark.physicalGuardOne 0 0 (tickTime blocks (k.val + 1)) := by
    rw [DirectionalBenchmark.physical_guard_one, DirectionalBenchmark.physical_guard_one,
      DirectionalBenchmark.physical_guard_one, time]
    dsimp only [θ]
    field_simp [pos.ne']
    ring
  obtain ⟨gap0, lead0⟩ := w.affineStart
  obtain ⟨gap1, lead1⟩ := w.affineFinish
  constructor
  · rw [states, gap_read, readR_mix, ← gap_read, ← gap_read]
    convert mixed_abs_le lo hi gap0 gap1 using 2
    ring
  · rw [states, leading_read, readR_mix, ← leading_read, ← leading_read, physical]
    convert mixed_abs_le lo hi lead0 lead1 using 2
    ring

theorem window_affine_bounds (k : Fin 55) (elapsed : Set.Icc (0 : ℝ) (replayWindow blocks)) :
    |registeredGuardDifference 87 (shiftedAt k.val)
      ((referenceWindow k).step.partialStates elapsed).affine - 1 / 100| ≤ affineAllowance blocks ∧
    |registeredLeadingGuard 87 (shiftedAt k.val) ((referenceWindow k).step.partialStates elapsed).affine -
      DirectionalBenchmark.physicalGuardOne 0 0 (tickTime blocks k.val + (elapsed : ℝ))| ≤ 1 / 1000 :=
  (referenceWindow k).affine_bounds elapsed

end

end Navier.Endpoint.JointGuard.NonlinearReplay.CheckedReference
