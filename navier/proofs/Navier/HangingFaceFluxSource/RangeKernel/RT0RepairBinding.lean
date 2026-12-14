import Navier.HangingFaceFluxSource.RangeKernel.TermChecked
import Navier.HangingFaceFluxSource.RangeKernel.RT0Repair
import Navier.HangingFaceFluxSource.RT0Repair.Numerators

/-!
# The RT₀ range expressions bound to the extracted verifier

Every theorem in this module is about functions of the pinned capture
`RT0Repair/Generated.lean`, on arbitrary Aeneas words.

* `leaf.mismatch_numerator` and `leaf.dual_numerator` are checked execution of the shared forms
  on the widened input words (`mismatch_numerator_eq_exec`, `dual_numerator_eq_exec`). By the
  decided `fits` they return `ok` on all inputs, with the value `eval` of the flat
  transcriptions (`mismatch_numerator_ok`, `dual_numerator_ok`).
* `verify_relative` gives the result of the relative arm of `leaf.verify_rt0_repair` after
  admission returns true: `ok`, refusing exactly when `testRight < testLeft`, and otherwise
  certifying the transcribed mismatch as the `u128` numerator. Its proof executes the two
  comparison operands as `leftTail` and `rightTail`, whose inputs are the two numerators with
  the boxes of their transcriptions.

The boundary of the language: admission, the `u128` cast of the mismatch, the comparison and the
absolute arm are outside `Expr`. The cast keeps the value by `hcast_val_eq_iff`, whose unsigned
box needs the algebraic sign `eval_mismatch_nonneg` besides the interval upper end. The clamp
`if dual < 0 { 0 } else { dual }` has the value of `pos`, by `clamp_val`.

`mismatch_numerator_spec_of_range` and `dual_numerator_spec_of_range` prove, from the binding,
the statements of `RT0Repair.mismatch_numerator_spec` and `RT0Repair.dual_numerator_spec`, which
`RT0Repair.Arithmetic` proves by them. This module imports the integer meanings
`RT0Repair.Numerators` and not `RT0Repair.Arithmetic`.
-/

open Aeneas Aeneas.Std Result

namespace Navier.HangingFaceFluxSource.RangeKernel.RT0

open NavierRt0RepairSource

/-! ## Input words -/

/-- Face `k` of a cell in the order west, east, south, north. -/
def faceWord (f : leaf.Rt0Faces) (k : ℕ) : I32 :=
  if k = 0 then f.west else if k = 1 then f.east else if k = 2 then f.south else f.north

/-- Cell `k` of a patch in the order coarse, lower left, lower right, upper right, upper left. -/
def cellFaces (p : leaf.Rt0Patch) (k : ℕ) : leaf.Rt0Faces :=
  if k = 0 then p.coarse else if k = 1 then p.lower_left else if k = 2 then p.lower_right
  else if k = 3 then p.upper_right else p.upper_left

/-- The `i128` words of the extracted arithmetic in the numbering of `env`: the widened target
faces, candidate faces and amplitude, and the widened factor at 41. -/
def words (t c : leaf.Rt0Patch) (a : I32) (f : U16) (i : ℕ) : I128 :=
  if i = 41 then UScalar.hcast .I128 f
  else IScalar.cast .I128 (if i < 20 then faceWord (cellFaces t (i / 4)) (i % 4)
    else if i < 40 then faceWord (cellFaces c ((i - 20) / 4)) ((i - 20) % 4) else a)

/-- The integer values of `words`. -/
def inputs (t c : leaf.Rt0Patch) (a : I32) (f : U16) (i : ℕ) : ℤ := (words t c a f i).val

/-- Widening an `i32` word to `i128` keeps its value. -/
theorem widen (x : I32) : (IScalar.cast .I128 x).val = x.val :=
  IScalar.val_mod_pow_greater_numBits .I128 x (by decide)

/-- Widening a `u16` word to `i128` keeps its value. -/
theorem widen_factor (f : U16) : (UScalar.hcast .I128 f).val = f.val :=
  (uhcast_val_eq_iff f).2 (Box.mem_of_within (by decide) (uval_mem_unsignedBox f))

/-- Each input word lies in its box. -/
theorem words_mem (t c : leaf.Rt0Patch) (a : I32) (f : U16) (i : ℕ) :
    (env i).Mem (words t c a f i).val := by
  unfold words env
  split_ifs
  · rw [widen_factor]
    have := U16.le_max f
    exact ⟨Int.natCast_nonneg _, by simp only [u16, Box.unsigned]; omega⟩
  all_goals
    rw [widen]
    exact val_mem_wordBox _

theorem wordBox_I128 : wordBox .I128 = i128 := rfl

/-! ## The two numerators -/

/-- `leaf.mismatch_numerator` is checked execution of `mismatchShared` on the input words. -/
theorem mismatch_numerator_eq_exec (t c : leaf.Rt0Patch) (a : I32) (f : U16) :
    leaf.mismatch_numerator t c = exec (words t c a f) mismatchShared := by
  range_exec [leaf.mismatch_numerator, leaf.cell_form, leaf.face_difference,
    leaf.segment_form, mismatchShared, mismatchOf, shareCell, cellFormOf, segment, slotted,
    slot, diff, words, faceWord, cellFaces, tryMk_ofInt (ty := .I128) 4 (by decide)]

/-- `leaf.dual_numerator` is checked execution of `dualShared` on the input words. -/
theorem dual_numerator_eq_exec (t c : leaf.Rt0Patch) (a : I32) (f : U16) :
    leaf.dual_numerator t c a = exec (words t c a f) dualShared := by
  range_exec [leaf.dual_numerator, leaf.face_difference, dualShared, dualOf, pairingOf,
    amplitude, shareCell, slotted, slot, diff, words, faceWord, cellFaces,
    tryMk_ofInt (ty := .I128) 2 (by decide), tryMk_ofInt (ty := .I128) 3 (by decide),
    tryMk_ofInt (ty := .I128) 4 (by decide), tryMk_ofInt (ty := .I128) 12 (by decide)]

/-- `leaf.mismatch_numerator` returns `ok` on all target and candidate patches, with the value of
the transcription `mismatch` on their words. The amplitude and factor words do not enter. -/
theorem mismatch_numerator_ok (t c : leaf.Rt0Patch) (a : I32) (f : U16) :
    ∃ z, leaf.mismatch_numerator t c = ok z ∧ z.val = eval (inputs t c a f) mismatch := by
  rw [mismatch_numerator_eq_exec t c a f, ← eval_mismatchShared]
  exact exec_of_fits (words_mem t c a f) (wordBox_I128 ▸ mismatchShared_fits)

/-- `leaf.dual_numerator` returns `ok` on all patches and amplitude words, with the value of the
transcription `dual` on their words. The factor word does not enter. -/
theorem dual_numerator_ok (t c : leaf.Rt0Patch) (a : I32) (f : U16) :
    ∃ z, leaf.dual_numerator t c a = ok z ∧ z.val = eval (inputs t c a f) dual := by
  rw [dual_numerator_eq_exec t c a f, ← eval_dualShared]
  exact exec_of_fits (words_mem t c a f) (wordBox_I128 ▸ dualShared_fits)

/-! ## The hand specifications from the binding -/

/-- On the input words, `mismatch` has the value of the hand model `mismatchNumerator`. -/
theorem eval_mismatch_inputs (t c : leaf.Rt0Patch) (a : I32) (f : U16) :
    eval (inputs t c a f) mismatch = RT0Repair.mismatchNumerator t c := by
  simp only [eval, mismatch, mismatchOf, cellFormOf, segment, diff, Expr.add_def, Expr.sub_def,
    Expr.mul_def, inputs, words, faceWord, cellFaces, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte,
    widen, RT0Repair.mismatchNumerator, RT0Repair.cellNumerator, RT0Repair.faceForm]

/-- On the input words, `dual` has the value of the hand model `dualNumerator`. -/
theorem eval_dual_inputs (t c : leaf.Rt0Patch) (a : I32) (f : U16) :
    eval (inputs t c a f) dual = RT0Repair.dualNumerator t c a.val := by
  simp only [eval, dual, dualOf, pairingOf, amplitude, diff, Expr.add_def, Expr.sub_def,
    Expr.mul_def, inputs, words, faceWord, cellFaces, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte,
    widen, RT0Repair.dualNumerator, RT0Repair.pairingNumerator]

/-- The statement of `RT0Repair.mismatch_numerator_spec`, proved from `mismatch_numerator_ok`,
the decided `mismatch_hi` and the algebraic `eval_mismatch_nonneg`. -/
theorem mismatch_numerator_spec_of_range (q c : leaf.Rt0Patch) :
    leaf.mismatch_numerator q c ⦃ n => n.val = RT0Repair.mismatchNumerator q c ∧
      0 ≤ n.val ∧ n.val ≤ (2 : ℤ) ^ 70 ⦄ := by
  obtain ⟨z, returned, value⟩ := mismatch_numerator_ok q c 0#i32 0#u16
  have upper := (eval_mem_bound (words_mem q c 0#i32 0#u16) mismatch).2
  have sign := eval_mismatch_nonneg (inputs q c 0#i32 0#u16)
  rw [returned, WP.spec_ok, value, ← eval_mismatch_inputs q c 0#i32 0#u16]
  exact ⟨rfl, sign, upper.trans mismatch_hi.le⟩

/-- The statement of `RT0Repair.dual_numerator_spec`, proved from `dual_numerator_ok` and the
decided `dual_within`. -/
theorem dual_numerator_spec_of_range (q c : leaf.Rt0Patch) (a : I32) :
    leaf.dual_numerator q c a ⦃ n => n.val = RT0Repair.dualNumerator q c a.val ∧
      |n.val| ≤ (2 : ℤ) ^ 69 ⦄ := by
  obtain ⟨z, returned, value⟩ := dual_numerator_ok q c a 0#u16
  have inside := Box.mem_of_within dual_within (eval_mem_bound (words_mem q c a 0#u16) dual)
  rw [returned, WP.spec_ok, value, ← eval_dual_inputs q c a 0#u16, abs_le]
  exact ⟨rfl, inside⟩

/-! ## The relative arm of the verifier -/

/-- The input that holds the mismatch numerator in the relative arm. -/
def mismatchSlot : ℕ := 200

/-- The input that holds the clamped dual numerator in the relative arm. -/
def lowerSlot : ℕ := 201

/-- The left operand of the relative comparison, as extracted. -/
def leftTail : Expr := .var mismatchSlot * (.const 256 * .const 256)

/-- The right operand of the relative comparison, as extracted. -/
def rightTail : Expr := factor * factor * .var lowerSlot

/-- Boxes of the relative arm: the numerators enter with the intervals of their transcriptions. -/
noncomputable def tailEnv : ℕ → Box :=
  Function.update (Function.update env mismatchSlot (bound env mismatch)) lowerSlot
    (bound env (.pos dual))

/-- The left operand fits `i128` over the boxes of the relative arm. -/
theorem leftTail_fits : fits i128 tailEnv leftTail = true := by decide +kernel

/-- The right operand fits `i128` over the boxes of the relative arm. -/
theorem rightTail_fits : fits i128 tailEnv rightTail = true := by decide +kernel

private theorem relativeScale : UScalar.hcast .I128 leaf.RT0_FACTOR_SCALE = 256#i128 := by
  rw [leaf.RT0_FACTOR_SCALE]
  decide

private theorem ok_ite {α : Type} (p : Prop) [Decidable p] (x y : α) :
    (if p then ok x else ok y) = ok (if p then x else y) := by
  split_ifs <;> rfl

/-- The relative arm of `leaf.verify_rt0_repair`. If the extracted admission check returns true
and the budget is `Relative weight witness`, the verifier returns `ok`. It refuses with
`InsufficientRelativeEvidence` exactly when `testRight < testLeft` on the input words, and
otherwise certifies the request with a `u128` numerator whose value is the transcribed
mismatch. -/
theorem verify_relative (request : leaf.Rt0RepairRequest) {weight : U16} {witness : I32}
    (admittedTrue : leaf.admitted request.data request.candidate = ok true)
    (relative : request.budget = .Relative weight witness) :
    ∃ squared : U128,
      (squared.val : ℤ) = eval (inputs request.target request.candidate witness weight) mismatch ∧
      leaf.verify_rt0_repair request = ok
        (if eval (inputs request.target request.candidate witness weight) testRight <
            eval (inputs request.target request.candidate witness weight) testLeft
          then .Err .InsufficientRelativeEvidence
          else .Ok { request, squared_mismatch_numerator := squared }) := by
  set ρ := inputs request.target request.candidate witness weight
  set σ := words request.target request.candidate witness weight
  obtain ⟨zm, hm, vm⟩ := mismatch_numerator_ok request.target request.candidate witness weight
  obtain ⟨zd, hd, vd⟩ := dual_numerator_ok request.target request.candidate witness weight
  have boxM : (bound env mismatch).Mem zm.val := vm ▸ eval_mem_bound (words_mem _ _ _ _) _
  have boxD : (bound env dual).Mem zd.val := vd ▸ eval_mem_bound (words_mem _ _ _ _) _
  set lower : I128 := if zd < IScalar.zero then IScalar.zero else zd with lowerDef
  have lowerValue : lower.val = max 0 zd.val := clamp_val zd
  have boxL : (bound env (.pos dual)).Mem lower.val := lowerValue ▸ Box.pos_mem boxD
  set σ' := Function.update (Function.update σ mismatchSlot zm) lowerSlot lower
  have hσ' : ∀ i, (tailEnv i).Mem (σ' i).val :=
    mem_update_val (mem_update_val (words_mem _ _ _ _) boxM) boxL
  obtain ⟨zl, el, vl⟩ := exec_of_fits hσ' (wordBox_I128 ▸ leftTail_fits)
  obtain ⟨zr, er, vr⟩ := exec_of_fits hσ' (wordBox_I128 ▸ rightTail_fits)
  have leftValue : zl.val = eval ρ testLeft := by
    rw [vl]
    simp only [eval, leftTail, testLeft, Expr.mul_def, σ', mismatchSlot, lowerSlot,
      Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, vm, ρ]
  have rightValue : zr.val = eval ρ testRight := by
    rw [vr]
    simp only [eval, rightTail, testRight, Expr.mul_def, factor, σ', mismatchSlot, lowerSlot,
      Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, lowerValue, vd, ρ, inputs, σ]
  have threshold : zl > zr ↔ eval ρ testRight < eval ρ testLeft := by
    rw [GT.gt, IScalar.lt_equiv, leftValue, rightValue]
  have sign : 0 ≤ zm.val := vm ▸ eval_mismatch_nonneg ρ
  have castValue : ((IScalar.hcast .U128 zm).val : ℤ) = zm.val :=
    (hcast_val_eq_iff zm).2 ⟨sign, boxM.2.trans (mismatch_hi.le.trans (by decide))⟩
  refine ⟨IScalar.hcast .U128 zm, castValue.trans vm, ?_⟩
  let certified : leaf.CertifiedRt0Repair :=
    { request, squared_mismatch_numerator := IScalar.hcast .U128 zm }
  let refused : core.result.Result leaf.CertifiedRt0Repair leaf.Rt0RepairRefusal :=
    .Err .InsufficientRelativeEvidence
  have tail : (do
      let left ← exec σ' leftTail
      let right ← exec σ' rightTail
      if left > right then ok refused else ok (.Ok certified)) =
      ok (if eval ρ testRight < eval ρ testLeft then refused else .Ok certified) := by
    rw [el, er, bind_tc_ok, bind_tc_ok]
    by_cases exceeds : eval ρ testRight < eval ρ testLeft
    · rw [if_pos (threshold.2 exceeds), if_pos exceeds]
    · rw [if_neg (mt threshold.1 exceeds), if_neg exceeds]
  refine Eq.trans ?_ tail
  unfold leaf.verify_rt0_repair
  rw [admittedTrue, hm]
  simp only [bind_tc_ok, ↓reduceIte, lift, relative]
  rw [hd, bind_tc_ok, show (0#i128 : I128) = IScalar.zero from rfl, ok_ite, bind_tc_ok,
    relativeScale]
  range_exec [leftTail, rightTail, factor, σ', mismatchSlot, lowerSlot, σ, words, lower,
    refused, certified, tryMk_ofInt (ty := .I128) 256 (by decide)]

/-! ## Control in Aeneas arithmetic -/

/-- The words of `extreme` in `i64`. -/
def extremeWords (i : ℕ) : I64 :=
  if i < 20 then 2147483647#i64 else if i < 40 then (-2147483648)#i64 else 0#i64

theorem extremeWords_val : (fun i => (extremeWords i).val) = extreme := by
  funext i
  unfold extremeWords extreme
  split_ifs <;> decide

/-- Aeneas checked `I64` execution of the shared mismatch form fails with `integerOverflow` on the
extreme input words. No extracted function computes in `I64`; this checks that `run = none`
is a failure of the same checked arithmetic one word narrower. -/
theorem mismatchShared_fails_i64 : exec extremeWords mismatchShared = fail .integerOverflow := by
  apply exec_of_run_none
  rw [extremeWords_val]
  exact mismatchShared_overflows_i64

end Navier.HangingFaceFluxSource.RangeKernel.RT0
