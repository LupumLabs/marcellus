import Max.Fracture.FrozenWorkPhysical
import Max.Fracture.FrozenWorkReplay
import Max.Fracture.FrozenWorkBipyramidData

/-! A single accepted A-source receipt accompanies two checked native projections.
The signed query on the final native field has the opposite sign. -/

namespace Max.FrozenWorkBipyramid

open Aeneas Aeneas.Std Result Matrix
open MaxFrozenWorkSource.frozen_work
open FrozenWorkReplay FrozenWorkReceipt FrozenWorkPhysical FrozenWorkBipyramidData

set_option autoImplicit false
set_option maxRecDepth 4096

abbrev GramData := Slice I32 × U32
abbrev VectorData := Slice I64 × U32
abbrev Coefficients := Edge → ℚ

def matrix (g : GramData) : Matrix Edge Edge ℚ := gramRat columns g.1 g.2 5
def coefficients (v : VectorData) : Coefficients := vector64 v.1 v.2 5
def query : Coefficients := vector32 test.1 test.2 5

def scan (g : GramData) (a m : VectorData) : Result (Option Usize) :=
  kernel.first_mismatch columns g.1 g.2 a.1 a.2 m.1 m.2

private theorem accepts_iff (g : GramData) (a m : VectorData)
    (layout : g.1.length = m.1.length * columns.val) (width : a.1.length = columns.val)
    (height : m.1.length = 5) (gpos : 0 < g.2.val) (apos : 0 < a.2.val) (mpos : 0 < m.2.val) :
    scan g a m = ok none ↔ MomentsBound (matrix g) (coefficients a) (coefficients m) := by
  have resize (n : Nat) (hn : n = 5) :
      MomentsBound (gramRat columns g.1 g.2 n) (vector64 a.1 a.2 columns.val) (vector64 m.1 m.2 n) ↔
        MomentsBound (matrix g) (coefficients a) (coefficients m) := by subst n; rfl
  exact (first_mismatch_eq_none_iff columns g.1 g.2 a.1 a.2 m.1 m.2
    (by decide) layout width gpos apos mpos).trans (resize _ height)

private theorem assembly_of_entries (g : GramData) (t s : Split)
    (entries : ∀ i j, matrix g i j = gram t s i j) : Assembles (matrix g) (pairing t s) :=
  fun i j => (entries i j).trans (basis_pairing t s i j)

/-- Every entry of each serialized matrix agrees with exact Cartesian integration. -/
theorem assemblies :
    Assembles (matrix gramDA) (pairing splitD splitA) ∧
    Assembles (matrix gramBA) (pairing splitB splitA) ∧
    Assembles (matrix gramBB) (pairing splitB splitB) ∧
    Assembles (matrix gramDB) (pairing splitD splitB) ∧
    Assembles (matrix gramDD) (pairing splitD splitD) := by
  refine ⟨assembly_of_entries _ _ _ ?_, assembly_of_entries _ _ _ ?_,
    assembly_of_entries _ _ _ ?_, assembly_of_entries _ _ _ ?_, assembly_of_entries _ _ _ ?_⟩
  all_goals decide +kernel

/-- Extracted first-mismatch scans accept all original moments and both sides
of both native projection equations, over their respective native meshes. -/
theorem all_rows_replay :
    scan gramDA sourceA frozen = ok none ∧
    scan gramBA sourceA loadB = ok none ∧ scan gramBB nativeB loadB = ok none ∧
    scan gramDB nativeB loadD = ok none ∧ scan gramDD nativeD loadD = ok none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals apply (accepts_iff _ _ _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).mpr
  all_goals unfold MomentsBound; decide +kernel

/-- Construct the source-indexed receipt from the verdict of the extracted scan. -/
def originalReceipt : Receipt (matrix gramDA) (coefficients sourceA) :=
  ⟨coefficients frozen, (accepts_iff _ _ _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).mp all_rows_replay.1⟩

private theorem action_of_scan {g : GramData} {a m : VectorData}
    (layout : g.1.length = m.1.length * columns.val) (width : a.1.length = columns.val)
    (height : m.1.length = 5) (gpos : 0 < g.2.val) (apos : 0 < a.2.val) (mpos : 0 < m.2.val)
    (accepted : scan g a m = ok none) : matrix g *ᵥ coefficients a = coefficients m :=
  (funext ((accepts_iff g a m layout width height gpos apos mpos).mp accepted)).symm

theorem checked_projections :
    Projects (matrix gramBB) (matrix gramBA) (coefficients sourceA) (coefficients nativeB) ∧
    Projects (matrix gramDD) (matrix gramDB) (coefficients nativeB) (coefficients nativeD) := by
  obtain ⟨_, aba, abb, adb, add⟩ := all_rows_replay
  constructor <;> unfold Projects
  · exact (action_of_scan (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) abb).trans
      (action_of_scan (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) aba).symm
  · exact (action_of_scan (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) add).trans
      (action_of_scan (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) adb).symm

abbrev State := Handoff (matrix gramDA) (coefficients sourceA) Coefficients

/-- A handoff step admits a supplied native solution against the incoming native field. -/
def projectedStep (st : State) (mass cross : Matrix Edge Edge ℚ) (next : Coefficients)
    (_verified : Projects mass cross st.native next) : State :=
  st.advance (fun _ => next)

def initial : State := ⟨originalReceipt, coefficients sourceA⟩
def middle : State :=
  projectedStep initial (matrix gramBB) (matrix gramBA) (coefficients nativeB) checked_projections.1
def finalState : State :=
  projectedStep middle (matrix gramDD) (matrix gramDB) (coefficients nativeD) checked_projections.2

theorem native_states_distinct : initial.native ≠ middle.native ∧ middle.native ≠ finalState.native := by
  have ab : initial.native 0 ≠ middle.native 0 := by decide +kernel
  have bd : middle.native 0 ≠ finalState.native 0 := by decide +kernel
  exact ⟨fun eq => ab (congrFun eq 0), fun eq => bd (congrFun eq 0)⟩

/-- The two actual handoff states satisfy the physical normal equations for every test. -/
theorem handoff_native_projections :
    (∀ e, pairing splitB splitB e middle.native = pairing splitB splitA e initial.native) ∧
    (∀ e, pairing splitD splitD e finalState.native = pairing splitD splitB e middle.native) := by
  obtain ⟨_, ba, bb, db, dd⟩ := assemblies
  exact ⟨(projects_iff_native_test_work bb ba _ _).mp checked_projections.1,
    (projects_iff_native_test_work dd db _ _).mp checked_projections.2⟩

/-- Each hop preserves the signed work of the frozen A-source in the D test frame. -/
theorem handoff_original_work (d : Coefficients) :
    initial.receipt.work d = pairing splitD splitA d initial.native ∧
    middle.receipt.work d = pairing splitD splitA d initial.native ∧
    finalState.receipt.work d = pairing splitD splitA d initial.native := by
  have h := originalReceipt.work_eq assemblies.1 d
  exact ⟨h, h, h⟩

def evaluation (m : VectorData) : Result (I128 × U64) :=
  kernel.evaluate test.1 test.2 m.1 m.2

private theorem eval_replay (m : VectorData) (n : I128) (d : U64)
    (height : m.1.length ≤ 64) (shape : test.1.length = m.1.length)
    (hn : (∑ i ∈ Finset.range m.1.length,
      CurlBudgetScans.entry32 test.1 i * CurlBudgetScans.entry64 m.1 i) = n.val)
    (hd : test.2.val * m.2.val = d.val) : evaluation m = ok (n,d) := by
  obtain ⟨num, den, run, numVal, denVal⟩ := evaluate_spec test.1 test.2 m.1 m.2 height shape
  have nEq : num = n := IScalar.eq_of_val_eq (numVal.trans hn)
  have dEq : den = d := UScalar.eq_of_val_eq (denVal.trans hd)
  simpa only [evaluation, nEq, dEq] using run

/-- The exact unreduced numerator and denominator returned by each extracted evaluator. -/
theorem evaluations_replay :
    evaluation frozen = ok (directWorkNumerator, directWorkDenominator) ∧
    evaluation loadD = ok (nativeWorkNumerator, nativeWorkDenominator) := by
  constructor <;> apply eval_replay <;> decide +kernel

/-- Relate both raw evaluations to the signed physical work at the end of the chain. -/
theorem final_signed_work :
    finalState.receipt.work query = directWork ∧
    pairing splitD splitA query initial.native = directWork ∧
    pairing splitD splitD query finalState.native = nativeWork ∧
    (directWorkNumerator.val : ℚ) / directWorkDenominator.val = directWork ∧
    (nativeWorkNumerator.val : ℚ) / nativeWorkDenominator.val = nativeWork ∧
    nativeWork < 0 ∧ 0 < directWork := by
  have exactWork : finalState.receipt.work query = directWork := by
    change query ⬝ᵥ coefficients frozen = directWork
    decide +kernel
  have finalMoments := action_of_scan (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) all_rows_replay.2.2.2.2
  refine ⟨exactWork, (handoff_original_work query).2.2.symm.trans exactWork, ?_, ?_⟩
  · rw [assemblies.2.2.2.2.work_eq]
    change query ⬝ᵥ (matrix gramDD *ᵥ coefficients nativeD) = _
    rw [finalMoments]
    decide +kernel
  · decide +kernel

/-- The signed correction on the final D field exactly recovers the physical
work lost across the two projections. -/
theorem final_correction :
    query ⬝ᵥ finalState.receipt.correction (matrix gramDD) finalState.native = 3023 / 103680 := by
  have corrected := finalState.receipt.native_work_add_correction assemblies.1 assemblies.2.2.2.2
    finalState.native query
  have original : pairing splitD splitA query (coefficients sourceA) = directWork := final_signed_work.2.1
  rw [original, final_signed_work.2.2.1] at corrected
  have gap : directWork - nativeWork = 3023 / 103680 := by decide +kernel
  linarith

/-- The final native moments pass their own mass system. Submitting them as
the frozen original source moments fails the extracted check at the first row. -/
theorem overwritten_rejected : scan gramDA sourceA loadD = ok (some 0#usize) := by
  obtain ⟨out, run, spec⟩ := first_mismatch_spec columns gramDA.1 gramDA.2 sourceA.1 sourceA.2
    loadD.1 loadD.2 (by decide) (by decide) (by decide)
  let pass := fun i => CurlBudgetScans.rowPairing columns gramDA.1 sourceA.1 i * (loadD.2.val : ℤ) =
    CurlBudgetScans.entry64 loadD.1 i * (gramDA.2.val : ℤ) * (sourceA.2.val : ℤ)
  have fails : ¬ pass 0 := by decide +kernel
  change CurlBudgetScans.FirstMismatch loadD.1.length pass out at spec
  cases out with
  | none => exact (fails (spec 0 (by decide))).elim
  | some i =>
    have atZero : i.val = 0 := by
      by_contra h
      exact fails (spec.2.2 0 (Nat.pos_of_ne_zero h))
    have eq : i = 0#usize := UScalar.eq_of_val_eq atZero
    simpa only [scan, eq] using run

/-- For the actual final receipt, the output of the extracted evaluator equals
the physical A-source/D-test volume pairing, even though the final D field
gives the opposite sign for that test. -/
theorem frozen_evaluation_after_handoffs :
    evaluation frozen = ok (directWorkNumerator, directWorkDenominator) ∧
    (directWorkNumerator.val : ℚ) / directWorkDenominator.val = finalState.receipt.work query ∧
    (finalState.receipt.work query : ℝ) =
      ∑ i, ∑ j, (query i : ℝ) * initial.native j * basisIntegral splitD splitA i j ∧
    pairing splitD splitD query finalState.native < 0 ∧ 0 < finalState.receipt.work query := by
  obtain ⟨hw, _, hn, hnum, _, neg, pos⟩ := final_signed_work
  refine ⟨evaluations_replay.1, hnum.trans hw.symm, ?_, hn.trans_lt neg, hw.symm ▸ pos⟩
  rw [(handoff_original_work query).2.2, pairing_eq_integrals]

end Max.FrozenWorkBipyramid

/-- info: 'Max.FrozenWorkBipyramid.assemblies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenWorkBipyramid.assemblies

/-- info: 'Max.FrozenWorkBipyramid.all_rows_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenWorkBipyramid.all_rows_replay

/-- info: 'Max.FrozenWorkBipyramid.handoff_native_projections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenWorkBipyramid.handoff_native_projections

/-- info: 'Max.FrozenWorkBipyramid.frozen_evaluation_after_handoffs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenWorkBipyramid.frozen_evaluation_after_handoffs

/-- info: 'Max.FrozenWorkBipyramid.overwritten_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenWorkBipyramid.overwritten_rejected

/-- info: 'Max.FrozenWorkBipyramid.final_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenWorkBipyramid.final_correction
