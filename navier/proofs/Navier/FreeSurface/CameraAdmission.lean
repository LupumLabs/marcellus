import Navier.FreeSurface.CameraGeometry

/-! All-input typed admission and exact finite receipt invariants. -/

open Aeneas Aeneas.Std Result WP ControlFlow NavierFreeSurfaceCameraSource
open scoped BigOperators

namespace Navier.FreeSurface.CameraSource

open CameraModel

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

def branchDensity (branch : Branch) : ℕ :=
  if branch.original_weight.val = 0 then 0 else density (coefficients branch)

structure CertifiedBranch (branch : Branch) (window : Window) : Prop where
  valid : BranchValid branch window
  geometry : branch.original_weight.val ≠ 0 → Geometry (coefficients branch)

def BranchDensityMeaning (branch : Branch) (window : Window) : core.result.Result Std.U128 Error → Prop
  | .Ok cap => CertifiedBranch branch window ∧ cap.val = branchDensity branch
  | .Err _ => True

theorem branch_density_total (branch : Branch) (index : Std.Usize) (window : Window) :
    ∃ reply, free_surface.camera.branch_density branch index window = ok reply ∧
      BranchDensityMeaning branch window reply := by
  obtain ⟨validated, validationCall, validationMeaning⟩ := validate_branch_total branch index window
  cases validated with
  | Err error =>
    refine ⟨.Err error, ?_, trivial⟩
    simp! only [free_surface.camera.branch_density, validationCall, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame, core.convert.FromSame.from]
  | Ok returnedUnit =>
    cases returnedUnit
    by_cases zero : branch.original_weight = 0#u32
    · have zeroValue : branch.original_weight.val = 0 := by scalar_tac
      refine ⟨.Ok 0#u128, ?_, ⟨validationMeaning, fun nonzero => False.elim (nonzero zeroValue)⟩, ?_⟩
      · simp only [free_surface.camera.branch_density, validationCall, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry.branch, if_pos zero]
      · simp only [branchDensity, if_pos zeroValue]
        rfl
    · have nonzeroValue : branch.original_weight.val ≠ 0 := by scalar_tac
      obtain ⟨reply, geometryCall, geometryMeaning⟩ := geometry_density_total branch index validationMeaning.boxes
      refine ⟨reply, ?_, ?_⟩
      · simp only [free_surface.camera.branch_density, validationCall, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry.branch, if_neg zero, geometryCall]
      · cases reply with
        | Err error => trivial
        | Ok cap =>
          exact ⟨⟨validationMeaning, fun _ => geometryMeaning.1⟩,
            by simpa only [branchDensity, if_neg nonzeroValue] using geometryMeaning.2.1⟩

private instance : Inhabited Branch := ⟨free_surface.camera.ZERO_BRANCH⟩

def inputBranch (branches : Slice Branch) (index : ℕ) : Branch := branches.val[index]!

def originalSum (branches : Slice Branch) (count : ℕ) : ℕ :=
  ∑ index ∈ Finset.range count, (inputBranch branches index).original_weight.val

def retainedSum (branches : Slice Branch) (count : ℕ) : ℕ :=
  ∑ index ∈ Finset.range count, (inputBranch branches index).retained_weight.val

def densityMaximum (branches : Slice Branch) (count : ℕ) : ℕ :=
  (Finset.range count).sup (fun index => branchDensity (inputBranch branches index))

theorem originalSum_zero (branches : Slice Branch) : originalSum branches 0 = 0 := by simp [originalSum]
theorem retainedSum_zero (branches : Slice Branch) : retainedSum branches 0 = 0 := by simp [retainedSum]
theorem densityMaximum_zero (branches : Slice Branch) : densityMaximum branches 0 = 0 := by simp [densityMaximum]

theorem originalSum_succ (branches : Slice Branch) (index : ℕ) :
    originalSum branches (index + 1) = originalSum branches index + (inputBranch branches index).original_weight.val := by
  simp only [originalSum, Finset.sum_range_succ]

theorem retainedSum_succ (branches : Slice Branch) (index : ℕ) :
    retainedSum branches (index + 1) = retainedSum branches index + (inputBranch branches index).retained_weight.val := by
  simp only [retainedSum, Finset.sum_range_succ]

theorem densityMaximum_succ (branches : Slice Branch) (index : ℕ) :
    densityMaximum branches (index + 1) = max (branchDensity (inputBranch branches index))
      (densityMaximum branches index) := by
  simp only [densityMaximum, Finset.range_add_one, Finset.sup_insert]

theorem originalSum_le (branches : Slice Branch) (count : ℕ) : originalSum branches count ≤ count * (2 ^ 32 - 1) := by
  calc
    _ ≤ ∑ _index ∈ Finset.range count, (2 ^ 32 - 1) :=
      Finset.sum_le_sum (fun index _ => by have := (inputBranch branches index).original_weight.bv.isLt; scalar_tac)
    _ = _ := by simp

theorem retainedSum_le (branches : Slice Branch) (count : ℕ) : retainedSum branches count ≤ count * (2 ^ 32 - 1) := by
  calc
    _ ≤ ∑ _index ∈ Finset.range count, (2 ^ 32 - 1) :=
      Finset.sum_le_sum (fun index _ => by have := (inputBranch branches index).retained_weight.bv.isLt; scalar_tac)
    _ = _ := by simp

structure PrefixMeaning (branches : Slice Branch) (window : Window)
    (stored : Array Branch 16#usize) (original retained : Std.U64) (cap : Std.U128) (count : ℕ) : Prop where
  original_mass : original.val = originalSum branches count
  retained_mass : retained.val = retainedSum branches count
  density : cap.val = densityMaximum branches count
  stored : ∀ index < count, stored.val[index]! = inputBranch branches index
  certified : ∀ index < count, CertifiedBranch (inputBranch branches index) window

structure Meaning (branches : Slice Branch) (window : Window) (receipt : Receipt) : Prop where
  window_eq : receipt.window = window
  ordered : window.first_q32.val ≤ window.last_q32.val
  length_eq : receipt.count = Slice.len branches
  length_bound : receipt.count.val ≤ 16
  positive_mass : 0 < receipt.original_mass.val
  original_mass : receipt.original_mass.val = originalSum branches branches.length
  retained_mass : receipt.retained_mass.val = retainedSum branches branches.length
  omitted_mass : receipt.omitted_mass.val + receipt.retained_mass.val = receipt.original_mass.val
  density : receipt.density_cap.«raw».val = densityMaximum branches branches.length
  stored : ∀ index < branches.length, receipt.branches.val[index]! = inputBranch branches index
  certified : ∀ index < branches.length, CertifiedBranch (inputBranch branches index) window

abbrev LoopState := Array Branch 16#usize × Std.U64 × Std.U64 × Std.U128 × Option Error × Std.Usize
abbrev LoopReply := Array Branch 16#usize × Std.U64 × Std.U64 × Std.U128 × Option Error

private structure LoopInvariant (branches : Slice Branch) (window : Window) (state : LoopState) : Prop where
  bound : state.2.2.2.2.2.val ≤ branches.length
  prior : state.2.2.2.2.1 = none →
    PrefixMeaning branches window state.1 state.2.1 state.2.2.1 state.2.2.2.1 state.2.2.2.2.2.val

private def LoopMeaning (branches : Slice Branch) (window : Window) (reply : LoopReply) : Prop :=
  reply.2.2.2.2 = none → PrefixMeaning branches window reply.1 reply.2.1 reply.2.2.1 reply.2.2.2.1 branches.length

private theorem prefix_extend (branches : Slice Branch) (window : Window)
    (stored nextStored : Array Branch 16#usize) (original retained nextOriginal nextRetained : Std.U64)
    (cap nextCap : Std.U128) (index : ℕ) (slot : index < 16)
    (prior : PrefixMeaning branches window stored original retained cap index)
    (certified : CertifiedBranch (inputBranch branches index) window)
    (storedValue : nextStored.val = stored.val.set index (inputBranch branches index))
    (originalValue : nextOriginal.val = original.val + (inputBranch branches index).original_weight.val)
    (retainedValue : nextRetained.val = retained.val + (inputBranch branches index).retained_weight.val)
    (capValue : nextCap.val = max (branchDensity (inputBranch branches index)) cap.val) :
    PrefixMeaning branches window nextStored nextOriginal nextRetained nextCap (index + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [originalValue, originalSum_succ, prior.original_mass]
  · rw [retainedValue, retainedSum_succ, prior.retained_mass]
  · rw [capValue, densityMaximum_succ, prior.density]
  · intro j earlier
    rw [storedValue]
    by_cases same : j = index
    · subst j
      have inside : index < stored.length := by have := stored.property; scalar_tac
      exact List.set_getElem!_eq _ _ _ _ ⟨inside, rfl⟩
    · have earlierIndex : j < index := by omega
      rw [List.set_getElem!_ne stored.val index j (inputBranch branches index) (by omega)]
      exact prior.stored j earlierIndex
  · intro j earlier
    by_cases same : j = index
    · subst j; exact certified
    · exact prior.certified j (by omega)

private theorem loop_spec (branches : Slice Branch) (window : Window)
    (size : branches.length ≤ 16)
    (stored : Array Branch 16#usize) (original retained : Std.U64) (cap : Std.U128)
    (refusal : Option Error) (index : Std.Usize)
    (invariant : LoopInvariant branches window (stored, original, retained, cap, refusal, index)) :
    free_surface.camera.admit_loop window.first_q32 window.last_q32 branches (Slice.len branches)
      stored original retained cap refusal index ⦃ reply => LoopMeaning branches window reply ⦄ := by
  unfold free_surface.camera.admit_loop
  apply loop.spec_decr_nat
    (measure := fun state : LoopState => branches.length - state.2.2.2.2.2.val)
    (inv := LoopInvariant branches window)
    (post := LoopMeaning branches window)
    (body := fun state : LoopState => free_surface.camera.admit_loop.body window.first_q32 window.last_q32
      branches (Slice.len branches) state.1 state.2.1 state.2.2.1 state.2.2.2.1 state.2.2.2.2.1 state.2.2.2.2.2)
    (x := (stored, original, retained, cap, refusal, index))
  · rintro ⟨a, o, r, c, refusal, i⟩ inv
    by_cases inside : i < Slice.len branches
    · have within : i.val < branches.length := by scalar_tac
      have slot : i.val < a.length := by have := a.property; scalar_tac
      have read : Slice.index_usize branches i = ok (inputBranch branches i.val) := by
        obtain ⟨value, called, same⟩ := spec_imp_exists (Slice.index_usize_spec branches i within)
        simpa only [inputBranch, same, getElem!_pos branches.val i.val within] using called
      obtain ⟨i1, increment, indexValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have indexMeaning : i1.val = i.val + 1 := by scalar_tac
      cases refusal with
      | some error =>
        simp only [free_surface.camera.admit_loop.body, if_pos inside, core.option.Option.is_none, increment, bind_tc_ok]
        constructor
        · exact ⟨by scalar_tac, fun impossible => by cases impossible⟩
        · scalar_tac
      | none =>
        have prior := inv.prior rfl
        obtain ⟨reply, branchCall, branchMeaning⟩ := branch_density_total (inputBranch branches i.val) i window
        cases reply with
        | Err error =>
          simp only [free_surface.camera.admit_loop.body, if_pos inside, core.option.Option.is_none, read, branchCall,
            increment, bind_tc_ok]
          constructor
          · exact ⟨by scalar_tac, fun impossible => by cases impossible⟩
          · scalar_tac
        | Ok branchCap =>
          have originalBound := originalSum_le branches i.val
          have retainedBound := retainedSum_le branches i.val
          have originalCell := (inputBranch branches i.val).original_weight.bv.isLt
          have retainedCell := (inputBranch branches i.val).retained_weight.bv.isLt
          have originalCast := core.convert.num.FromU64U32.from_val_eq (inputBranch branches i.val).original_weight
          have retainedCast := core.convert.num.FromU64U32.from_val_eq (inputBranch branches i.val).retained_weight
          obtain ⟨o1, originalCall, originalValue⟩ := spec_imp_exists
            (Std.U64.add_spec (x := o) (y := core.convert.num.FromU64U32.from (inputBranch branches i.val).original_weight)
              (by have := prior.original_mass; scalar_tac))
          obtain ⟨r1, retainedCall, retainedValue⟩ := spec_imp_exists
            (Std.U64.add_spec (x := r) (y := core.convert.num.FromU64U32.from (inputBranch branches i.val).retained_weight)
              (by have := prior.retained_mass; scalar_tac))
          obtain ⟨a1, updated, storedValue⟩ := spec_imp_exists (Array.update_spec a i (inputBranch branches i.val) slot)
          let c1 := if branchCap > c then branchCap else c
          have capCall : (if branchCap > c then ok branchCap else ok c) = (ok c1 : Result Std.U128) := by
            by_cases greater : branchCap > c <;> simp [c1, greater]
          have capValue : c1.val = max (branchDensity (inputBranch branches i.val)) c.val := by
            have meaning := branchMeaning.2
            dsimp only [c1]
            split <;> scalar_tac
          simp only [free_surface.camera.admit_loop.body, if_pos inside, core.option.Option.is_none, read, branchCall, capCall,
            lift, originalCall, retainedCall, updated, increment, bind_tc_ok]
          constructor
          · refine ⟨by scalar_tac, fun _ => ?_⟩
            rw [indexMeaning]
            exact prefix_extend branches window a a1 o r o1 r1 c c1 i.val (by omega) prior branchMeaning.1
              (by rw [storedValue]; rfl) (by simpa only [originalCast] using originalValue)
              (by simpa only [retainedCast] using retainedValue) capValue
          · scalar_tac
    · have finished : i.val = branches.length := by have := inv.bound; scalar_tac
      simp only [free_surface.camera.admit_loop.body, if_neg inside, spec_ok]
      intro noRefusal
      simpa only [finished] using inv.prior noRefusal
  · exact invariant

/-- Every typed input returns a receipt or a typed refusal, without a machine failure. -/
theorem admit_total (window : Window) (branches : Slice Branch) :
    ∃ reply, free_surface.camera.admit window branches = ok reply ∧
      (match reply with | .Ok receipt => Meaning branches window receipt | .Err _ => True) := by
  unfold free_surface.camera.admit
  by_cases badTime : window.first_q32 > window.last_q32
  · simp only [if_pos badTime]
    exact ⟨_, rfl, trivial⟩
  · simp only [if_neg badTime]
    by_cases tooMany : Slice.len branches > free_surface.camera.MAX_AFFINE_BRANCHES
    · simp only [if_pos tooMany]
      exact ⟨_, rfl, trivial⟩
    · simp only [if_neg tooMany]
      have size : branches.length ≤ 16 := by have := limit_value; scalar_tac
      have initial : LoopInvariant branches window
          (Array.repeat 16#usize free_surface.camera.ZERO_BRANCH, 0#u64, 0#u64, 0#u128, none, 0#usize) := by
        refine ⟨by scalar_tac, fun _ => ?_⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · exact (originalSum_zero branches).symm
        · exact (retainedSum_zero branches).symm
        · exact (densityMaximum_zero branches).symm
        · intro index impossible; change index < 0 at impossible; omega
        · intro index impossible; change index < 0 at impossible; omega
      obtain ⟨reply, loopCall, loopMeaning⟩ := spec_imp_exists
        (loop_spec branches window size _ _ _ _ _ _ initial)
      rcases reply with ⟨stored, original, retained, cap, refusal⟩
      simp only [loopCall, bind_tc_ok]
      cases refusal with
      | some error => exact ⟨_, rfl, trivial⟩
      | none =>
        change ∃ reply : core.result.Result Receipt Error, (if original = 0#u64 then
          ok (.Err .ZeroOriginalMass) else _) = ok reply ∧
          (match reply with | .Ok receipt => Meaning branches window receipt | .Err _ => True)
        have prior := loopMeaning rfl
        by_cases zero : original = 0#u64
        · simp only [if_pos zero]
          exact ⟨_, rfl, trivial⟩
        · simp only [if_neg zero]
          have coverage : retained.val ≤ original.val := by
            rw [prior.retained_mass, prior.original_mass]
            unfold retainedSum originalSum
            exact Finset.sum_le_sum (fun index member =>
              (prior.certified index (Finset.mem_range.mp member)).valid.retention)
          obtain ⟨omitted, omittedCall, omittedValue, _⟩ := spec_imp_exists
            (Std.U64.sub_spec (x := original) (y := retained) coverage)
          simp only [omittedCall, bind_tc_ok]
          refine ⟨_, rfl, rfl, by scalar_tac, rfl, size, by scalar_tac,
            prior.original_mass, prior.retained_mass, ?_, prior.density, prior.stored, prior.certified⟩
          change omitted.val + retained.val = original.val
          omega

/-- Every successful emitted return carries the full finite admission meaning. -/
theorem admit_success (window : Window) (branches : Slice Branch) (receipt : Receipt)
    (actual : free_surface.camera.admit window branches = ok (.Ok receipt)) :
    Meaning branches window receipt := by
  obtain ⟨reply, called, meaning⟩ := admit_total window branches
  rw [actual] at called
  cases called
  exact meaning

end Navier.FreeSurface.CameraSource
