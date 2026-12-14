import Navier.FreeSurfaceResponseResidualSource.ResidualPrefix
import Navier.FreeSurfaceResponseResidualSource.TraversalArithmetic

/-! Actual residual-stage writes and their fixed reconstructed-base targets.
Every successful source call advances one written prefix. Refusals retain the
entire prior state; availability and physical-unit normalization are separate. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.ResidualTraversal

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response.residual ResidualAssemblyCore TraversalContext TraversalArithmetic

noncomputable section

def modeWord (visit : Fin 6) : Usize := word (visit.val / 2) (by have := visit.isLt; omega)
def phaseWord (visit : Fin 6) : Usize := word (visit.val % 2) (by omega)

def timeWord (kind : Fin 3) (index : Fin (ResidualPrefix.count kind)) : Usize :=
  word (if kind.val = 0 then index.val / 12 else if kind.val = 1 then index.val / 10 else index.val)
    (by have := index.isLt; have := (ResidualPrefix.count_bounds kind).2; split_ifs <;> omega)

def depthWord (kind : Fin 3) (index : Fin (ResidualPrefix.count kind)) : Usize :=
  word (if kind.val = 0 then index.val % 12 else if kind.val = 1 then index.val % 10 else 0)
    (by split_ifs <;> omega)

def coefficientCall (receipt : Receipt) (workspace : Workspace) (visit : Fin 6) (kind : Fin 3)
    (index : Fin (ResidualPrefix.count kind)) : Result (core.result.Result Integer64 arithmetic.Capacity) :=
  if kind.val = 0 then assembly.poloidal receipt workspace.inputs workspace (modeWord visit) (phaseWord visit)
    (timeWord kind index) (depthWord kind index)
  else if kind.val = 1 then assembly.transverse receipt workspace.inputs workspace (modeWord visit) (phaseWord visit)
    (timeWord kind index) (depthWord kind index)
  else assembly.kinematic workspace.inputs workspace (timeWord kind index)

def Frame (before after : State) : Prop :=
  after = {before with
    workspace := {before.workspace with fp := after.workspace.fp, ft := after.workspace.ft, kappa := after.workspace.kappa}
    stage := after.stage, index := after.index, completed_batches := after.completed_batches}

structure Advanced (receipt : Receipt) (inputs : assembly.Inputs) (visit : Fin 6) (base : Workspace)
    (kind : Fin 3) (before : State) (inside : before.index.val < ResidualPrefix.count kind) (after : State) : Prop where
  frame : Frame before after
  index : after.index.val = if before.index.val+1 = ResidualPrefix.count kind then 0 else before.index.val+1
  stage : after.stage = if before.index.val+1 = ResidualPrefix.count kind then ResidualPrefix.nextStage kind else ResidualPrefix.stage kind
  batches : after.completed_batches.val = before.completed_batches.val+1
  counter : before.completed_batches.val < 18446744073709551615
  custody : ∃ value,
    coefficientCall receipt before.workspace visit kind ⟨before.index.val, inside⟩ = ok (.Ok value) ∧
    after.workspace = ResidualPrefix.setStored before.workspace kind ⟨before.index.val, inside⟩ value ∧
    rational value = ResidualPrefix.target receipt inputs visit base kind before.index.val

theorem Advanced.sameData {receipt : Receipt} {inputs : assembly.Inputs} {visit : Fin 6} {base : Workspace}
    {kind : Fin 3} {before after : State} {inside : before.index.val < ResidualPrefix.count kind}
    (advanced : Advanced receipt inputs visit base kind before inside after)
    (prior : ResidualPrefix.SameData base before.workspace) : ResidualPrefix.SameData base after.workspace := by
  obtain ⟨value, _, installed, _⟩ := advanced.custody
  rw [installed]
  exact prior.trans (ResidualPrefix.setStored_sameData before.workspace kind ⟨before.index.val, inside⟩ value)

theorem Advanced.preservesOther {receipt : Receipt} {inputs : assembly.Inputs} {visit : Fin 6} {base : Workspace}
    {kind otherKind : Fin 3} {before after : State} {inside : before.index.val < ResidualPrefix.count kind} {written : Nat}
    (advanced : Advanced receipt inputs visit base kind before inside after)
    (prior : ResidualPrefix.Prefix receipt inputs visit base before.workspace otherKind written)
    (different : kind.val ≠ otherKind.val) : ResidualPrefix.Prefix receipt inputs visit base after.workspace otherKind written := by
  obtain ⟨value, _, installed, _⟩ := advanced.custody
  rw [installed]
  exact ResidualPrefix.preserves_other prior different

private def poloidalCall (receipt : Receipt) (state : State) (mode phase : Usize) :
    Result (core.result.Result Unit ResidualTerminal × State) := do
  let time ← state.index / 12#usize
  let depth ← state.index % 12#usize
  let returned ← assembly.poloidal receipt state.workspace.inputs state.workspace mode phase time depth
  let checked ← checked returned (.ArithmeticCapacity .Poloidal)
  let branch ← core.result.Result.Insts.CoreOpsTry.branch checked
  match branch with
  | .Continue value => do
    let _ ← Array.index_usize state.workspace.fp time
    let (row, back) ← Array.index_mut_usize state.workspace.fp time
    let updated ← Array.update row depth value
    let index ← state.index + 1#usize
    let (stage, next_index) ←
      if index = 36#usize then ok (ResidualStage.Transverse, 0#usize) else ok (ResidualStage.Poloidal, index)
    let batches ← state.completed_batches + 1#u64
    let rows := back updated
    ok (.Ok (), {state with
      workspace := {state.workspace with fp := rows}
      stage := stage, index := next_index, completed_batches := batches})
  | .Break residual => do
    let error ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame ResidualTerminal) residual
    ok (error, state)

private theorem source_poloidal (receipt : Receipt) (state : State) (mode phase : Usize)
    (mode_call : state.mode_phase / 2#usize = ok mode)
    (phase_call : state.mode_phase % 2#usize = ok phase) (stage : state.stage = .Poloidal) :
    step receipt state = poloidalCall receipt state mode phase := by
  unfold step
  rw [mode_call, bind_tc_ok, phase_call, bind_tc_ok, stage]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem poloidal_successful (receipt : Receipt) (inputs : assembly.Inputs) (visit : Fin 6) (base : Workspace)
    (before after : State) (context : ResidualPrefix.Context receipt inputs visit base)
    (same : ResidualPrefix.SameData base before.workspace) (visit_eq : before.mode_phase.val = visit.val)
    (stage : before.stage = .Poloidal) (inside : before.index.val < 36)
    (invariant : ResidualPrefix.Prefix receipt inputs visit base before.workspace 0 before.index.val)
    (called : step receipt before = ok (.Ok (), after)) :
    Advanced receipt inputs visit base 0 before inside after ∧
      ResidualPrefix.Prefix receipt inputs visit base after.workspace 0 (before.index.val+1) := by
  have visit_bound : before.mode_phase.val < 6 := by rw [visit_eq]; exact visit.isLt
  have mode_call : before.mode_phase / 2#usize = ok (modeWord visit) := by
    have actual := div_call before.mode_phase 2#usize (by omega) (by decide)
    simpa only [modeWord, visit_eq, show (2#usize : Usize).val = 2 from rfl] using actual
  have phase_call : before.mode_phase % 2#usize = ok (phaseWord visit) := by
    have actual := rem_call before.mode_phase 2#usize (by omega) (by decide)
    simpa only [phaseWord, visit_eq, show (2#usize : Usize).val = 2 from rfl] using actual
  let time := word (before.index.val / 12) (by omega)
  let depth := word (before.index.val % 12) (by omega)
  have time_call : before.index / 12#usize = ok time := div_call _ _ (by omega) (by decide)
  have depth_call : before.index % 12#usize = ok depth := rem_call _ _ (by omega) (by decide)
  have time_bound : time.val < 3 := by dsimp [time]; omega
  have depth_bound : depth.val < 12 := by dsimp [depth]; omega
  have input_eq : before.workspace.inputs = inputs := same.inputs.trans context.installed_inputs
  have bits : before.workspace.inputs.fractional_bits.val < 256 := by rw [input_eq]; exact context.setup.bits
  rw [source_poloidal receipt before _ _ mode_call phase_call stage, poloidalCall,
    time_call, bind_tc_ok, depth_call, bind_tc_ok] at called
  obtain ⟨returned, assembled, continued⟩ := bind_success called
  cases returned with
  | Err capacity =>
    simp [checked, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at continued
  | Ok value =>
    have source_value := PoloidalAssembly.poloidal_successful receipt before.workspace.inputs before.workspace
      (modeWord visit) (phaseWord visit) time depth bits (by simp [modeWord]; have := visit.isLt; omega)
      (by simp [phaseWord]; omega) (by omega) (by omega) value assembled
    have current_value : rational value = ResidualPrefix.target receipt inputs visit before.workspace 0 before.index.val := by
      change rational value = PoloidalAssembly.poloidalValue receipt inputs before.workspace
        (ReconstructionPrefix.mode visit) (ReconstructionPrefix.phase visit) (before.index.val / 12) (before.index.val % 12)
      simpa only [input_eq, modeWord, phaseWord, time, depth, word_val,
        ReconstructionPrefix.mode, ReconstructionPrefix.phase] using source_value
    have exact_value := current_value.trans (ResidualPrefix.target_sameData receipt inputs visit base before.workspace same 0 before.index.val)
    simp only [checked, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at continued
    rw [readAt_call before.workspace.fp time time_bound, bind_tc_ok, Array.index_mut_usize,
      readAt_call before.workspace.fp time time_bound, bind_tc_ok] at continued
    simp only [bind_tc_ok] at continued
    dsimp! only at continued
    obtain ⟨updated, updated_call, updated_value⟩ := spec_imp_exists
      (Array.update_spec (readAt before.workspace.fp ⟨time.val, time_bound⟩) depth value (by simpa using depth_bound))
    subst updated
    rw [updated_call, bind_tc_ok] at continued
    obtain ⟨next, next_call, next_value⟩ := spec_imp_exists
      (Usize.add_spec (x := before.index) (y := 1#usize) (by scalar_tac))
    have next_eq : next.val = before.index.val+1 := by scalar_tac
    have last_iff : next = 36#usize ↔ before.index.val+1 = 36 := by
      constructor
      · intro equal
        have exact_value := congrArg UScalar.val equal
        change next.val = 36 at exact_value
        omega
      · intro equal
        apply UScalar.eq_of_val_eq
        change next.val = 36
        omega
    rw [next_call, bind_tc_ok] at continued
    split_ifs at continued with final
    all_goals
      simp only [bind_tc_ok] at continued
      dsimp! only at continued
      obtain ⟨batches, batches_call, ended⟩ := bind_success continued
      have batch_equation := increment_success before.completed_batches batches batches_call
      cases ended
      have installed : {before.workspace with fp := (before.workspace.fp.set time
          ((readAt before.workspace.fp ⟨time.val, time_bound⟩).set depth value))} =
          ResidualPrefix.setStored before.workspace 0 ⟨before.index.val, inside⟩ value := by
        rfl
      refine ⟨⟨rfl, ?_, ?_, batch_equation.2, batch_equation.1, ⟨value, ?_, installed, exact_value⟩⟩, ?_⟩
      · change _ = if before.index.val+1 = 36 then 0 else before.index.val+1
        first
        | rw [if_pos (last_iff.mp final)]
          rfl
        | rw [if_neg (fun equal => final (last_iff.mpr equal))]
          exact next_eq
      · change _ = if before.index.val+1 = 36 then ResidualStage.Transverse else ResidualStage.Poloidal
        first
        | rw [if_pos (last_iff.mp final)]
        | rw [if_neg (fun equal => final (last_iff.mpr equal))]

      · exact assembled
      · rw [installed]
        exact ResidualPrefix.advance (kind := 0) (index := ⟨before.index.val, inside⟩) (value := value) invariant exact_value

set_option backward.isDefEq.respectTransparency false in
theorem poloidal_refused (receipt : Receipt) (before after : State) (stage : before.stage = .Poloidal)
    (refusal : ResidualTerminal) (called : step receipt before = ok (.Err refusal, after)) :
    after = before ∧ refusal = .ArithmeticCapacity .Poloidal := by
  obtain ⟨mode, mode_call, _⟩ := spec_imp_exists (Usize.div_spec before.mode_phase (y := 2#usize) (by decide))
  obtain ⟨phase, phase_call, _⟩ := spec_imp_exists (Usize.rem_spec before.mode_phase (y := 2#usize) (by decide))
  rw [source_poloidal receipt before mode phase mode_call phase_call stage, poloidalCall] at called
  obtain ⟨time, _, continued⟩ := bind_success called
  obtain ⟨depth, _, continued⟩ := bind_success continued
  obtain ⟨returned, _, continued⟩ := bind_success continued
  cases returned with
  | Err capacity =>
    simp only [checked, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok] at continued
    cases continued
    exact ⟨rfl, rfl⟩
  | Ok value =>
    simp only [checked, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at continued
    obtain ⟨_, _, continued⟩ := bind_success continued
    obtain ⟨pair, _, continued⟩ := bind_success continued
    rcases pair with ⟨row, back⟩
    obtain ⟨_, _, continued⟩ := bind_success continued
    obtain ⟨index, _, continued⟩ := bind_success continued
    obtain ⟨cursor, _, continued⟩ := bind_success continued
    rcases cursor with ⟨stage, next_index⟩
    obtain ⟨batches, _, ended⟩ := bind_success continued
    cases ended

private def transverseCall (receipt : Receipt) (state : State) (mode phase : Usize) :
    Result (core.result.Result Unit ResidualTerminal × State) := do
  let time ← state.index / 10#usize
  let depth ← state.index % 10#usize
  let returned ← assembly.transverse receipt state.workspace.inputs state.workspace mode phase time depth
  let checked ← checked returned (.ArithmeticCapacity .Transverse)
  let branch ← core.result.Result.Insts.CoreOpsTry.branch checked
  match branch with
  | .Continue value => do
    let _ ← Array.index_usize state.workspace.ft time
    let (row, back) ← Array.index_mut_usize state.workspace.ft time
    let updated ← Array.update row depth value
    let index ← state.index + 1#usize
    let (stage, next_index) ←
      if index = 30#usize then ok (ResidualStage.Kinematic, 0#usize) else ok (ResidualStage.Transverse, index)
    let batches ← state.completed_batches + 1#u64
    let rows := back updated
    ok (.Ok (), {state with
      workspace := {state.workspace with ft := rows}
      stage := stage, index := next_index, completed_batches := batches})
  | .Break residual => do
    let error ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame ResidualTerminal) residual
    ok (error, state)

private theorem source_transverse (receipt : Receipt) (state : State) (mode phase : Usize)
    (mode_call : state.mode_phase / 2#usize = ok mode)
    (phase_call : state.mode_phase % 2#usize = ok phase) (stage : state.stage = .Transverse) :
    step receipt state = transverseCall receipt state mode phase := by
  unfold step
  rw [mode_call, bind_tc_ok, phase_call, bind_tc_ok, stage]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem transverse_successful (receipt : Receipt) (inputs : assembly.Inputs) (visit : Fin 6) (base : Workspace)
    (before after : State) (context : ResidualPrefix.Context receipt inputs visit base)
    (same : ResidualPrefix.SameData base before.workspace) (visit_eq : before.mode_phase.val = visit.val)
    (stage : before.stage = .Transverse) (inside : before.index.val < 30)
    (invariant : ResidualPrefix.Prefix receipt inputs visit base before.workspace 1 before.index.val)
    (called : step receipt before = ok (.Ok (), after)) :
    Advanced receipt inputs visit base 1 before inside after ∧
      ResidualPrefix.Prefix receipt inputs visit base after.workspace 1 (before.index.val+1) := by
  have visit_bound : before.mode_phase.val < 6 := by rw [visit_eq]; exact visit.isLt
  have mode_call : before.mode_phase / 2#usize = ok (modeWord visit) := by
    have actual := div_call before.mode_phase 2#usize (by omega) (by decide)
    simpa only [modeWord, visit_eq, show (2#usize : Usize).val = 2 from rfl] using actual
  have phase_call : before.mode_phase % 2#usize = ok (phaseWord visit) := by
    have actual := rem_call before.mode_phase 2#usize (by omega) (by decide)
    simpa only [phaseWord, visit_eq, show (2#usize : Usize).val = 2 from rfl] using actual
  let time := word (before.index.val / 10) (by omega)
  let depth := word (before.index.val % 10) (by omega)
  have time_call : before.index / 10#usize = ok time := div_call _ _ (by omega) (by decide)
  have depth_call : before.index % 10#usize = ok depth := rem_call _ _ (by omega) (by decide)
  have time_bound : time.val < 3 := by dsimp [time]; omega
  have depth_bound : depth.val < 10 := by dsimp [depth]; omega
  have input_eq : before.workspace.inputs = inputs := same.inputs.trans context.installed_inputs
  have bits : before.workspace.inputs.fractional_bits.val < 256 := by rw [input_eq]; exact context.setup.bits
  rw [source_transverse receipt before _ _ mode_call phase_call stage, transverseCall,
    time_call, bind_tc_ok, depth_call, bind_tc_ok] at called
  obtain ⟨returned, assembled, continued⟩ := bind_success called
  cases returned with
  | Err capacity =>
    simp [checked, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at continued
  | Ok value =>
    have source_value := TransverseAssembly.transverse_successful receipt before.workspace.inputs before.workspace
      (modeWord visit) (phaseWord visit) time depth bits (by simp [modeWord]; have := visit.isLt; omega)
      (by simp [phaseWord]; omega) (by omega) (by omega) value assembled
    have current_value : rational value = ResidualPrefix.target receipt inputs visit before.workspace 1 before.index.val := by
      change rational value = TransverseAssembly.transverseValue receipt inputs before.workspace
        (ReconstructionPrefix.mode visit) (ReconstructionPrefix.phase visit) (before.index.val / 10) (before.index.val % 10)
      simpa only [input_eq, modeWord, phaseWord, time, depth, word_val,
        ReconstructionPrefix.mode, ReconstructionPrefix.phase] using source_value
    have exact_value := current_value.trans (ResidualPrefix.target_sameData receipt inputs visit base before.workspace same 1 before.index.val)
    simp only [checked, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at continued
    rw [readAt_call before.workspace.ft time time_bound, bind_tc_ok, Array.index_mut_usize,
      readAt_call before.workspace.ft time time_bound, bind_tc_ok] at continued
    simp only [bind_tc_ok] at continued
    dsimp! only at continued
    obtain ⟨updated, updated_call, updated_value⟩ := spec_imp_exists
      (Array.update_spec (readAt before.workspace.ft ⟨time.val, time_bound⟩) depth value (by simpa using depth_bound))
    subst updated
    rw [updated_call, bind_tc_ok] at continued
    obtain ⟨next, next_call, next_value⟩ := spec_imp_exists
      (Usize.add_spec (x := before.index) (y := 1#usize) (by scalar_tac))
    have next_eq : next.val = before.index.val+1 := by scalar_tac
    have last_iff : next = 30#usize ↔ before.index.val+1 = 30 := by
      constructor
      · intro equal
        have exact_value := congrArg UScalar.val equal
        change next.val = 30 at exact_value
        omega
      · intro equal
        apply UScalar.eq_of_val_eq
        change next.val = 30
        omega
    rw [next_call, bind_tc_ok] at continued
    split_ifs at continued with final
    all_goals
      simp only [bind_tc_ok] at continued
      dsimp! only at continued
      obtain ⟨batches, batches_call, ended⟩ := bind_success continued
      have batch_equation := increment_success before.completed_batches batches batches_call
      cases ended
      have installed : {before.workspace with ft := (before.workspace.ft.set time
          ((readAt before.workspace.ft ⟨time.val, time_bound⟩).set depth value))} =
          ResidualPrefix.setStored before.workspace 1 ⟨before.index.val, inside⟩ value := by
        rfl
      refine ⟨⟨rfl, ?_, ?_, batch_equation.2, batch_equation.1, ⟨value, ?_, installed, exact_value⟩⟩, ?_⟩
      · change _ = if before.index.val+1 = 30 then 0 else before.index.val+1
        first
        | rw [if_pos (last_iff.mp final)]
          rfl
        | rw [if_neg (fun equal => final (last_iff.mpr equal))]
          exact next_eq
      · change _ = if before.index.val+1 = 30 then ResidualStage.Kinematic else ResidualStage.Transverse
        first
        | rw [if_pos (last_iff.mp final)]
        | rw [if_neg (fun equal => final (last_iff.mpr equal))]

      · exact assembled
      · rw [installed]
        exact ResidualPrefix.advance (kind := 1) (index := ⟨before.index.val, inside⟩) (value := value) invariant exact_value

set_option backward.isDefEq.respectTransparency false in
theorem transverse_refused (receipt : Receipt) (before after : State) (stage : before.stage = .Transverse)
    (refusal : ResidualTerminal) (called : step receipt before = ok (.Err refusal, after)) :
    after = before ∧ refusal = .ArithmeticCapacity .Transverse := by
  obtain ⟨mode, mode_call, _⟩ := spec_imp_exists (Usize.div_spec before.mode_phase (y := 2#usize) (by decide))
  obtain ⟨phase, phase_call, _⟩ := spec_imp_exists (Usize.rem_spec before.mode_phase (y := 2#usize) (by decide))
  rw [source_transverse receipt before mode phase mode_call phase_call stage, transverseCall] at called
  obtain ⟨time, _, continued⟩ := bind_success called
  obtain ⟨depth, _, continued⟩ := bind_success continued
  obtain ⟨returned, _, continued⟩ := bind_success continued
  cases returned with
  | Err capacity =>
    simp only [checked, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok] at continued
    cases continued
    exact ⟨rfl, rfl⟩
  | Ok value =>
    simp only [checked, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at continued
    obtain ⟨_, _, continued⟩ := bind_success continued
    obtain ⟨pair, _, continued⟩ := bind_success continued
    rcases pair with ⟨row, back⟩
    obtain ⟨_, _, continued⟩ := bind_success continued
    obtain ⟨index, _, continued⟩ := bind_success continued
    obtain ⟨cursor, _, continued⟩ := bind_success continued
    rcases cursor with ⟨stage, next_index⟩
    obtain ⟨batches, _, ended⟩ := bind_success continued
    cases ended

private def kinematicCall (state : State) : Result (core.result.Result Unit ResidualTerminal × State) := do
  let returned ← assembly.kinematic state.workspace.inputs state.workspace state.index
  let checked ← checked returned (.ArithmeticCapacity .Kinematic)
  let branch ← core.result.Result.Insts.CoreOpsTry.branch checked
  match branch with
  | .Continue value => do
    let updated ← Array.update state.workspace.kappa state.index value
    let index ← state.index + 1#usize
    let (stage, next_index) ←
      if index = 3#usize then ok (ResidualStage.Moments, 0#usize) else ok (ResidualStage.Kinematic, index)
    let batches ← state.completed_batches + 1#u64
    ok (.Ok (), {state with
      workspace := {state.workspace with kappa := updated}
      stage := stage, index := next_index, completed_batches := batches})
  | .Break residual => do
    let error ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame ResidualTerminal) residual
    ok (error, state)

private theorem source_kinematic (receipt : Receipt) (state : State) (stage : state.stage = .Kinematic) :
    step receipt state = kinematicCall state := by
  obtain ⟨mode, mode_call, _⟩ := spec_imp_exists (Usize.div_spec state.mode_phase (y := 2#usize) (by decide))
  obtain ⟨phase, phase_call, _⟩ := spec_imp_exists (Usize.rem_spec state.mode_phase (y := 2#usize) (by decide))
  unfold step
  rw [mode_call, bind_tc_ok, phase_call, bind_tc_ok, stage]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem kinematic_successful (receipt : Receipt) (inputs : assembly.Inputs) (visit : Fin 6) (base : Workspace)
    (before after : State) (context : ResidualPrefix.Context receipt inputs visit base)
    (same : ResidualPrefix.SameData base before.workspace)
    (stage : before.stage = .Kinematic) (inside : before.index.val < 3)
    (invariant : ResidualPrefix.Prefix receipt inputs visit base before.workspace 2 before.index.val)
    (called : step receipt before = ok (.Ok (), after)) :
    Advanced receipt inputs visit base 2 before inside after ∧
      ResidualPrefix.Prefix receipt inputs visit base after.workspace 2 (before.index.val+1) := by
  have input_eq : before.workspace.inputs = inputs := same.inputs.trans context.installed_inputs
  rw [source_kinematic receipt before stage, kinematicCall] at called
  obtain ⟨returned, assembled, continued⟩ := bind_success called
  cases returned with
  | Err capacity =>
    simp [checked, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at continued
  | Ok value =>
    have source_value := KinematicAssembly.kinematic_successful before.workspace.inputs before.workspace
      before.index (by omega) value assembled
    have current_value : rational value = ResidualPrefix.target receipt inputs visit before.workspace 2 before.index.val := by
      change (SignedArithmetic.denote value : ℚ) = (KinematicAssembly.kinematicValue inputs before.workspace before.index.val : ℚ)
      rw [input_eq] at source_value
      exact_mod_cast source_value
    have exact_value := current_value.trans (ResidualPrefix.target_sameData receipt inputs visit base before.workspace same 2 before.index.val)
    simp only [checked, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at continued
    obtain ⟨updated, updated_call, updated_value⟩ := spec_imp_exists
      (Array.update_spec before.workspace.kappa before.index value (by simpa using inside))
    subst updated
    rw [updated_call, bind_tc_ok] at continued
    obtain ⟨next, next_call, next_value⟩ := spec_imp_exists
      (Usize.add_spec (x := before.index) (y := 1#usize) (by scalar_tac))
    have next_eq : next.val = before.index.val+1 := by scalar_tac
    have last_iff : next = 3#usize ↔ before.index.val+1 = 3 := by
      constructor
      · intro equal
        have exact_value := congrArg UScalar.val equal
        change next.val = 3 at exact_value
        omega
      · intro equal
        apply UScalar.eq_of_val_eq
        change next.val = 3
        omega
    rw [next_call, bind_tc_ok] at continued
    split_ifs at continued with final
    all_goals
      simp only [bind_tc_ok] at continued
      dsimp! only at continued
      obtain ⟨batches, batches_call, ended⟩ := bind_success continued
      have batch_equation := increment_success before.completed_batches batches batches_call
      cases ended
      have installed : {before.workspace with kappa := before.workspace.kappa.set before.index value} =
          ResidualPrefix.setStored before.workspace 2 ⟨before.index.val, inside⟩ value := by
        simp only [ResidualPrefix.setStored, show ((2 : Fin 3).val) = 2 from rfl,
          dif_neg (by decide : (2 : Nat) ≠ 0), dif_neg (by decide : (2 : Nat) ≠ 1)]
        rw [word_source]
      refine ⟨⟨rfl, ?_, ?_, batch_equation.2, batch_equation.1, ⟨value, ?_, installed, exact_value⟩⟩, ?_⟩
      · change _ = if before.index.val+1 = 3 then 0 else before.index.val+1
        first
        | rw [if_pos (last_iff.mp final)]
          rfl
        | rw [if_neg (fun equal => final (last_iff.mpr equal))]
          exact next_eq
      · change _ = if before.index.val+1 = 3 then ResidualStage.Moments else ResidualStage.Kinematic
        first
        | rw [if_pos (last_iff.mp final)]
        | rw [if_neg (fun equal => final (last_iff.mpr equal))]

      · simp only [coefficientCall, timeWord, show ((2 : Fin 3).val) = 2 from rfl,
          if_neg (by decide : (2 : Nat) ≠ 0), if_neg (by decide : (2 : Nat) ≠ 1)]
        rw [word_source]
        exact assembled
      · rw [installed]
        exact ResidualPrefix.advance (kind := 2) (index := ⟨before.index.val, inside⟩) (value := value) invariant exact_value

set_option backward.isDefEq.respectTransparency false in
theorem kinematic_refused (receipt : Receipt) (before after : State) (stage : before.stage = .Kinematic)
    (refusal : ResidualTerminal) (called : step receipt before = ok (.Err refusal, after)) :
    after = before ∧ refusal = .ArithmeticCapacity .Kinematic := by
  rw [source_kinematic receipt before stage, kinematicCall] at called
  obtain ⟨returned, _, continued⟩ := bind_success called
  cases returned with
  | Err capacity =>
    simp only [checked, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok] at continued
    cases continued
    exact ⟨rfl, rfl⟩
  | Ok value =>
    simp only [checked, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at continued
    obtain ⟨_, _, continued⟩ := bind_success continued
    obtain ⟨index, _, continued⟩ := bind_success continued
    obtain ⟨cursor, _, continued⟩ := bind_success continued
    rcases cursor with ⟨stage, next_index⟩
    obtain ⟨batches, _, ended⟩ := bind_success continued
    cases ended

structure MomentSeed (state : State) : Prop where
  channel : state.channel = 0#usize
  first : state.first = 0#usize
  second : state.second = 0#usize
  zero : ∀ channel (bound : channel.val < 3),
    SignedArithmetic.denote (MomentTraversal.momentAt state.workspace.moments channel bound) = 0

theorem Frame.momentSeed {before after : State} (frame : Frame before after) (seed : MomentSeed before) :
    MomentSeed after := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (congrArg (fun state => state.channel) frame).trans seed.channel
  · exact (congrArg (fun state => state.first) frame).trans seed.first
  · exact (congrArg (fun state => state.second) frame).trans seed.second
  · intro channel bound
    have same := congrArg (fun state => state.workspace.moments) frame
    rw [same]
    exact seed.zero channel bound

theorem kinematic_complete (receipt : Receipt) (inputs : assembly.Inputs) (visit : Fin 6) (base : Workspace)
    (before after : State) (context : ResidualPrefix.Context receipt inputs visit base)
    (same : ResidualPrefix.SameData base before.workspace) (stage : before.stage = .Kinematic)
    (inside : before.index.val < 3)
    (poloidal : ResidualPrefix.Completed receipt inputs visit base before.workspace 0)
    (transverse : ResidualPrefix.Completed receipt inputs visit base before.workspace 1)
    (invariant : ResidualPrefix.Prefix receipt inputs visit base before.workspace 2 before.index.val)
    (seed : MomentSeed before) (last : before.index.val+1 = 3)
    (called : step receipt before = ok (.Ok (), after)) :
    Advanced receipt inputs visit base 2 before inside after ∧
      ResidualPrefix.Completed receipt inputs visit base after.workspace 0 ∧
      ResidualPrefix.Completed receipt inputs visit base after.workspace 1 ∧
      ResidualPrefix.Completed receipt inputs visit base after.workspace 2 ∧ MomentTraversal.MomentInvariant after := by
  obtain ⟨advanced, written⟩ := kinematic_successful receipt inputs visit base before after context same stage inside invariant called
  have next_seed := advanced.frame.momentSeed seed
  have moments : after.stage = .Moments := by
    have stage_eq := advanced.stage
    change after.stage = if before.index.val+1 = 3 then ResidualStage.Moments else ResidualStage.Kinematic at stage_eq
    simpa only [last, ↓reduceIte] using stage_eq
  refine ⟨advanced, advanced.preservesOther poloidal (by decide),
    advanced.preservesOther transverse (by decide), ?_, ?_⟩
  · change ResidualPrefix.Prefix receipt inputs visit base after.workspace 2 3
    simpa only [last] using written
  · exact MomentTraversal.initial_moments after moments next_seed.channel next_seed.first next_seed.second next_seed.zero

end
end Navier.FreeSurfaceResponseResidualSource.ResidualTraversal
