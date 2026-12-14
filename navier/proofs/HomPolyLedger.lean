import Navier.HomPolyCapture.Evidence
import Lake.Toml
import Navier.HomPolyCapture.ArithRefinement
import Navier.HomPolyCapture.ContentReductionRefinement
import Navier.HomPolyCapture.DeCasteljauRefinement
import Navier.HomPolyCapture.DualPriceRefinement
import Navier.HomPolyCapture.DyadicAddRefinement
import Navier.HomPolyCapture.ElevateRefinement
import Navier.HomPolyCapture.EnergyEnstrophyRefinement
import Navier.HomPolyCapture.I320ElevateEqualRefinement
import Navier.HomPolyCapture.LinearWronskianRefinement
import Navier.HomPolyCapture.MatrixFactorDDRefinement
import Navier.HomPolyCapture.Meaning.FourierSchur
import Navier.HomPolyCapture.Meaning.RadiiSteady
import Navier.HomPolyCapture.Meaning.SchurReturn
import Navier.HomPolyCapture.Meaning.ShearResidualFrame
import Navier.HomPolyCapture.MixedDualRefinement
import Navier.HomPolyCapture.MulDerivRefinement
import Navier.HomPolyCapture.Refinement
import Navier.HomPolyCapture.SignedBracketRefinement
import Navier.HomPolyCapture.SobolevBarrierRefinement
import Navier.HomPolyCapture.Soundness
import Navier.HomPolyCapture.StreamingAndGateRefinement
import Navier.ActiveShellKolmogorovBasinHypotheses
import Navier.BanachRadiiPolynomialAndSpaceTimeClassicalBridgeHypotheses
import Navier.BlockPropagationTransformHypotheses
import Navier.ContinuumBridgeHypotheses
import Navier.DecayingReferenceBasinHypotheses
import Navier.EnclosureHypotheses
import Navier.EquivariantGramSchurAndNonQuadraticBasinHypotheses
import Navier.FiniteOperatorDischargeAndObligationClosureHypotheses
import Navier.FluidConservationWeakStrongHypotheses
import Navier.ForcedNavierStokesDuhamelBridgeHypotheses
import Navier.FourierClassicalSynthesisHypotheses
import Navier.FourierHilbertHypotheses
import Navier.GeneralAngleWienerBilinearHypotheses
import Navier.GlobalOccupationTailAnd3DChaosFrontierHypotheses
import Navier.HilbertTailSmoothingAndTameMetricHypotheses
import Navier.HomologicalResolventBridgeHypotheses
import Navier.HybridHilbertPropagationHypotheses
import Navier.InverseBranchSymbolicDynamicsAndSuspensionEntropyHypotheses
import Navier.KolmogorovFull3DBasinAndMetricCeilingHypotheses
import Navier.KolmogorovSchurInstabilityHypotheses
import Navier.MildToClassicalBridgeHypotheses
import Navier.NsContinuationHypotheses
import Navier.ParabolicDuhamelGluingHypotheses
import Navier.PeriodicUpoEquivariantFloquetHypotheses
import Navier.PolyMatrixHypotheses
import Navier.RationalSynthesisHypotheses
import Navier.ResidualSymmetryHandoffHypotheses
import Navier.SlabContinuationBarrierHypotheses
import Navier.SourceAwareSchurReturnHypotheses
import Navier.SpaceTimeWienerAndGeneralSchurHypotheses
import Navier.SteadyBifurcationSpectralInstabilityHypotheses
import Navier.SymmetrySchurResolventHypotheses
import Navier.TrigPositivityHypotheses
import Navier.WienerRegularityMirrorHypotheses

/-!
# Hom-poly kernel ledger

Where each status-returning root of `navier_arith::hom_poly::kernel` stands between Rust and
mathematics, and which `*Hypotheses` research modules feed it. Rows come from the
`hom-poly-direct` roots in `proofs/capture.toml` whose extracted result type is
`Result HomStatus`; operations that build or transform polynomials are not rows. Discovery is scoped to the modules imported here.

Under each checker the ledger lists every theorem whose statement mentions the extracted
checker, including private and generated declarations, as `theorem #fingerprint <- premises`. The name drops its
`Navier.HomPolyCapture` or `Navier` prefix. The fingerprint is a hash of the elaborated
statement. This detects typical edits, but does not cover the bodies of referenced constants.
The premise column includes implicit proof binders. Only an equality with a successful return
counts as acceptance. A statement with no proof binders can itself describe the result.
When a conclusion carries hypotheses of its own, `branch i: ...` lists them for the `i`-th conjunct of
the conclusion, with `_` for an unnamed hypothesis. These include side conditions of universal
statements as well as obligations, so read the statement to tell them apart. A trailing
`[research: ...]` names the `*Hypotheses` modules the theorem's statement or proof reaches.

Every listed theorem is audited against `propext`, `Classical.choice` and `Quot.sound`. Any other
axiom, `sorryAx` included, fails the audit even if its expected output is updated.

Each `*Hypotheses` module imported here is then classified as

* `states`: one of its own theorems mentions a checker in its statement;
* `feeds k, ...`: a theorem stating checker `k` reaches one of its declarations;
* `island`: neither, so no checker-backed statement depends on it yet.

Reachability follows declarations, not modules: from each theorem that states a checker through
the constants its statement and proof use. It stops at declarations outside `Navier` and at
modules that do not import any research module, since nothing there can reach one.

A new `*Hypotheses` module or meaning bridge is imported here in the slice that adds it. The
guard at the end of this file is the ledger: connecting an island or discharging a premise
changes it, and the change is reviewed beside the theorem that caused it. The `HomPolyLedger`
Lake library declares `capture.toml` as an input, so a manifest change reruns the guard.
-/

open Lean Elab Command Meta

namespace HomPolyLedger

/-- The capture whose roots are rows. -/
def captureName : Name := .mkSimple "hom-poly-direct"

/-- The Rust path prefix of the rows' roots. -/
def rustPrefix : String := "crate::hom_poly::kernel::"

/-- The Lean namespace that the capture extracts `hom_poly::kernel` into. -/
def leanPrefix : Name := `NavierHomPolyCapture.hom_poly.kernel

/-- The `capture.hom-poly-direct.start_from` roots of a `capture.toml`, in manifest order and
without `rustPrefix`. Any other shape of that key is an error. -/
def manifestRoots (path : System.FilePath) : IO (Array String) := do
  let ictx := Parser.mkInputContext (← IO.FS.readFile path) path.toString
  let table ← match ← (Lake.Toml.loadToml ictx).toBaseIO with
    | .ok table => pure table
    | .error _ => throw <| IO.userError s!"{path}: not valid TOML"
  let some (.table _ captures) := table.find? `capture
    | throw <| IO.userError s!"{path}: no [capture] table"
  let some (.table _ capture) := captures.find? captureName
    | throw <| IO.userError s!"{path}: no [capture.{captureName}] table"
  let some (.array _ roots) := capture.find? `start_from
    | throw <| IO.userError s!"{path}: capture.{captureName}.start_from is not an array"
  roots.mapM fun
    | .string _ s =>
      if s.startsWith rustPrefix then pure (s.drop rustPrefix.length).toString
      else throw <| IO.userError s!"{path}: root {s} is outside {rustPrefix}"
    | _ => throw <| IO.userError s!"{path}: capture.{captureName}.start_from holds a non-string"

/-- Whether `n` is an extracted function returning `Result HomStatus`. -/
def returnsStatus (n : Name) : MetaM Bool := do
  let some ci := (← getEnv).find? n | return false
  forallTelescope ci.type fun _ body =>
    return body.isAppOfArity ``Aeneas.Std.Result 1 &&
      body.appArg!.isConstOf ``NavierHomPolyCapture.hom_poly.kernel.HomStatus

/-- A top-level `Navier.*Hypotheses` research module. -/
def isHypothesesModule : Name → Bool
  | .str (.str .anonymous "Navier") s => s.endsWith "Hypotheses"
  | _ => false

/-- The last component of a name, for display. -/
def short : Name → String
  | .str _ s => s
  | n => n.toString

/-- A declaration name for display: private names by their source name, without the
`Navier.HomPolyCapture` or `Navier` prefix. -/
def display (n : Name) : String :=
  let n := privateToUserName n
  let base := if (`Navier.HomPolyCapture).isPrefixOf n then `Navier.HomPolyCapture else `Navier
  (n.replacePrefix base .anonymous).toString

/-- An eight-digit hash of a statement, stable for a fixed toolchain. -/
def fingerprint (e : Expr) : String :=
  let hex := String.ofList (Nat.toDigits 16 (e.hash.toNat % 2 ^ 32))
  "".pushn '0' (8 - hex.length) ++ hex

/-- Sorted copy, for a deterministic ledger. -/
def sorted (a : Array Name) : Array Name :=
  a.qsort (·.toString < ·.toString)

/-- The constants a declaration mentions in its statement and its value. -/
def usedConstants (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]

/-- Modules that are, or transitively import, a research module. `moduleNames` lists every
module after its imports, so one forward pass suffices. -/
def researchDependent (env : Environment) : NameSet := Id.run do
  let mut out : NameSet := {}
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if isHypothesesModule m || env.header.moduleData[i]!.imports.any (out.contains ·.module) then
      out := out.insert m
  return out

private def recordTheorem (rows : NameSet) (out : Std.HashMap Name (Array Name))
    (ci : ConstantInfo) : Std.HashMap Name (Array Name) := Id.run do
  unless ci matches .thmInfo _ do return out
  let mut index := out
  for k in ci.type.getUsedConstants.filter rows.contains do
    index := index.alter k fun names => some ((names.getD #[]).push ci.name)
  return index

-- Lean also permits authors to use names that look like generated declarations.
private theorem proof_1 (x : Nat) : Nat.succ x = x.succ := rfl

run_cmd do
  let index := recordTheorem (NameSet.empty.insert ``Nat.succ) {} (← getConstInfo ``proof_1)
  unless index.get? ``Nat.succ == some #[``proof_1] do
    throwError "lost private theorem with an internal-looking name"

/-- Per row: every theorem declared under `Navier` whose statement mentions it, internal ones
included. The loop walks per-module constant tables rather than the whole environment because
this code runs in the interpreter. -/
def statingTheorems (env : Environment) (rows : Array Name) : Std.HashMap Name (Array Name) :=
  Id.run do
  let rowSet : NameSet := rows.foldl (·.insert ·) {}
  let mut out : Std.HashMap Name (Array Name) := {}
  for i in [:env.header.moduleNames.size] do
    unless (`Navier).isPrefixOf env.header.moduleNames[i]! do continue
    let data := env.header.moduleData[i]!
    for ci in data.constants do
      out := recordTheorem rowSet out ci
  return out

/-- Research modules reached from `root` through statements and proofs, expanding only
declarations under `Navier` in modules that depend on research. -/
def researchReached (env : Environment) (dependent : NameSet) (root : Name) : NameSet := Id.run do
  let moduleOf (n : Name) : Option Name :=
    (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
  let mut seen : NameSet := {}
  let mut found : NameSet := {}
  let mut stack := #[root]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some m := moduleOf c | continue
    unless dependent.contains m do continue
    if isHypothesesModule m then found := found.insert m
    let some ci := env.find? c | continue
    for u in usedConstants ci do
      unless seen.contains u do stack := stack.push u
  return found

/-- Use the same recognition of acceptance and proof arguments as the promoted claims. -/
def premiseText (k : Name) (type : Expr) : MetaM String :=
  forallTelescope type fun xs body => do
    let ps ← Navier.Evidence.premises xs body (some (Navier.HomPolyCapture.Evidence.outcome, k))
    let mut text := ps.summary
    for i in [:ps.branches.size] do
      let hs := ps.branches[i]!
      unless hs.isEmpty do
        text := text ++ s!" | branch {i + 1}: " ++ ", ".intercalate hs.toList
    return text

/-- Render the ledger. -/
def render : CommandElabM String := do
  let env ← getEnv
  let here := System.FilePath.mk (← getFileName)
  let roots ← manifestRoots ((here.parent.getD ".") / "capture.toml")
  let mut rows := #[]
  let mut lines : Array String := #[]
  for n in [``Navier.HomPolyCapture.Soundness.mag4Val, ``Navier.HomPolyCapture.Soundness.i256Val] do
    lines := lines.push (← liftCoreM (Navier.Evidence.definitionRow n))
  for r in roots do
    let n := leanPrefix ++ r.toName
    if !env.contains n then
      throwError "missing from the capture: {r}"
    else if ← liftTermElabM (returnsStatus n) then
      if rows.contains n then throwError "duplicate checker in manifest: {n}"
      liftCoreM (Navier.Evidence.auditAxioms n)
      rows := rows.push n
  for n in Navier.HomPolyCapture.Evidence.reviewedRoots do
    unless rows.contains n do throwError "promoted checker absent from manifest: {n}"
  let dependent := researchDependent env
  let stating := statingTheorems env rows
  let mut reached : Std.HashMap Name NameSet := {}
  let mut feeds : Std.HashMap Name NameSet := {}
  let mut states : NameSet := {}
  for k in rows do
    for n in (stating.get? k).getD #[] do
      liftCoreM (Navier.Evidence.auditAxioms n)
      let rs := researchReached env dependent n
      reached := reached.insert n rs
      for m in rs.toList do
        feeds := feeds.alter m fun
          | some s => some (s.insert k) | none => some (NameSet.empty.insert k)
      if let some m := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]! then
        if isHypothesesModule m then states := states.insert m
  lines := lines.push s!"rows {rows.size} of {roots.size} roots"
  for k in rows do
    lines := lines.push s!"  {short k}"
    for n in ((stating.get? k).getD #[]).qsort (display · < display ·) do
      let research := sorted ((reached.get? n).getD {}).toList.toArray
      let researchTag :=
        if research.isEmpty then ""
        else s!" [research: {", ".intercalate (research.toList.map short)}]"
      let ci ← getConstInfo n
      let req ← liftTermElabM (premiseText k ci.type)
      lines := lines.push s!"    {display n} #{fingerprint ci.type} <- {req}{researchTag}"
  lines := lines.push "research modules"
  for m in sorted (env.header.moduleNames.filter isHypothesesModule) do
    let status :=
      if states.contains m then "states"
      else match feeds.get? m with
        | some ks => "feeds " ++ ", ".intercalate ((sorted ks.toList.toArray).toList.map short)
        | none => "island"
    lines := lines.push s!"  {short m}: {status}"
  return "\n".intercalate lines.toList

/-- Print the ledger as one message, for `#guard_msgs`. -/
elab "#hom_poly_ledger" : command => do
  logInfo (← render)

end HomPolyLedger

/--
info: Navier.HomPolyCapture.Soundness.mag4Val #2691620201
Navier.HomPolyCapture.Soundness.i256Val #733766704
rows 23 of 31 roots
  validate_hom_poly
    Refinement.validate_hom_poly_spec #1ddec435 <- none
    Refinement.validate_hom_poly_spec.mvcgen_spec #b02358a9 <- none
  hom_controls_nonneg
    Refinement.hom_controls_nonneg_sound_end_to_end #16e3cca3 <- acceptance, hu0, hu1
    Refinement.hom_controls_nonneg_spec #0b0e3743 <- none
    Refinement.hom_controls_nonneg_spec.mvcgen_spec #a365b0dd <- none
  hom_controls_positive
    Refinement.hom_controls_positive_sound_end_to_end #4cc2edff <- acceptance, hu0, hu1
    Refinement.hom_controls_positive_spec #2db125d1 <- none
    Refinement.hom_controls_positive_spec.mvcgen_spec #3faa6caf <- none
  hom_equal
    I320ElevateEqualRefinement.hom_equal_sound_end_to_end #ca29cade <- acceptance
  check_outward_dyadic_bracket
    ArithRefinement.check_outward_dyadic_bracket_sound_end_to_end #df38cc5f <- acceptance
  check_dual_price_bound
    DualPriceRefinement.check_dual_price_bound_sound_end_to_end #c6ff8462 <- acceptance
    DualPriceRefinement.check_dual_price_bound_weak_duality_nat #687b3a82 <- acceptance, hbox, hl1
    DualPriceRefinement.check_dual_price_bound_weak_duality_rat #30960913 <- acceptance, hx_nn, hxt_nn, hbox, hl1
  check_content_reduction
    ContentReductionRefinement.check_content_reduction_sound_end_to_end #85c61922 <- acceptance | branch 6: _
  check_signed_outward_dyadic_bracket
    SignedBracketRefinement.check_signed_outward_dyadic_bracket_sound_end_to_end #e6674e6c <- acceptance
  check_relative_gap_le
    ArithRefinement.check_relative_gap_le_sound_end_to_end #89adbca5 <- acceptance
  check_radii_polynomial_contraction
    ArithRefinement.check_radii_polynomial_contraction_sound_end_to_end #371dafc1 <- acceptance
    BanachRadiiPolynomialBridge.aeneas_concrete_unforced_zero_3d_ns_uniqueness #5b3d66ce <- ht01 [research: BanachRadiiPolynomialAndSpaceTimeClassicalBridgeHypotheses, ForcedNavierStokesDuhamelBridgeHypotheses, FourierClassicalSynthesisHypotheses]
    BanachRadiiPolynomialBridge.aeneas_inward_rounding_saddle_node_falsification #93365003 <- none [research: BanachRadiiPolynomialAndSpaceTimeClassicalBridgeHypotheses]
    BanachRadiiPolynomialBridge.aeneas_radii_polynomial_to_classical_forced_3d_navier_stokes #b5a0dd04 <- acceptance, hnu, ht01, hA_inj, hY_bound, hZ1_bound, hZ2_bound [research: BanachRadiiPolynomialAndSpaceTimeClassicalBridgeHypotheses, ForcedNavierStokesDuhamelBridgeHypotheses, FourierClassicalSynthesisHypotheses]
    BanachRadiiPolynomialBridge.check_radii_polynomial_contraction_ok_of_nat #5149137b <- hr, hg, h1, h2, h3, hr2, h4, h5, h6, h7 [research: BanachRadiiPolynomialAndSpaceTimeClassicalBridgeHypotheses]
    Meaning.RadiiSteady.aeneas_radii_complete_on_safe_inputs #9a2fc690 <- hg, hpred : Navier.HomPolyCapture.Meaning.RadiiSteady.RadiiRatPredicate(Y_nonneg, Z1_nonneg, Z2_nonneg, r_pos, self_map, contraction) #620989246, h1, h2, h3, hr2, h4, h6 [research: WienerRegularityMirrorHypotheses]
    Meaning.RadiiSteady.aeneas_radii_refines_predicate #8dcd2366 <- acceptance
    Meaning.RadiiSteady.aeneas_steady_ns_meaning #03e2fc73 <- acceptance, hnu, ht01, hp : Navier.HomPolyCapture.Meaning.RadiiSteady.SteadyPremises(injective, residual, linearDefect, quadratic) #1922861294 [research: BanachRadiiPolynomialAndSpaceTimeClassicalBridgeHypotheses, ForcedNavierStokesDuhamelBridgeHypotheses, FourierClassicalSynthesisHypotheses]
    Meaning.RadiiSteady.aeneas_unconditional_nonzero_3d_ns_classical #f78fcfda <- ht01 [research: BanachRadiiPolynomialAndSpaceTimeClassicalBridgeHypotheses, ForcedNavierStokesDuhamelBridgeHypotheses, FourierClassicalSynthesisHypotheses, WienerRegularityMirrorHypotheses]
    Meaning.RadiiSteady.mirror_accepts_aeneas_refuses_at_grid_129 #be9ae6c9 <- none [research: WienerRegularityMirrorHypotheses]
  check_sobolev_barrier_substep
    SobolevBarrierRefinement.check_sobolev_barrier_substep_sound_end_to_end #2f377ceb <- acceptance | branch 7: _
  check_fraction_reduction
    ArithRefinement.check_fraction_reduction_sound_end_to_end #8242d976 <- acceptance
  check_hom_endpoint_match
    ArithRefinement.check_hom_endpoint_match_sound_end_to_end #a3a6bd82 <- acceptance
  check_energy_enstrophy_substep
    EnergyEnstrophyRefinement.check_energy_enstrophy_substep_sound_end_to_end #5abbdd56 <- acceptance
  check_mixed_dual_terminal_bound
    MixedDualRefinement.check_mixed_dual_terminal_bound_sound_end_to_end #c2ce5acf <- acceptance
  check_dwr_signed_margin
    ArithRefinement.check_dwr_signed_margin_sound_end_to_end #5fa24ec8 <- acceptance, hencl | branch 1: _ | branch 2: _
  check_hom_matrix_factor_dd
    MatrixFactorDDRefinement.check_hom_matrix_factor_dd_sound_end_to_end #47043fc7 <- none
  check_sym_matrix_factor_dd_deg0
    StreamingAndGateRefinement.aeneas_sym_matrix_factor_dd_deg0_to_spd_quadform #f3cb3678 <- acceptance | branch 3: _, _ [research: EquivariantGramSchurAndNonQuadraticBasinHypotheses]
    StreamingAndGateRefinement.check_sym_matrix_factor_dd_deg0_sound #a79f3110 <- acceptance | branch 9: _ | branch 10: _, _ | branch 11: _
  check_u512_product_lt_shifted
    Meaning.SchurReturn.shear_model_error #166a65e7 <- acceptance, hn
    StreamingAndGateRefinement.aeneas_u512_shifted_product_to_gevrey_picard_fixed_point #b72621a5 <- 2 acceptances, hone, hnu, hAU, hCA, hrho, hT, h_dom1, h_nu1_pos, h_dom2, h_nu3_pos | branch 3: _, _, _ [research: HilbertTailSmoothingAndTameMetricHypotheses]
    StreamingAndGateRefinement.check_u512_product_lt_shifted_sound #5b211e88 <- acceptance
  check_temporal_block_majorant
    StreamingAndGateRefinement.aeneas_temporal_block_majorant_to_l1_operator_bound #12dd8c11 <- acceptance, hD | branch 1: _ | branch 2: _, _, _ [research: HilbertTailSmoothingAndTameMetricHypotheses]
    StreamingAndGateRefinement.check_temporal_block_majorant_sound #52f19265 <- acceptance | branch 6: _
  check_weighted_matrix_contraction_2x2
    StreamingAndGateRefinement.aeneas_weighted_matrix_2x2_to_product_banach_fixed_point #68e72ddf <- acceptance, _ : CompleteSpace(complete) #1104353737, _ : CompleteSpace(complete) #1104353737, hL0, hL1
    StreamingAndGateRefinement.check_weighted_matrix_contraction_2x2_sound #e257ba21 <- acceptance
  check_parametric_continuation_gate
    StreamingAndGateRefinement.aeneas_parametric_continuation_gate_to_classical_3d_ns_branch #5d1b2b5b <- acceptance | branch 1: _, _ | branch 2: _, _, _ | branch 3: _, _ | branch 4: hnu, _ht01, _, _, _, _, _, _ [research: BanachRadiiPolynomialAndSpaceTimeClassicalBridgeHypotheses, ForcedNavierStokesDuhamelBridgeHypotheses, FourierClassicalSynthesisHypotheses, GlobalOccupationTailAnd3DChaosFrontierHypotheses]
    StreamingAndGateRefinement.check_parametric_continuation_gate_sound #233131b7 <- acceptance
  check_residual_energy_primitive
    Meaning.ShearResidual.check_residual_energy_primitive_sound #ea0ca87f <- acceptance
research modules
  ActiveShellKolmogorovBasinHypotheses: island
  BanachRadiiPolynomialAndSpaceTimeClassicalBridgeHypotheses: states
  BlockPropagationTransformHypotheses: island
  ContinuumBridgeHypotheses: island
  DecayingReferenceBasinHypotheses: island
  EnclosureHypotheses: island
  EquivariantGramSchurAndNonQuadraticBasinHypotheses: feeds check_sym_matrix_factor_dd_deg0
  FiniteOperatorDischargeAndObligationClosureHypotheses: island
  FluidConservationWeakStrongHypotheses: island
  ForcedNavierStokesDuhamelBridgeHypotheses: feeds check_parametric_continuation_gate, check_radii_polynomial_contraction
  FourierClassicalSynthesisHypotheses: feeds check_parametric_continuation_gate, check_radii_polynomial_contraction
  FourierHilbertHypotheses: island
  GeneralAngleWienerBilinearHypotheses: island
  GlobalOccupationTailAnd3DChaosFrontierHypotheses: feeds check_parametric_continuation_gate
  HilbertTailSmoothingAndTameMetricHypotheses: feeds check_temporal_block_majorant, check_u512_product_lt_shifted
  HomologicalResolventBridgeHypotheses: island
  HybridHilbertPropagationHypotheses: island
  InverseBranchSymbolicDynamicsAndSuspensionEntropyHypotheses: island
  KolmogorovFull3DBasinAndMetricCeilingHypotheses: island
  KolmogorovSchurInstabilityHypotheses: island
  MildToClassicalBridgeHypotheses: island
  NsContinuationHypotheses: island
  ParabolicDuhamelGluingHypotheses: island
  PeriodicUpoEquivariantFloquetHypotheses: island
  PolyMatrixHypotheses: island
  RationalSynthesisHypotheses: island
  ResidualSymmetryHandoffHypotheses: island
  SlabContinuationBarrierHypotheses: island
  SourceAwareSchurReturnHypotheses: island
  SpaceTimeWienerAndGeneralSchurHypotheses: island
  SteadyBifurcationSpectralInstabilityHypotheses: island
  SymmetrySchurResolventHypotheses: island
  TrigPositivityHypotheses: island
  WienerRegularityMirrorHypotheses: feeds check_radii_polynomial_contraction
-/
#guard_msgs (info) in
#hom_poly_ledger
