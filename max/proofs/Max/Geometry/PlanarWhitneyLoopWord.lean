import Max.Generated.PlanarWhitneyLoopWordSource
import Max.Geometry.PlanarWhitneyRemesh
import Max.Remeshing.RemeshingAnnulusLoopWord

/-!
Exact rational refinement of the captured loop-word arithmetic. The connections to
the rational word assume the supplied Cayley factors, selected rows and masses.
-/

namespace Max.PlanarWhitneyLoopWord

open Aeneas Aeneas.Std Result Matrix
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel
open MaxPlanarWhitneyLoopWordSource.whitney_remesh.observation.midpoint_word.kernel
open MaxPlanarWhitneyRemeshSource.whitney_remesh.kernel (slack_psd)
open EllipsoidCurlWordReplay EllipsoidCurlArithmetic
open RemeshingAnnulusJointObservation (Pair Gram Mass)
open RemeshingAnnulusLoopWord (cayleyCos cayleySin rowStep rowWord rowWord_snoc hiddenGram HiddenAdmits)

set_option autoImplicit false

private theorem bind_success {α β : Type} {step : Result α} {next : α → Result β} {out : β}
    (run : (step >>= next) = ok out) : ∃ a, step = ok a ∧ next a = ok out := by
  cases step with
  | ok a => exact ⟨a, rfl, run⟩
  | fail error => simp at run
  | div => simp at run

private theorem zero_valid : Valid Rational.ZERO := by norm_num [Valid, Rational.ZERO]

private theorem zero_value : value Rational.ZERO = 0 := by norm_num [value, Rational.ZERO]

/-- A successful row update evaluates both signed entries of the matrix product. -/
theorem advance_row_sound {left right diagonal fluxToWave waveToFlux nextLeft nextRight : Rational}
    (run : advance_row left right diagonal fluxToWave waveToFlux = ok (some (nextLeft, nextRight))) :
    Valid nextLeft ∧ Valid nextRight ∧
      value nextLeft = value left * value diagonal - value right * value waveToFlux ∧
      value nextRight = value left * value fluxToWave + value right * value diagonal := by
  unfold advance_row at run
  obtain ⟨_ | leftDiagonal, leftDiagonalRun, rest⟩ := bind_success run
  · cases rest
  obtain ⟨_ | waveTerm, waveRun, rest⟩ := bind_success rest
  · cases rest
  obtain ⟨_ | newLeft, leftRun, rest⟩ := bind_success rest
  · cases rest
  obtain ⟨_ | fluxTerm, fluxRun, rest⟩ := bind_success rest
  · cases rest
  obtain ⟨_ | rightDiagonal, rightDiagonalRun, rest⟩ := bind_success rest
  · cases rest
  obtain ⟨_ | newRight, rightRun, final⟩ := bind_success rest
  · cases final
  cases final
  obtain ⟨leftDiagonalValid, leftDiagonalValue⟩ := mul_sound leftDiagonalRun
  obtain ⟨waveValid, waveValue⟩ := mul_sound waveRun
  obtain ⟨leftValid, leftValue⟩ := sub_sound leftDiagonalValid waveValid leftRun
  obtain ⟨fluxValid, fluxValue⟩ := mul_sound fluxRun
  obtain ⟨rightDiagonalValid, rightDiagonalValue⟩ := mul_sound rightDiagonalRun
  obtain ⟨rightValid, rightValue⟩ := add_sound fluxValid rightDiagonalValid rightRun
  exact ⟨leftValid, rightValid,
    by rw [leftValue, leftDiagonalValue, waveValue],
    by rw [rightValue, fluxValue, rightDiagonalValue]⟩

/-- Encoded Cayley factors advance the row of the rational midpoint word. -/
theorem advance_row_decodes_step {k h : ℚ}
    {left right diagonal fluxToWave waveToFlux nextLeft nextRight : Rational}
    (cosine : value diagonal = cayleyCos k h) (sine : value waveToFlux = cayleySin k h)
    (scaledSine : value fluxToWave = k * cayleySin k h)
    (run : advance_row left right diagonal fluxToWave waveToFlux = ok (some (nextLeft, nextRight))) :
    ![value nextLeft, value nextRight] = rowStep k h ![value left, value right] := by
  obtain ⟨_, _, leftValue, rightValue⟩ := advance_row_sound run
  funext i
  fin_cases i <;> simp [rowStep, leftValue, rightValue, cosine, sine, scaledSine]

theorem advance_row_decodes_word_snoc {k h : ℚ} {hs : List ℚ} {r : Pair}
    {left right diagonal fluxToWave waveToFlux nextLeft nextRight : Rational}
    (previous : ![value left, value right] = rowWord k hs r)
    (cosine : value diagonal = cayleyCos k h) (sine : value waveToFlux = cayleySin k h)
    (scaledSine : value fluxToWave = k * cayleySin k h)
    (run : advance_row left right diagonal fluxToWave waveToFlux = ok (some (nextLeft, nextRight))) :
    ![value nextLeft, value nextRight] = rowWord k (hs ++ [h]) r := by
  rw [rowWord_snoc, ← previous]
  exact advance_row_decodes_step cosine sine scaledSine run

/-- A successful Gram update adds the three entries of a row's outer product. -/
theorem add_outer_sound {first cross second left right nextFirst nextCross nextSecond : Rational}
    (firstValid : Valid first) (crossValid : Valid cross) (secondValid : Valid second)
    (run : add_outer (first, cross, second) left right = ok (some (nextFirst, nextCross, nextSecond))) :
    Valid nextFirst ∧ Valid nextCross ∧ Valid nextSecond ∧
      value nextFirst = value first + value left ^ 2 ∧
      value nextCross = value cross + value left * value right ∧
      value nextSecond = value second + value right ^ 2 := by
  unfold add_outer at run
  obtain ⟨_ | leftSquare, leftSquareRun, rest⟩ := bind_success run
  · cases rest
  obtain ⟨_ | newFirst, firstRun, rest⟩ := bind_success rest
  · cases rest
  obtain ⟨_ | product, productRun, rest⟩ := bind_success rest
  · cases rest
  obtain ⟨_ | newCross, crossRun, rest⟩ := bind_success rest
  · cases rest
  obtain ⟨_ | rightSquare, rightSquareRun, rest⟩ := bind_success rest
  · cases rest
  obtain ⟨_ | newSecond, secondRun, final⟩ := bind_success rest
  · cases final
  cases final
  obtain ⟨leftSquareValid, leftSquareValue⟩ := mul_sound leftSquareRun
  obtain ⟨newFirstValid, firstValue⟩ := add_sound firstValid leftSquareValid firstRun
  obtain ⟨productValid, productValue⟩ := mul_sound productRun
  obtain ⟨newCrossValid, crossValue⟩ := add_sound crossValid productValid crossRun
  obtain ⟨rightSquareValid, rightSquareValue⟩ := mul_sound rightSquareRun
  obtain ⟨newSecondValid, secondValue⟩ := add_sound secondValid rightSquareValid secondRun
  exact ⟨newFirstValid, newCrossValid, newSecondValid,
    by rw [firstValue, leftSquareValue, pow_two],
    by rw [crossValue, productValue],
    by rw [secondValue, rightSquareValue, pow_two]⟩

/-- Appending a fresh selected row extends the decoded Gram sum. -/
theorem add_outer_decodes_insert {ι : Type*} [DecidableEq ι] {selected : Finset ι}
    {rows : ι → Pair} {i : ι} {first cross second left right nextFirst nextCross nextSecond : Rational}
    (fresh : i ∉ selected) (firstValid : Valid first) (crossValid : Valid cross)
    (secondValid : Valid second) (previous : (⟨value first, value cross, value second⟩ : Gram) =
      hiddenGram selected rows) (row : ![value left, value right] = rows i)
    (run : add_outer (first, cross, second) left right = ok (some (nextFirst, nextCross, nextSecond))) :
    Valid nextFirst ∧ Valid nextCross ∧ Valid nextSecond ∧
      (⟨value nextFirst, value nextCross, value nextSecond⟩ : Gram) =
        hiddenGram (insert i selected) rows := by
  obtain ⟨firstNextValid, crossNextValid, secondNextValid, firstValue, crossValue, secondValue⟩ :=
    add_outer_sound firstValid crossValid secondValid run
  have leftValue : value left = rows i 0 := congrFun row 0
  have rightValue : value right = rows i 1 := congrFun row 1
  refine ⟨firstNextValid, crossNextValid, secondNextValid, ?_⟩
  have firstSum := congrArg Gram.first previous
  have crossSum := congrArg Gram.cross previous
  have secondSum := congrArg Gram.second previous
  change value first = _ at firstSum
  change value cross = _ at crossSum
  change value second = _ at secondSum
  rw [firstValue, crossValue, secondValue, leftValue, rightValue, firstSum, crossSum, secondSum]
  simp only [hiddenGram, Finset.sum_insert fresh, add_comm]

/-- Successful slack evaluation returns the entries of the mass-weighted budget form. -/
theorem weighted_slack_sound
    {waveEnergy fluxEnergy remaining tolerance first cross second leftEntry crossEntry rightEntry :
      Rational}
    (run : weighted_slack waveEnergy fluxEnergy remaining tolerance (first, cross, second) =
      ok (some (leftEntry, crossEntry, rightEntry))) :
    Valid leftEntry ∧ Valid crossEntry ∧ Valid rightEntry ∧
      value leftEntry = value tolerance * value waveEnergy - value remaining * value first ∧
      value crossEntry = -(value remaining * value cross) ∧
      value rightEntry = value tolerance * value fluxEnergy - value remaining * value second := by
  unfold weighted_slack at run
  obtain ⟨_ | waveLimit, waveLimitRun, rest⟩ := bind_success run
  · cases rest
  obtain ⟨_ | waveCost, waveCostRun, rest⟩ := bind_success rest
  · cases rest
  obtain ⟨_ | waveSlack, waveSlackRun, rest⟩ := bind_success rest
  · cases rest
  obtain ⟨_ | crossCost, crossCostRun, rest⟩ := bind_success rest
  · cases rest
  obtain ⟨_ | crossSlack, crossSlackRun, rest⟩ := bind_success rest
  · cases rest
  obtain ⟨_ | fluxLimit, fluxLimitRun, rest⟩ := bind_success rest
  · cases rest
  obtain ⟨_ | fluxCost, fluxCostRun, rest⟩ := bind_success rest
  · cases rest
  obtain ⟨_ | fluxSlack, fluxSlackRun, final⟩ := bind_success rest
  · cases final
  cases final
  obtain ⟨waveLimitValid, waveLimitValue⟩ := mul_sound waveLimitRun
  obtain ⟨waveCostValid, waveCostValue⟩ := mul_sound waveCostRun
  obtain ⟨waveSlackValid, waveSlackValue⟩ := sub_sound waveLimitValid waveCostValid waveSlackRun
  obtain ⟨crossCostValid, crossCostValue⟩ := mul_sound crossCostRun
  obtain ⟨crossSlackValid, crossSlackValue⟩ := sub_sound zero_valid crossCostValid crossSlackRun
  obtain ⟨fluxLimitValid, fluxLimitValue⟩ := mul_sound fluxLimitRun
  obtain ⟨fluxCostValid, fluxCostValue⟩ := mul_sound fluxCostRun
  obtain ⟨fluxSlackValid, fluxSlackValue⟩ := sub_sound fluxLimitValid fluxCostValid fluxSlackRun
  exact ⟨waveSlackValid, crossSlackValid, fluxSlackValid,
    by rw [waveSlackValue, waveLimitValue, waveCostValue],
    by rw [crossSlackValue, crossCostValue, zero_value, zero_sub],
    by rw [fluxSlackValue, fluxLimitValue, fluxCostValue]⟩

/-- A returned verdict decides joint admission for the encoded hidden Gram and budget. -/
theorem weighted_slack_decides_admission (H : Mass)
    {waveEnergy fluxEnergy remaining tolerance first cross second leftEntry crossEntry rightEntry :
      Rational}
    {accepted : Bool} (waveMass : value waveEnergy = H.electric) (fluxMass : value fluxEnergy = H.magnetic)
    (slackRun : weighted_slack waveEnergy fluxEnergy remaining tolerance (first, cross, second) =
      ok (some (leftEntry, crossEntry, rightEntry)))
    (checkRun : slack_psd leftEntry crossEntry rightEntry = ok (some accepted)) :
    accepted = true ↔
      HiddenAdmits H ⟨value first, value cross, value second⟩ (value remaining) (value tolerance) := by
  obtain ⟨leftValid, _, rightValid, leftValue, crossValue, rightValue⟩ := weighted_slack_sound slackRun
  simpa only [HiddenAdmits, leftValue, crossValue, rightValue, waveMass, fluxMass] using
    PlanarWhitneyRemesh.slack_psd_decides leftValid rightValid checkRun

section OriginalHistory

open RemeshingAnnulusJointObservation (pair charge read prediction)
open RemeshingAnnulusObservationCoordinates (mass coordinates)
open RemeshingAnnulusLoopWord (History prefixRow residualRow)
open RemeshingWhitneyAnnulusMemory (loopRead)
open RemeshingWhitneyAnnulusTimeEdge (fineSquaredEnergy)
open WhitneyAnnulusObservationReplay (baseCharge visibleLoop)

/-- A successful checked form with its decoded original mass identities. -/
structure AcceptedSlack (H : Mass) where
  waveEnergy : Rational
  fluxEnergy : Rational
  remaining : Rational
  tolerance : Rational
  gramWords : Rational × Rational × Rational
  entries : Rational × Rational × Rational
  waveMass : value waveEnergy = H.electric
  fluxMass : value fluxEnergy = H.magnetic
  slackRun : weighted_slack waveEnergy fluxEnergy remaining tolerance gramWords = ok (some entries)
  psdRun : slack_psd entries.1 entries.2.1 entries.2.2 = ok (some true)

def AcceptedSlack.gram {H : Mass} (checked : AcceptedSlack H) : Gram :=
  ⟨value checked.gramWords.1, value checked.gramWords.2.1, value checked.gramWords.2.2⟩

theorem AcceptedSlack.admits {H : Mass} (checked : AcceptedSlack H) :
    HiddenAdmits H checked.gram (value checked.remaining) (value checked.tolerance) :=
  (weighted_slack_decides_admission H checked.waveMass checked.fluxMass
    checked.slackRun checked.psdRun).mp rfl

/-- The decoded accepted form bounds the actual fine prefix reads. -/
theorem original_omitted_of_replay {hs : List ℚ} (path : History hs)
    (selected : Finset (Fin (hs.length + 1))) (checked : AcceptedSlack mass) {budget : ℚ}
    (total : fineSquaredEnergy (path.fine 0) ≤ budget)
    (energyBinding : value checked.remaining = budget - baseCharge (path.fine 0))
    (gramBinding : checked.gram = hiddenGram selected (prefixRow hs)) :
    ∑ i ∈ selected, (loopRead (path.fine i) - visibleLoop (path.fine 0) (path.coarse i)) ^ 2 ≤
      value checked.tolerance := by
  have passes := checked.admits
  rw [energyBinding, gramBinding] at passes
  exact path.original_omitted selected total passes

/-- One lift and its original charge serve every declared prefix. -/
theorem original_retained_of_replay {hs : List ℚ} (path : History hs)
    (selected : Finset (Fin (hs.length + 1))) (checked : AcceptedSlack mass) (u : Pair)
    {budget : ℚ} (nonzero : 0 < pair mass u u)
    (total : fineSquaredEnergy (path.fine 0) ≤ budget)
    (energyBinding : value checked.remaining =
      budget - baseCharge (path.fine 0) - charge mass u (read u (coordinates (path.fine 0))))
    (gramBinding : checked.gram = hiddenGram selected (fun i => residualRow mass (prefixRow hs i) u)) :
    let captured := read u (coordinates (path.fine 0))
    ∑ i ∈ selected, (loopRead (path.fine i) -
      (visibleLoop (path.fine 0) (path.coarse i) + prediction mass (prefixRow hs i) u captured)) ^ 2 ≤
      value checked.tolerance := by
  have passes := checked.admits
  rw [energyBinding, gramBinding] at passes
  exact path.original_retained selected u nonzero total passes

end OriginalHistory

section Controls

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private def initialLeft : Rational := ⟨(-1)#i128, 40#i128⟩

/-- The two advances use the exact Cayley factors at durations `1` and `53/90`
    in unit-child-curl coordinates. -/
private def mixedDurationRows : Result (Option ((Rational × Rational) × (Rational × Rational))) := do
  let scaledSine : Rational := ⟨360#i128, 143#i128⟩
  let sine : Rational := ⟨53#i128, 143#i128⟩
  let first ← advance_row initialLeft Rational.ZERO ⟨(-37)#i128, 143#i128⟩ scaledSine sine
  match first with
  | none => ok none
  | some (left, right) =>
    let final ← advance_row left right ⟨37#i128, 143#i128⟩ scaledSine sine
    ok (final.map fun row => ((left, right), row))

theorem mixed_duration_rows_replay : mixedDurationRows = ok (some
    ((⟨37#i128, 5720#i128⟩, ⟨(-9)#i128, 143#i128⟩), (⟨1#i128, 40#i128⟩, Rational.ZERO))) := by
  cbv

private def mixedDurationGram : Result (Option (Rational × Rational × Rational)) := do
  let rows ← mixedDurationRows
  match rows with
  | none => ok none
  | some ((left, right), (finalLeft, finalRight)) =>
    let zero := Rational.ZERO
    let initial ← add_outer (zero, zero, zero) initialLeft zero
    match initial with
    | none => ok none
    | some initialGram =>
      let updated ← add_outer initialGram left right
      match updated with
      | none => ok none
      | some gram => add_outer gram finalLeft finalRight

theorem mixed_duration_gram_replay : mixedDurationGram = ok (some
    (⟨42267#i128, 32718400#i128⟩, ⟨(-333)#i128, 817960#i128⟩, ⟨81#i128, 20449#i128⟩)) := by
  cbv

private def mixedDurationAdmission (tolerance : Rational) : Result (Option Bool) := do
  let assembled ← mixedDurationGram
  match assembled with
  | none => ok none
  | some gram =>
    let slack ← weighted_slack ⟨53#i128, 180#i128⟩ ⟨2#i128, 1#i128⟩ ⟨1#i128, 1#i128⟩ tolerance gram
    match slack with
    | none => ok none
    | some (left, cross, right) => slack_psd left cross right

/-- With remaining energy one, the three captured Gram contributions jointly
    require more than `1/225` and fit within `1/220`. -/
theorem mixed_duration_budget_replay :
    mixedDurationAdmission ⟨1#i128, 225#i128⟩ = ok (some false) ∧
      mixedDurationAdmission ⟨1#i128, 220#i128⟩ = ok (some true) := by
  constructor <;> cbv

end Controls

end Max.PlanarWhitneyLoopWord

/-- info: 'Max.PlanarWhitneyLoopWord.advance_row_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PlanarWhitneyLoopWord.advance_row_sound

/-- info: 'Max.PlanarWhitneyLoopWord.advance_row_decodes_word_snoc' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PlanarWhitneyLoopWord.advance_row_decodes_word_snoc

/-- info: 'Max.PlanarWhitneyLoopWord.add_outer_decodes_insert' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PlanarWhitneyLoopWord.add_outer_decodes_insert

/-- info: 'Max.PlanarWhitneyLoopWord.weighted_slack_decides_admission' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PlanarWhitneyLoopWord.weighted_slack_decides_admission

/-- info: 'Max.PlanarWhitneyLoopWord.original_omitted_of_replay' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PlanarWhitneyLoopWord.original_omitted_of_replay

/-- info: 'Max.PlanarWhitneyLoopWord.original_retained_of_replay' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PlanarWhitneyLoopWord.original_retained_of_replay
