import Navier.HangingFaceFluxSource.RT0Episode.Link

/-! The native close of a fired cut: its credit, the coarsened parents and amounts, and
the round-trip defect of the closed window. -/

open Aeneas Aeneas.Std Result WP
open NavierRt0RepairSource

namespace Navier.HangingFaceFluxSource.RT0Episode

open RT0Repair (AdmitsWords netWord decodeData decodeFaces decodePatch decodeWord mismatchNumerator)
open Navier.HangingFaceFlux.RepairContract
open Navier.HangingFaceFlux.RepairContract.OldOptimum (averagedFaces aggregate_balance halfMean)
open Navier.HangingFaceFlux.RepairContract.RectangularSweep

set_option autoImplicit false

/-- Sum of the four east child amounts. -/
def childTotal (a : episode.Rt0Amounts) : ℕ :=
  a.lower_left.val + a.lower_right.val + a.upper_right.val + a.upper_left.val

/-- Whole-side east traces read from the lower or left child, as in the native close. -/
def coarseEast (p : leaf.Rt0Patch) : leaf.Rt0Faces :=
  { p.lower_left with east := p.lower_right.east, north := p.upper_left.north }

/-- The four child amounts sum exactly in a wide word. A sum beyond one amount word is
reported without truncation. -/
theorem parent_amount_spec (a : episode.Rt0Amounts) :
    episode.parent_amount a ⦃ out => match out with
      | none => U32.max < childTotal a
      | some east => east.val = childTotal a ⦄ := by
  unfold episode.parent_amount
  simp only [lift, bind_tc_ok]
  step as ⟨two, hTwo⟩
  step as ⟨three, hThree⟩
  step as ⟨four, hFour⟩
  simp only [U32.cast_U64_val_eq] at hTwo hThree hFour
  unfold childTotal
  split
  · simp only [WP.spec_ok, U32.max_eq]
    scalar_tac
  · have fits : four.val < 2 ^ 32 := by scalar_tac
    simp only [WP.spec_ok, UScalar.cast_val_eq, UScalarTy.numBits, Nat.mod_eq_of_lt fits]
    omega

/-- Every reached close carries its one-credit debit. Only success replaces the owner. -/
inductive CloseSound (event : episode.Rt0Event) :
    core.result.Result episode.Rt0Closed episode.Rt0CloseRefusal → Prop
  | exhausted (empty : event.state.work.remaining = 0#u16) :
      CloseSound event (.Err ⟨event, .WorkExhausted⟩)
  | amountRange {remaining : U16} (paid : remaining.val + 1 = event.state.work.remaining.val)
      (overflow : U32.max < childTotal event.state.cut.amounts) :
      CloseSound event (.Err ⟨⟨debited event.state remaining, event.guarded_amount⟩, .AmountRange⟩)
  | closed {remaining : U16} {east : U32}
      (paid : remaining.val + 1 = event.state.work.remaining.val)
      (sum : east.val = childTotal event.state.cut.amounts) :
      CloseSound event (.Ok ⟨event.state.repair.request.candidate.coarse,
        coarseEast event.state.repair.request.candidate, event.state.cut.amounts.coarse, east,
        event.state.cut.tick, ⟨event.state.work.limit, remaining⟩⟩)

/-- The native close returns on every event. -/
theorem close_spec (event : episode.Rt0Event) :
    episode.close_rt0_event event ⦃ result => CloseSound event result ⦄ := by
  by_cases empty : event.state.work.remaining = 0#u16
  · simp only [episode.close_rt0_event, if_pos empty, WP.spec_ok]
    exact .exhausted empty
  simp only [episode.close_rt0_event, if_neg empty]
  have enough : 0 < event.state.work.remaining.val := by scalar_tac
  step as ⟨remaining, debit⟩
  have paid : remaining.val + 1 = event.state.work.remaining.val := by omega
  step with parent_amount_spec as ⟨sum, hSum⟩
  cases sum with
  | none => exact .amountRange paid hSum
  | some east =>
    simp only [leaf.CertifiedRt0Repair.impl.request, episode.coarsen_east, bind_tc_ok, WP.spec_ok]
    exact .closed paid hSum

theorem close_sound {event : episode.Rt0Event}
    {result : core.result.Result episode.Rt0Closed episode.Rt0CloseRefusal}
    (returned : episode.close_rt0_event event = ok result) : CloseSound event result := by
  have spec := close_spec event
  simpa only [returned, WP.spec_ok] using spec

/-- Without credit the close returns the very event it received. -/
theorem close_without_credit {event : episode.Rt0Event}
    (empty : event.state.work.remaining = 0#u16) :
    episode.close_rt0_event event = ok (.Err ⟨event, .WorkExhausted⟩) := by
  simp only [episode.close_rt0_event, if_pos empty]

/-- A refused close returns the event with only its remaining work changed: unchanged
without credit, and one credit lower for a sum beyond one amount word. -/
theorem close_refused {event : episode.Rt0Event} {refusal : episode.Rt0CloseRefusal}
    (returned : episode.close_rt0_event event = ok (.Err refusal)) :
    refusal.event = ⟨debited event.state refusal.event.state.work.remaining, event.guarded_amount⟩ ∧
      (refusal.reason = .WorkExhausted ∧ refusal.event = event ∨
        refusal.reason = .AmountRange ∧
          refusal.event.state.work.remaining.val + 1 = event.state.work.remaining.val ∧
          U32.max < childTotal event.state.cut.amounts) := by
  cases close_sound returned with
  | exhausted => exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  | amountRange paid overflow => exact ⟨rfl, Or.inr ⟨rfl, paid, overflow⟩⟩

/-- The clock of a closed cut is bounded by its paid work. -/
def ClockPaid (closed : episode.Rt0Closed) : Prop :=
  closed.tick.val < closed.work.limit.val - closed.work.remaining.val

private theorem close_closed {event : episode.Rt0Event} {closed : episode.Rt0Closed}
    (returned : episode.close_rt0_event event = ok (.Ok closed)) :
    ∃ remaining : U16, ∃ east : U32, remaining.val + 1 = event.state.work.remaining.val ∧
      east.val = childTotal event.state.cut.amounts ∧
      closed = ⟨event.state.repair.request.candidate.coarse,
        coarseEast event.state.repair.request.candidate, event.state.cut.amounts.coarse, east,
        event.state.cut.tick, ⟨event.state.work.limit, remaining⟩⟩ := by
  cases close_sound returned with
  | closed paid sum => exact ⟨_, _, paid, sum, rfl⟩

/-- A successful close spends exactly one credit, keeps the clock and the limit, and
its clock is still paid. -/
theorem close_ledger {input : episode.Rt0EpisodeInput} {event : episode.Rt0Event}
    {closed : episode.Rt0Closed} (h : Released input event)
    (returned : episode.close_rt0_event event = ok (.Ok closed)) :
    closed.tick = event.state.cut.tick ∧ closed.work.limit = event.state.work.limit ∧
      closed.work.remaining.val + 1 = event.state.work.remaining.val ∧
      closed.work.limit = input.work_limit ∧ ClockPaid closed := by
  obtain ⟨remaining, east, paid, _, rfl⟩ := close_closed returned
  refine ⟨rfl, rfl, paid, h.limit, ?_⟩
  have clock := h.tickPaid
  unfold ClockPaid
  dsimp only
  omega

/-- Each whole-side word of the closed east parent is the mean of its two half-side words. -/
structure HalfTraceMeans (p : leaf.Rt0Patch) (parent : leaf.Rt0Faces) : Prop where
  west : 2 * parent.west.val = p.lower_left.west.val + p.upper_left.west.val
  east : 2 * parent.east.val = p.lower_right.east.val + p.upper_right.east.val
  south : 2 * parent.south.val = p.lower_left.south.val + p.lower_right.south.val
  north : 2 * parent.north.val = p.upper_left.north.val + p.upper_right.north.val

private theorem faces_ext {a b : leaf.Rt0Faces} (w : a.west.val = b.west.val)
    (e : a.east.val = b.east.val) (s : a.south.val = b.south.val) (n : a.north.val = b.north.val) :
    a = b := by
  cases a
  cases b
  congr <;> apply IScalar.eq_of_val_eq <;> assumption

private theorem decode_eq {x y : I32} (h : x.val = y.val) : decodeWord x = decodeWord y := by
  simp only [decodeWord, h]

/-- The mean of the four child sources is the net flux of the half-trace averages.
Every averaged parent is therefore an admitted coarse RT₀ field for that mean source.
This extends `OldOptimum.mean_parent_admits` to unequal child sources. -/
theorem averaged_parent_admitted {d : PhysicalRT0.Data} {u : PhysicalRT0.Coeff}
    (hu : PhysicalRT0.Admits d u) :
    (averagedFaces d).parent.Admitted ((averagedFaces d).data
      ((d.source (0, 0) + d.source (0, 1) + d.source (1, 0) + d.source (1, 1)) / 4)) := by
  have h := aggregate_balance hu
  constructor
  · intro c
    exact h.symm
  · intro j; rfl
  · intro j; dsimp [OldOptimum.Faces.parent, OldOptimum.Faces.data]; ring
  · intro i; rfl
  · intro i; dsimp [OldOptimum.Faces.parent, OldOptimum.Faces.data]; ring

/-- Theorem A. Closing is exact on a released cut. The parents equal the window's original
parents and the coarsening of the installed candidate. Each closed east word is the mean
of its half-trace words, the decoded east faces are `averagedFaces` of the certified child
data, and that coarse RT₀ parent is admitted for the mean of the four child sources. -/
theorem close_parents {input : episode.Rt0EpisodeInput} {event : episode.Rt0Event}
    {closed : episode.Rt0Closed} (h : Released input event)
    (returned : episode.close_rt0_event event = ok (.Ok closed)) :
    let r := event.state.repair.request
    let d := (decodeData r.data).childData
    closed.west = input.west ∧ closed.east = input.east ∧ closed.west = r.candidate.coarse ∧
      HalfTraceMeans r.candidate closed.east ∧ decodeFaces closed.east = averagedFaces d ∧
      (decodeFaces closed.east).parent.Admitted ((decodeFaces closed.east).data
        ((d.source (0, 0) + d.source (0, 1) + d.source (1, 0) + d.source (1, 1)) / 4)) := by
  intro r d
  obtain ⟨remaining, east, _, _, rfl⟩ := close_closed returned
  have a : AdmitsWords r.data r.candidate := h.admitted
  have boundary : EastBoundary input.east r.data r.candidate := h.request.eastBoundary a
  have coordinates := (RT0Repair.coordinates_iff _ _).mp a
  have coarse : (decodeData r.data).coarse = decodeFaces r.candidate.coarse :=
    (RT0BudgetGeometry.CoordinateAdmits.coarse_eq coordinates).symm
  have hw₀ := a.coarse_lower_left
  have hw₁ := a.coarse_upper_left
  have he₀ := a.lower_right_east
  have he₁ := a.upper_right_east
  have hs₀ := a.lower_left_south
  have hs₁ := a.lower_right_south
  have hn₀ := a.upper_left_north
  have hn₁ := a.upper_right_north
  obtain ⟨bw, be₀, be₁, bs₀, bs₁, bn₀, bn₁⟩ := boundary
  have means : HalfTraceMeans r.candidate (coarseEast r.candidate) := by
    constructor <;> dsimp only [coarseEast] <;> omega
  have averaged : decodeFaces (coarseEast r.candidate) = averagedFaces d := by
    ext
    · change decodeWord r.candidate.lower_left.west =
        ((decodeData r.data).coarse.east + (decodeData r.data).coarse.east) / 2
      rw [coarse, decode_eq hw₀.symm]
      simp only [decodeFaces]
      ring
    · change decodeWord r.candidate.lower_right.east =
        (decodeWord r.data.lower_right_east + decodeWord r.data.upper_right_east) / 2
      rw [decode_eq he₀, decode_eq (be₁.trans be₀.symm)]
      ring
    · change decodeWord r.candidate.lower_left.south =
        (decodeWord r.data.lower_left_south + decodeWord r.data.lower_right_south) / 2
      rw [decode_eq hs₀, decode_eq (bs₁.trans bs₀.symm)]
      ring
    · change decodeWord r.candidate.upper_left.north =
        (decodeWord r.data.upper_left_north + decodeWord r.data.upper_right_north) / 2
      rw [decode_eq hn₀, decode_eq (bn₁.trans bn₀.symm)]
      ring
  refine ⟨h.request.coarse a, ?_, rfl, means, averaged, ?_⟩
  · change coarseEast r.candidate = input.east
    apply faces_ext <;> dsimp only [coarseEast] <;> omega
  · rw [averaged]
    exact averaged_parent_admitted coordinates.coeff_admits

/-- Theorem B. The two closed amounts hold the whole inventory at fire, which is the
window's original inventory including its released stock. -/
theorem close_conserves {input : episode.Rt0EpisodeInput} {event : episode.Rt0Event}
    {closed : episode.Rt0Closed} (h : Released input event)
    (returned : episode.close_rt0_event event = ok (.Ok closed)) :
    closed.west_amount.val + closed.east_amount.val = inventory event.state.cut ∧
      closed.west_amount.val + closed.east_amount.val = originalInventory input := by
  obtain ⟨remaining, east, _, sum, rfl⟩ := close_closed returned
  have total : event.state.cut.amounts.coarse.val + east.val = inventory event.state.cut := by
    unfold inventory cellTotal
    rw [sum, h.empty]
    unfold childTotal
    have hz : (0#u32 : U32).val = 0 := rfl
    omega
  exact ⟨total, total.trans h.conserved⟩

/-- Theorem F. The closed parents prolong to exactly the window's repair target. The squared
physical mismatch between the installed field and the prolonged coarsening is therefore the
certificate's numerator divided by `RT0Repair.squaredDenominator`, the value of
`RT0_SQUARED_MISMATCH_DENOMINATOR`. The closing defect was measured and budgeted at opening. -/
theorem close_round_trip {input : episode.Rt0EpisodeInput} {event : episode.Rt0Event}
    {closed : episode.Rt0Closed} (h : Released input event)
    (returned : episode.close_rt0_event event = ok (.Ok closed)) :
    let r := event.state.repair.request
    episode.prolong_flux closed.west closed.east = ok (some r.target) ∧
      (event.state.repair.squared_mismatch_numerator.val : ℤ) = mismatchNumerator r.target r.candidate ∧
      (event.state.repair.squared_mismatch_numerator.val : ℝ) / RT0Repair.squaredDenominator =
        ‖RT0Repair.patchField r.target - RT0Repair.patchField r.candidate‖ ^ 2 ∧
      RT0Repair.MeetsBudget r := by
  intro r
  obtain ⟨west, east, _⟩ := close_parents h returned
  have exact := RT0Repair.verify_spec r
  have physical := RT0Repair.verify_physical_spec r
  rw [h.checked, WP.spec_ok] at exact physical
  obtain ⟨_, numerator, _⟩ := exact
  obtain ⟨_, _, _, mismatch, budget⟩ := physical
  rw [west, east]
  exact ⟨h.request.prolonged, numerator, mismatch, budget⟩

end Navier.HangingFaceFluxSource.RT0Episode
