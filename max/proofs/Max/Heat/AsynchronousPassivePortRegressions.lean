import Max.Heat.AsynchronousPassivePort
import Mathlib.Tactic.NormNum

/-! # Exact controls for asynchronous port accounting -/

namespace Max.AsynchronousPassivePort.Regressions

set_option autoImplicit false

section Nonnested

-- A passive zero-flow reflector at each port. The nonzero waveform is prehistory.
private def projection : Config Unit where
  impedance := 1
  impedance_pos := by decide +kernel
  delay := 4 / 3
  delay_nonneg := by decide +kernel
  horizon := 1
  energy := fun _ _ => 0
  localStep := fun _ r => r.input = r.output ∧ r.externalWork = 0 ∧ r.loss = 0

private def l₀ : Cell := ⟨0, 1 / 3, by decide +kernel⟩
private def l₁ : Cell := ⟨1 / 3, 1, by decide +kernel⟩
private def r₀ : Cell := ⟨0, 2 / 3, by decide +kernel⟩
private def r₁ : Cell := ⟨2 / 3, 1, by decide +kernel⟩

private def behind (time : ℚ) : ℚ := time - projection.delay

private theorem behind_zero : behind 0 = -projection.delay := by
  simp [behind]

private def historyPositive : Fragment := ⟨⟨behind 0, behind (1 / 3), by decide +kernel⟩, 1, 0⟩
private def historyNegative : Fragment := ⟨⟨behind (1 / 3), behind 1, by decide +kernel⟩, -1, 0⟩
private def historyNegativeEarly : Fragment :=
  ⟨⟨behind (1 / 3), behind (2 / 3), by decide +kernel⟩, -1, 0⟩
private def historyNegativeLate : Fragment := ⟨⟨behind (2 / 3), behind 1, by decide +kernel⟩, -1, 0⟩
private def historyLeftTail : Fragment := ⟨⟨behind 1, 0, by decide +kernel⟩, 0, 0⟩
private def historyRight : Fragment := ⟨⟨behind 0, 0, by decide +kernel⟩, 0, 0⟩
private def historyRightFirst : Fragment := ⟨⟨behind 0, behind (1 / 3), by decide +kernel⟩, 0, 0⟩
private def historyRightRest : Fragment := ⟨⟨behind (1 / 3), 0, by decide +kernel⟩, 0, 0⟩
private def historyRightSecond : Fragment := ⟨⟨behind (1 / 3), behind 1, by decide +kernel⟩, 0, 0⟩

private def history : Side → List Fragment
  | .left => [historyPositive, historyNegative, historyLeftTail]
  | .right => [historyRight]

private theorem history_admitted : InitialAdmission projection (fun _ => ()) history := by
  refine ⟨?_, ?_, fun _ => le_rfl⟩
  · intro side
    cases side with
    | left =>
        rw [← behind_zero]
        exact .cons historyPositive (.cons historyNegative (.cons historyLeftTail (.nil 0)))
    | right =>
        rw [← behind_zero]
        exact Tiles.single historyRight
  · intro side f hf
    cases side with
    | left =>
        simp only [history, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with (rfl | rfl | rfl) <;> exact le_rfl
    | right =>
        simp only [history, List.mem_singleton] at hf
        subst f
        exact le_rfl

private def assemble (side : Side) (cell : Cell) (pieces : List Fragment := []) : Assembly :=
  ⟨side, cell, pieces⟩

private def leftFirstAssembly := assemble .left l₀ [historyRightFirst]
private def leftSecondAssembly := assemble .left l₁ [historyRightSecond]
private def rightFirstAssembly := assemble .right r₀ [historyPositive, historyNegativeEarly]
private def rightSecondAssembly := assemble .right r₁ [historyNegativeLate]

private def reflector (cell : Cell) (input : ℚ) : Receipt Unit := ⟨cell, (), (), input, input, 0, 0⟩

private theorem reflector_checked (side : Side) (a : Assembly) (input : ℚ)
    (frozen : a.reservation.input = input) :
    (reflector a.cell input).Checked projection side () a.reservation := by
  refine ⟨rfl, rfl, frozen.symm, ⟨rfl, rfl, rfl⟩, le_rfl, le_rfl, ?_⟩
  simp [reflector, projection, Receipt.packet, Fragment.credit, Fragment.duration]

private def initial := State.initial projection (fun _ => ()) history

private def leftFirstFrozen : State Unit :=
  ((initial.beginOpen .left l₀).deliver (assemble .left l₀) historyRightFirst [historyRightRest]).freeze
    projection.impedance leftFirstAssembly

private def rightFirstOpen := leftFirstFrozen.beginOpen .right r₀

private def rightFirstClaimed := rightFirstOpen.deliver (assemble .right r₀) historyPositive
  [historyNegative, historyLeftTail]

private def rightFirstFull := rightFirstClaimed.deliver (assemble .right r₀ [historyPositive])
  historyNegativeEarly [historyNegativeLate, historyLeftTail]

private def rightFirstFrozen := rightFirstFull.freeze projection.impedance rightFirstAssembly

private def leftFirstClosed := rightFirstFrozen.close .left (reflector l₀ 0)

private def leftSecondFrozen :=
  ((leftFirstClosed.beginOpen .left l₁).deliver (assemble .left l₁) historyRightSecond [historyLeftTail]).freeze
    projection.impedance leftSecondAssembly

private def rightFirstClosed := leftSecondFrozen.close .right (reflector r₀ 0)

private def rightSecondFrozen :=
  ((rightFirstClosed.beginOpen .right r₁).deliver (assemble .right r₁) historyNegativeLate
    [historyLeftTail, (reflector l₀ 0).packet]).freeze projection.impedance rightSecondAssembly

private def finalCloses := (rightSecondFrozen.close .left (reflector l₁ 0)).close .right (reflector r₁ (-1))

private def beforeTerminal : List (Event Unit) :=
  [ .beginOpen .left l₀, .deliver .right historyRight historyRightFirst, .freeze .left,
    .beginOpen .right r₀, .deliver .left historyPositive historyPositive,
    .rejectStale .left historyPositive.cell, .deliver .left historyNegative historyNegativeEarly,
    .freeze .right, .close .left (reflector l₀ 0), .beginOpen .left l₁,
    .deliver .right historyRightRest historyRightSecond, .freeze .left, .close .right (reflector r₀ 0),
    .beginOpen .right r₁, .deliver .left historyNegativeLate historyNegativeLate, .freeze .right,
    .close .left (reflector l₁ 0), .close .right (reflector r₁ (-1)) ]

private theorem projection_run : Run projection initial (beforeTerminal ++ [.terminal])
    (finalCloses.terminate projection.horizon) := by
  unfold beforeTerminal
  refine .cons (Step.beginOpen .left l₀ ⟨rfl, .inr ⟨rfl, by decide +kernel⟩⟩
    rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)) ?_
  refine .cons (Step.deliver (assemble .left l₀) historyRight historyRightFirst [historyRightRest] []
    rfl rfl rfl (by decide +kernel) (by decide +kernel)
    (.split _ (behind (1 / 3)) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) ?_
  refine .cons (Step.freeze leftFirstAssembly rfl rfl rfl (Tiles.single historyRightFirst) rfl) ?_
  refine .cons (Step.beginOpen .right r₀ ⟨rfl, .inr ⟨rfl, by decide +kernel⟩⟩
    rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)) ?_
  refine .cons (Step.deliver (assemble .right r₀) historyPositive historyPositive []
    [historyNegative, historyLeftTail] rfl rfl rfl (by decide +kernel) (by decide +kernel) (.whole _) (by decide +kernel)) ?_
  refine .cons (Step.rejectStale .left historyPositive.cell rfl (by decide +kernel)) ?_
  refine .cons (Step.deliver (assemble .right r₀ [historyPositive]) historyNegative historyNegativeEarly
    [historyNegativeLate] [historyLeftTail] rfl rfl rfl rfl (by decide +kernel)
    (.split _ (behind (2 / 3)) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) ?_
  refine .cons (Step.freeze rightFirstAssembly rfl rfl rfl
    (.cons historyPositive (Tiles.single historyNegativeEarly)) rfl) ?_
  refine .cons (Step.close .left (reflector l₀ 0) leftFirstAssembly.reservation
    ⟨rfl, .inl (by decide +kernel)⟩ rfl rfl rfl (reflector_checked .left _ _ (by decide +kernel))) ?_
  refine .cons (Step.beginOpen .left l₁ ⟨rfl, Stamp.close_before_open _ _ _⟩
    rfl rfl rfl (by decide +kernel) rfl (by decide +kernel)) ?_
  refine .cons (Step.deliver (assemble .left l₁) historyRightRest historyRightSecond [historyLeftTail] []
    rfl rfl rfl rfl (by decide +kernel) (.split _ (behind 1) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) ?_
  refine .cons (Step.freeze leftSecondAssembly rfl rfl rfl (Tiles.single historyRightSecond) rfl) ?_
  refine .cons (Step.close .right (reflector r₀ 0) rightFirstAssembly.reservation
    ⟨rfl, .inl (by decide +kernel)⟩ rfl rfl rfl (reflector_checked .right _ _ (by decide +kernel))) ?_
  refine .cons (Step.beginOpen .right r₁ ⟨rfl, Stamp.close_before_open _ _ _⟩
    rfl rfl rfl (by decide +kernel) rfl (by decide +kernel)) ?_
  refine .cons (Step.deliver (assemble .right r₁) historyNegativeLate historyNegativeLate []
    [historyLeftTail, (reflector l₀ 0).packet] rfl rfl rfl rfl (by decide +kernel) (.whole _) (by decide +kernel)) ?_
  refine .cons (Step.freeze rightSecondAssembly rfl rfl rfl (Tiles.single historyNegativeLate) rfl) ?_
  refine .cons (Step.close .left (reflector l₁ 0) leftSecondAssembly.reservation
    ⟨rfl, .inl (by decide +kernel)⟩ rfl rfl rfl (reflector_checked .left _ _ (by decide +kernel))) ?_
  refine .cons (Step.close .right (reflector r₁ (-1)) rightSecondAssembly.reservation
    ⟨rfl, .inr ⟨rfl, by decide +kernel⟩⟩ rfl rfl rfl (reflector_checked .right _ _ (by decide +kernel))) ?_
  exact .cons (Step.terminal ⟨rfl, .inr ⟨rfl, by decide +kernel⟩⟩ rfl
    (fun side => by cases side <;> rfl) (fun side => by cases side <;> rfl)) (.nil _)

/-- Nonnested splits at `1/3` and `2/3` preserve the signed integral and lose `2/3` of credit.
The second reflected wave remains a signed terminal asset. -/
theorem nonnested_signed_projection :
    Complete projection (fun _ => ()) history (beforeTerminal ++ [.terminal]) ∧
    rightFirstAssembly.reservation.input = 0 ∧ rightSecondAssembly.reservation.input = -1 ∧
    signedMoment Fragment.duration Fragment.wave [historyPositive, historyNegative] = -(1 / 3) ∧
    r₀.length * rightFirstAssembly.reservation.input + r₁.length * rightSecondAssembly.reservation.input =
      -(1 / 3) ∧
    (rightFirstOpen).interfaceLoss = 0 ∧ rightFirstFrozen.interfaceLoss = 2 / 3 ∧
    (finalCloses.terminate projection.horizon).ownedCredit projection.impedance = 1 / 3 ∧
    (finalCloses.terminate projection.horizon).accountedEnergy projection = 1 := by
  refine ⟨⟨history_admitted, _, projection_run, rfl⟩, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  obtain ⟨_, _, rest, _, _, balance⟩ := Run.every_prefix history_admitted
    (pre := beforeTerminal ++ [.terminal]) (suffix := [])
    (by simpa only [List.append_nil, initial] using projection_run)
  cases rest
  exact balance.trans (by decide +kernel)

/-- The consumed parent and an overlapping prefix both start behind the live cursor. -/
theorem spent_or_overlapping_claim_invalid (t : State Unit) :
    ¬ Step projection rightFirstClaimed (.deliver .left historyPositive historyPositive) t ∧
    ¬ Step projection rightFirstFull (.deliver .left historyNegative historyNegativeEarly) t := by
  exact ⟨Step.no_stale_delivery (by decide +kernel), Step.no_stale_delivery (by decide +kernel)⟩

/-- Freezing between the two fragment deliveries cannot reserve the whole cell. -/
theorem incomplete_assembly_invalid (side : Side) (t : State Unit) :
    ¬ Step projection rightFirstClaimed (.freeze side) t := by
  intro invalid
  cases invalid with
  | freeze a _ active _ _ complete =>
      have stored : rightFirstClaimed.assembly = some (assemble .right r₀ [historyPositive]) := rfl
      have same := Option.some.inj (active.symm.trans stored)
      have missing : (rightFirstClaimed.channel .left).cursor ≠ r₀.stop - projection.delay :=
        by decide +kernel
      rw [same] at complete
      exact missing complete

/-- Equal squared credit does not allow the component receipt to change the frozen sign. -/
theorem changed_input_sign_invalid (t : State Unit) :
    ¬ Step projection (rightSecondFrozen.close .left (reflector l₁ 0))
      (.close .right (reflector r₁ 1)) t := by
  intro invalid
  cases invalid with
  | close _ _ reserved _ _ active _ checked =>
      have stored : (rightSecondFrozen.close .left (reflector l₁ 0)).reserved .right =
          some rightSecondAssembly.reservation := rfl
      have same := Option.some.inj (active.symm.trans stored)
      have signed := checked.sameInput
      rw [same] at signed
      have hne : (reflector r₁ 1).input ≠ rightSecondAssembly.reservation.input := by decide +kernel
      exact hne signed

/-- The same physical closes do not omit the required terminal observation. -/
theorem terminal_record_required : ¬ Complete projection (fun _ => ()) history beforeTerminal := by
  intro accepted
  obtain ⟨pre, hp⟩ := accepted.ends_in_terminal
  have mem : Event.terminal ∈ beforeTerminal := hp.symm ▸ List.mem_append_right _ (by simp)
  simp [beforeTerminal] at mem

end Nonnested

section InitialAdmission

private def zeroHorizon : Config Unit :=
  { projection with delay := 1, delay_nonneg := by decide +kernel, horizon := 0 }

private def emptyHistory : Side → List Fragment := fun _ => []

private def emptyStart := State.initial zeroHorizon (fun _ => ()) emptyHistory

/-- A local terminal step seals the empty ledger. Completion requires the whole declared
prehistory at horizon zero. -/
theorem missing_initial_history_invalid :
    Run zeroHorizon emptyStart [.terminal] (emptyStart.terminate zeroHorizon.horizon) ∧
    ¬ Complete zeroHorizon (fun _ => ()) emptyHistory [.terminal] := by
  refine ⟨.cons (Step.terminal ⟨rfl, .inr ⟨rfl, by decide⟩⟩ rfl (fun _ => rfl) (fun _ => rfl))
    (.nil _), ?_⟩
  intro accepted
  have length := (accepted.1.history_support .left).duration_eq
  change (0 : ℚ) = 0 - (-1) at length
  norm_num at length

end InitialAdmission

section TiedPublication

private def tiedConfig : Config Unit :=
  { projection with delay := 1, delay_nonneg := by decide +kernel, horizon := 2 }

private def tiedFirst : Cell := ⟨0, 1, by decide⟩

private def tiedSecond : Cell := ⟨1, 2, by decide⟩

private def tiedHistoryPacket (source : Side) : Fragment :=
  ⟨⟨-tiedConfig.delay, 0, by decide +kernel⟩, (if source = .right then -1 else 0), 0⟩

private def tiedHistory (side : Side) : List Fragment := [tiedHistoryPacket side]

private theorem tied_history_admitted : InitialAdmission tiedConfig (fun _ => ()) tiedHistory := by
  refine ⟨fun side => Tiles.single (tiedHistoryPacket side), ?_, fun _ => le_rfl⟩
  intro side packet hp
  simp only [tiedHistory, List.mem_singleton] at hp
  subst packet
  exact le_rfl

private theorem tied_first_cover (side : Side) :
    Tiles (tiedFirst.start - tiedConfig.delay) [tiedHistoryPacket side]
      (tiedFirst.stop - tiedConfig.delay) := by
  rw [show tiedFirst.start - tiedConfig.delay = -tiedConfig.delay by decide +kernel,
    show tiedFirst.stop - tiedConfig.delay = 0 by decide +kernel]
  exact Tiles.single (tiedHistoryPacket side)

private def tiedInitial := State.initial tiedConfig (fun _ => ()) tiedHistory

private def firstTiedAssembly (side : Side) : Assembly :=
  assemble side tiedFirst [tiedHistoryPacket side.other]

private def beforeTiedClose : State Unit :=
  let left := ((tiedInitial.beginOpen .left tiedFirst).deliver (assemble .left tiedFirst)
    (tiedHistoryPacket .right) []).freeze tiedConfig.impedance (firstTiedAssembly .left)
  ((left.beginOpen .right tiedFirst).deliver (assemble .right tiedFirst)
    (tiedHistoryPacket .left) []).freeze tiedConfig.impedance (firstTiedAssembly .right)

private def tiedLeftReceipt := reflector tiedFirst (-1)

private def tiedRightReceipt := reflector tiedFirst 0

private theorem tied_reflector_checked (side : Side) (input : ℚ)
    (frozen : (firstTiedAssembly side).reservation.input = input) :
    (reflector tiedFirst input).Checked tiedConfig side () (firstTiedAssembly side).reservation := by
  refine ⟨rfl, rfl, frozen.symm, ⟨rfl, rfl, rfl⟩, le_rfl, le_rfl, ?_⟩
  simp [reflector, tiedConfig, projection, Receipt.packet, Fragment.credit, Fragment.duration]

private def tiedReceived := assemble .right tiedSecond [tiedLeftReceipt.packet]

private theorem tied_second_cover :
    Tiles (tiedSecond.start - tiedConfig.delay) [tiedLeftReceipt.packet]
      (tiedSecond.stop - tiedConfig.delay) := by
  rw [show tiedSecond.start - tiedConfig.delay = tiedLeftReceipt.packet.cell.start by decide +kernel,
    show tiedSecond.stop - tiedConfig.delay = tiedLeftReceipt.packet.cell.stop by decide +kernel]
  exact Tiles.single tiedLeftReceipt.packet

private def bothTiedClosed := (beforeTiedClose.close .left tiedLeftReceipt).close .right tiedRightReceipt

private def tiedFrozen : State Unit :=
  ((bothTiedClosed.beginOpen .right tiedSecond).deliver (assemble .right tiedSecond)
    tiedLeftReceipt.packet []).freeze tiedConfig.impedance tiedReceived

private def tiedEvents : List (Event Unit) :=
  [ .beginOpen .left tiedFirst, .deliver .right (tiedHistoryPacket .right) (tiedHistoryPacket .right),
    .freeze .left, .beginOpen .right tiedFirst,
    .deliver .left (tiedHistoryPacket .left) (tiedHistoryPacket .left), .freeze .right,
    .close .left tiedLeftReceipt, .close .right tiedRightReceipt, .beginOpen .right tiedSecond,
    .deliver .left tiedLeftReceipt.packet tiedLeftReceipt.packet, .freeze .right ]

private theorem tied_run : Run tiedConfig tiedInitial tiedEvents tiedFrozen := by
  unfold tiedEvents
  refine .cons (Step.beginOpen .left tiedFirst ⟨rfl, .inr ⟨rfl, by decide⟩⟩
    rfl rfl rfl (by decide) (by decide +kernel) (by decide +kernel)) ?_
  refine .cons (Step.deliver (assemble .left tiedFirst) (tiedHistoryPacket .right) (tiedHistoryPacket .right)
    [] [] rfl rfl rfl rfl (by decide) (.whole _) (by decide +kernel)) ?_
  refine .cons (Step.freeze (firstTiedAssembly .left) rfl rfl rfl (tied_first_cover .right)
    (by decide +kernel)) ?_
  refine .cons (Step.beginOpen .right tiedFirst ⟨rfl, .inr ⟨rfl, by decide⟩⟩
    rfl rfl rfl (by decide) (by decide +kernel) (by decide +kernel)) ?_
  refine .cons (Step.deliver (assemble .right tiedFirst) (tiedHistoryPacket .left) (tiedHistoryPacket .left)
    [] [] rfl rfl rfl rfl (by decide) (.whole _) (by decide +kernel)) ?_
  refine .cons (Step.freeze (firstTiedAssembly .right) rfl rfl rfl (tied_first_cover .left)
    (by decide +kernel)) ?_
  refine .cons (Step.close .left tiedLeftReceipt (firstTiedAssembly .left).reservation
    ⟨rfl, .inl (by decide)⟩ rfl rfl rfl (tied_reflector_checked .left _ (by decide +kernel))) ?_
  refine .cons (Step.close .right tiedRightReceipt (firstTiedAssembly .right).reservation
    ⟨rfl, .inr ⟨rfl, by decide⟩⟩ rfl rfl rfl (tied_reflector_checked .right _ (by decide +kernel))) ?_
  refine .cons (Step.beginOpen .right tiedSecond ⟨rfl, Stamp.close_before_open _ _ _⟩
    rfl rfl rfl (by decide) (by decide +kernel) (by decide +kernel)) ?_
  refine .cons (Step.deliver (assemble .right tiedSecond) tiedLeftReceipt.packet tiedLeftReceipt.packet
    [] [] rfl rfl rfl rfl (by decide) (.whole _) (by decide +kernel)) ?_
  exact .cons (Step.freeze tiedReceived rfl rfl rfl tied_second_cover (by decide +kernel)) (.nil _)

/-- The time-one close publishes a signed packet that the right port takes from the FIFO
and freezes at its time-one open. -/
theorem tied_close_publishes_for_open :
    InitialAdmission tiedConfig (fun _ => ()) tiedHistory ∧ Run tiedConfig tiedInitial tiedEvents tiedFrozen ∧
    tiedLeftReceipt.packet.published = tiedSecond.start ∧
    (tiedFrozen.reserved .right).map Reservation.input = some (-1) ∧
    (tiedFrozen.channel .left).queue = [] := by
  exact ⟨tied_history_admitted, tied_run, rfl, by decide +kernel, rfl⟩

/-- Closing only the right port leaves the left publication frontier short of its receive. -/
theorem tied_open_requires_left_publication (t : State Unit) :
    ¬ Step tiedConfig (beforeTiedClose.close .right tiedRightReceipt) (.beginOpen .right tiedSecond) t := by
  intro step
  cases step with
  | beginOpen _ _ _ _ _ _ _ _ frontier =>
      change (2 : ℚ) - 1 ≤ 0 at frontier
      norm_num at frontier

end TiedPublication

section Mortar

private def midpoint (before after : ℚ) : ℚ := (before + after) / 2

private def oscillatorEnergy (x : ℚ × ℚ) : ℚ := (x.1 ^ 2 + x.2 ^ 2) / 2

private def effort (r : Receipt (ℚ × ℚ)) : ℚ := r.input + r.output

private def flow (r : Receipt (ℚ × ℚ)) : ℚ := r.input - r.output

private def portWork (r : Receipt (ℚ × ℚ)) : ℚ := r.cell.length * effort r * flow r

/-- Fixed oscillator with unit mass, inward flow, and unit wave impedance. -/
private structure OscillatorStep (r : Receipt (ℚ × ℚ)) : Prop where
  effort_eq : effort r = midpoint r.before.1 r.after.1
  q_eq : r.after.1 - r.before.1 = r.cell.length * (midpoint r.before.2 r.after.2 + flow r)
  p_eq : r.after.2 - r.before.2 = -(r.cell.length * effort r)
  noSource : r.externalWork = 0
  noLoss : r.loss = 0

private theorem OscillatorStep.energy_eq {r : Receipt (ℚ × ℚ)} (step : OscillatorStep r) :
    oscillatorEnergy r.after - oscillatorEnergy r.before = portWork r := by
  calc
    _ = midpoint r.before.1 r.after.1 * (r.after.1 - r.before.1) +
        midpoint r.before.2 r.after.2 * (r.after.2 - r.before.2) := by
      unfold midpoint oscillatorEnergy
      ring
    _ = _ := by
      rw [← step.effort_eq, step.q_eq, step.p_eq]
      unfold portWork
      ring

private def mortarLeftFirst : Receipt (ℚ × ℚ) :=
  ⟨l₀, (-44 / 27, 83 / 18), (-10 / 27, 89 / 18), -1, 0, 0, 0⟩

private def mortarLeftSecond : Receipt (ℚ × ℚ) :=
  ⟨l₁, (-10 / 27, 89 / 18), (64 / 27, 77 / 18), 1 / 4, 3 / 4, 0, 0⟩

private def mortarRightFirst : Receipt (ℚ × ℚ) :=
  ⟨r₀, (-43 / 54, 25 / 18), (43 / 54, 25 / 18), 1 / 2, -1 / 2, 0, 0⟩

private def mortarRightSecond : Receipt (ℚ × ℚ) :=
  ⟨r₁, (43 / 54, 25 / 18), (65 / 54, 19 / 18), 1 / 2, 1 / 2, 0, 0⟩

private theorem mortar_steps :
    OscillatorStep mortarLeftFirst ∧ OscillatorStep mortarLeftSecond ∧
      OscillatorStep mortarRightFirst ∧ OscillatorStep mortarRightSecond := by
  refine ⟨⟨?_, ?_, ?_, rfl, rfl⟩, ⟨?_, ?_, ?_, rfl, rfl⟩,
    ⟨?_, ?_, ?_, rfl, rfl⟩, ⟨?_, ?_, ?_, rfl, rfl⟩⟩ <;>
    norm_num [mortarLeftFirst, mortarLeftSecond, mortarRightFirst, mortarRightSecond,
      midpoint, effort, flow, Cell.length, l₀, l₁, r₀, r₁]

private theorem mortar_transfer :
    effort mortarRightFirst = (effort mortarLeftFirst + effort mortarLeftSecond) / 2 ∧
    effort mortarRightSecond = effort mortarLeftSecond ∧
    flow mortarLeftFirst = -flow mortarRightFirst ∧
    flow mortarLeftSecond = -(flow mortarRightFirst + flow mortarRightSecond) / 2 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def mortarInitial : ℚ :=
  oscillatorEnergy mortarLeftFirst.before + oscillatorEnergy mortarRightFirst.before

private def mortarFirstPrefix : ℚ :=
  oscillatorEnergy mortarLeftFirst.after + oscillatorEnergy mortarRightFirst.before

private def mortarFinal : ℚ :=
  oscillatorEnergy mortarLeftSecond.after + oscillatorEnergy mortarRightSecond.after

/-- For the overlapping grids split at `1/3` and `2/3`, duration-adjoint transfer gives
zero signed work on the slab. -/
theorem mortar_adjoint_work (e₀ e₁ f₀ f₁ : ℚ) :
    (1 / 3) * e₀ * (-f₀) + (2 / 3) * e₁ * (-(f₀ + f₁) / 2) +
      (2 / 3) * ((e₀ + e₁) / 2) * f₀ + (1 / 3) * e₁ * f₁ = 0 := by
  ring

/-- Four steps of two fixed passive midpoint oscillators realize the adjoint mortar.
The first completed prefix has a strictly positive energy deficit despite zero slab work. -/
theorem mortar_passive_prefix_deficit :
    OscillatorStep mortarLeftFirst ∧ OscillatorStep mortarLeftSecond ∧
    OscillatorStep mortarRightFirst ∧ OscillatorStep mortarRightSecond ∧
    portWork mortarLeftFirst + portWork mortarLeftSecond +
      portWork mortarRightFirst + portWork mortarRightSecond = 0 ∧
    mortarFinal = mortarInitial ∧ mortarFirstPrefix = mortarInitial + 1 / 3 ∧
    ¬ ∃ store loss : ℚ, 0 ≤ store ∧ 0 ≤ loss ∧ mortarFirstPrefix + store + loss = mortarInitial := by
  obtain ⟨lFirst, lSecond, rFirst, rSecond⟩ := mortar_steps
  have cancel : portWork mortarLeftFirst + portWork mortarLeftSecond +
      portWork mortarRightFirst + portWork mortarRightSecond = 0 := by
    obtain ⟨eFirst, eSecond, fFirst, fSecond⟩ := mortar_transfer
    unfold portWork
    rw [eFirst, eSecond, fFirst, fSecond,
      show mortarLeftFirst.cell.length = 1 / 3 by decide +kernel,
      show mortarLeftSecond.cell.length = 2 / 3 by decide +kernel,
      show mortarRightFirst.cell.length = 2 / 3 by decide +kernel,
      show mortarRightSecond.cell.length = 1 / 3 by decide +kernel]
    exact mortar_adjoint_work _ _ _ _
  have first : mortarFirstPrefix = mortarInitial + 1 / 3 := by
    have work : portWork mortarLeftFirst = 1 / 3 := by decide +kernel
    have balance := lFirst.energy_eq.trans work
    unfold mortarFirstPrefix mortarInitial
    linarith
  have same : mortarFinal = mortarInitial := by
    have leftChain : mortarLeftFirst.after = mortarLeftSecond.before := rfl
    have rightChain : mortarRightFirst.after = mortarRightSecond.before := rfl
    have l₂ := lSecond.energy_eq
    have r₂ := rSecond.energy_eq
    rw [← leftChain] at l₂
    rw [← rightChain] at r₂
    unfold mortarFinal mortarInitial
    linarith [lFirst.energy_eq, rFirst.energy_eq]
  refine ⟨lFirst, lSecond, rFirst, rSecond, cancel, same, first, ?_⟩
  rintro ⟨store, loss, hs, hl, balance⟩
  linarith

private def inCredit (r : Receipt (ℚ × ℚ)) : ℚ := waveCredit 1 r.cell.length r.input

private def outCredit (r : Receipt (ℚ × ℚ)) : ℚ := waveCredit 1 r.cell.length r.output

private def mortarDebits : List ℚ :=
  [inCredit mortarLeftFirst, inCredit mortarRightFirst,
    -outCredit mortarLeftFirst, inCredit mortarLeftSecond,
    -outCredit mortarRightFirst, inCredit mortarRightSecond,
    -outCredit mortarLeftSecond, -outCredit mortarRightSecond]

/-- Under reserve-at-open the same chronological wave script needs `13/24` free credit. -/
theorem mortar_reserve_required (initialPool : ℚ) :
    (∀ debit ∈ mortarDebits.scanl (· + ·) 0, debit ≤ initialPool) ↔ 13 / 24 ≤ initialPool := by
  have debits : mortarDebits.scanl (· + ·) (0 : ℚ) =
      [0, 1 / 3, 1 / 2, 1 / 2, 13 / 24, 3 / 8, 11 / 24, 1 / 12, 0] := by decide +kernel
  rw [debits]
  constructor
  · intro h
    exact h (13 / 24) (by simp)
  · intro h debit member
    exact le_trans (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide +kernel) h

end Mortar

/-- info: 'Max.AsynchronousPassivePort.Regressions.nonnested_signed_projection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AsynchronousPassivePort.Regressions.nonnested_signed_projection

/-- info: 'Max.AsynchronousPassivePort.Regressions.mortar_passive_prefix_deficit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AsynchronousPassivePort.Regressions.mortar_passive_prefix_deficit

end Max.AsynchronousPassivePort.Regressions
