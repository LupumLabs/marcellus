import Max.Fracture.CollectiveFractureLoadScans
import Max.Fracture.CollectiveFractureNative

/-! Soundness of the public native load-interval receipt. -/

namespace Max.CollectiveFracture.NativeLoad

open Aeneas.Std Result
open MaxCollectiveFractureSource
open MaxCollectiveFractureSource.collective_fracture
open fracture_load_interval (Endpoint Lift Receipt check_registration check_intact ONE)
open NativeArithmetic NativeForest ReplayLogic LoadBinding LoadArithmetic LoadScans

set_option autoImplicit false

private theorem verify_accepted {start finish : Endpoint} {lift : Lift} {receipt : Receipt}
    (run : fracture_load_interval.verify start finish lift = ok (.Ok receipt)) :
    ∃ left right upper,
      receipt = ⟨start.vertices, lift.displacement, left, right, upper⟩ ∧
      verify start.vertices start.trace = ok (.Ok left) ∧
      verify finish.vertices finish.trace = ok (.Ok right) ∧
      check_registration ⟨start.vertices, finish.vertices, lift.displacement⟩ ONE = ok (.Ok ()) ∧
      check_intact ⟨start.vertices, lift.displacement, lift.intact_prefix⟩ = ok (.Ok upper) := by
  unfold fracture_load_interval.verify at run
  obtain ⟨startResult, startRun, run⟩ := bind_accept run
  cases startResult with
  | Err err => cases run
  | Ok left =>
    obtain ⟨endResult, endRun, run⟩ := bind_accept run
    cases endResult with
    | Err err => cases run
    | Ok right =>
      obtain ⟨registered, registration, run⟩ := bind_accept run
      cases registered with
      | Err err => cases run
      | Ok value =>
        cases value
        obtain ⟨intact, cap, run⟩ := bind_accept run
        cases intact with
        | Err err => cases run
        | Ok upper =>
          have eq : receipt = ⟨start.vertices, lift.displacement, left, right, upper⟩ := by
            simpa using (Result.ok.inj run).symm
          exact ⟨left, right, upper, eq, startRun, endRun, registration, cap⟩

private structure QueryChecks (receipt : Receipt) (target : Slice Vertex)
    (parameter lower checked : Rational) : Prop where
  result : checked = lower
  parameter_den : 0 < parameter.denominator.val
  lower_den : 0 < lower.denominator.val
  nonnegative : 0 ≤ rationalValue parameter
  at_most_one : rationalValue parameter ≤ 1
  registration : check_registration ⟨receipt.vertices, target, receipt.displacement⟩ parameter = ok (.Ok ())
  comparison : fracture_load_interval.arithmetic.lower_le_secant
    parameter receipt.left receipt.right receipt.upper lower = ok (some true)

private theorem query_accepted {receipt : Receipt} {target : Slice Vertex} {parameter lower checked : Rational}
    (run : Receipt.verify_at receipt target parameter lower = ok (.Ok checked)) :
    QueryChecks receipt target parameter lower checked := by
  unfold Receipt.verify_at at run
  split at run
  · cases run
  next tDen =>
    have tp := den_positive tDen
    split at run
    · cases run
    next tNonneg =>
      obtain ⟨inside, compare, run⟩ := bind_accept run
      cases inside
      · cases run
      simp only [↓reduceIte] at run
      split at run
      · cases run
      next lowerDen =>
        obtain ⟨registered, registration, run⟩ := bind_accept run
        cases registered with
        | Err err => cases err <;> cases run
        | Ok value =>
          cases value
          obtain ⟨test, testRun, run⟩ := bind_accept run
          cases test with
          | none => cases run
          | some b =>
            cases b
            · cases run
            have eq : checked = lower := by simpa using (Result.ok.inj run).symm
            have wordZero : (0#i64).val = 0 := rfl
            have sign : 0 ≤ parameter.numerator.val := by
              simpa only [IScalar.lt_equiv, not_lt, wordZero] using tNonneg
            exact ⟨eq, tp, den_positive lowerDen,
              div_nonneg (by exact_mod_cast sign) (by positivity),
              by simpa only [one_value] using word_at_most_sound tp one_denominator compare,
              registration, testRun⟩

private theorem secant_lower_bound {start finish : Slice Vertex} {lift : Slice Rational}
    {startTrace endTrace : Trace} {left right upper : Rational} {t : ℚ}
    (startRun : verify start startTrace = ok (.Ok left))
    (endRun : verify finish endTrace = ok (.Ok right))
    (endModel : Represents finish (shiftedForest (verify_sound startRun).forest (displacement lift) 1))
    (cap : (∑ i ∈ Finset.range start.length, rowEnergy start lift i) ≤ (rationalValue upper : ℝ))
    (t₀ : 0 ≤ t) (t₁ : t ≤ 1) :
    (shiftedForest (verify_sound startRun).forest (displacement lift) t).toInstance.LowerBound Context.root
      ((1 - (t : ℝ)) * (rationalValue left : ℝ) + (t : ℝ) * (rationalValue right : ℝ) -
        (t : ℝ) * (1 - (t : ℝ)) * (rationalValue upper : ℝ)) := by
  have endBound := endModel.lower_bound (accepted_represents (verify_sound endRun))
    (Native.verify_lower_bound endRun)
  rw [shiftedForest_toInstance] at endBound ⊢
  let d : Fin start.length → ℚ := displacement lift
  apply LoadInterval.correctedSecant _ d (fun i => (d i : ℝ)) (fun _ _ _ => rfl) t₀ t₁
  · rwa [intact_energy]
  · exact Native.verify_lower_bound startRun
  · exact endBound

/-- An accepted native receipt query proves a lower bound on the physical target for every
admissible crack and every feasible real displacement. -/
theorem verify_at_lower_bound {start finish : Endpoint} {lift : Lift} {receipt : Receipt}
    {target : Slice Vertex} {parameter lower checked : Rational}
    (prepared : fracture_load_interval.verify start finish lift = ok (.Ok receipt))
    (run : Receipt.verify_at receipt target parameter lower = ok (.Ok checked)) :
    ∃ forest : Postorder.Forest start.vertices.length,
      Represents target forest ∧ forest.toInstance.LowerBound Context.root (rationalValue checked : ℝ) := by
  obtain ⟨left, right, upper, rfl, startRun, endRun, registration, intact⟩ := verify_accepted prepared
  have query := query_accepted run
  have atEnd := registration_sound one_denominator registration
  have atTarget := registration_sound query.parameter_den query.registration
  have startAccepted := verify_sound startRun
  have endAccepted := verify_sound endRun
  have startModel := accepted_represents startAccepted
  have cap := intact_sound startAccepted (fun j hj =>
    (atEnd.row j (atEnd.displacement_length ▸ hj)).2) intact
  have endModel := startModel.shifted (lift := lift.displacement) atEnd.observed_length
    (fun i => by simpa only [one_value, displacement] using (atEnd.row i.val i.isLt).1)
  have targetModel := startModel.shifted (lift := lift.displacement) atTarget.observed_length
    (fun i => (atTarget.row i.val i.isLt).1)
  have bound := secant_lower_bound startRun endRun endModel cap.2 query.nonnegative query.at_most_one
  have compared := lower_le_secant_sound query.parameter_den startAccepted.bound_denominator
    endAccepted.bound_denominator cap.1 query.lower_den query.comparison
  rw [query.result]
  refine ⟨_, targetModel, ?_⟩
  intro crack u covers feasible
  exact le_trans (by exact_mod_cast compared) (bound crack u covers feasible)

end Max.CollectiveFracture.NativeLoad

/--
info: 'Max.CollectiveFracture.NativeLoad.verify_at_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Max.CollectiveFracture.NativeLoad.verify_at_lower_bound
