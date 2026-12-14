import Navier.Stokes3NormalJudgmentCapture.Funs
import Navier.Arithmetic.FiniteDecoding
import Navier.Arithmetic.Register

open Aeneas Aeneas.Std Result

namespace NavierStokes3NormalJudgmentCapture.Meaning

open cartesian.grid3 cartesian.stokes3.certificate
open cartesian.stokes3.certificate.arithmetic cartesian.stokes3.certificate.verdict
open cartesian.stokes3.certificate.observation.row.reference_normal
open Navier.SourceProofs.Arithmetic (denote)
open Navier.SourceProofs

abbrev Checked := core.result.Result NormalVerdict CertificateRefusal
abbrev Bounds := Array CertificateRational 2#usize

def denominatorPositive (r : CertificateRational) : Prop := 0 < denote r.denominator

/-- The representation invariants needed by the signed arithmetic and order checks. -/
def ValidRational (r : CertificateRational) : Prop :=
  denominatorPositive r ∧ (denote r.numerator = 0 → r.negative = false)

def value (r : CertificateRational) : ℚ :=
  let m := (denote r.numerator : ℚ) / (denote r.denominator : ℚ)
  if r.negative then -m else m

def wordValue (word : U64) : ℚ :=
  let m := (Word.magnitude word : ℚ) / 2 ^ 1074
  if word.val / 2 ^ 63 = 0 then m else -m

/-- Unproved source obligations for the four opaque Rust rational methods.
Checked capacity refusals remain permitted by subtraction and comparison. -/
structure ProviderLaws [RationalProviders] : Prop where
  decode (word : U64) : ∃ result, CertificateRational.from_binary64 word = ok result ∧
    match result with
    | none => Word.exponent word = 2047
    | some decoded => Word.exponent word < 2047 ∧ ValidRational decoded ∧ value decoded = wordValue word
  negate (r : CertificateRational) (hr : ValidRational r) :
    ∃ result, r.negate = ok result ∧ ValidRational result ∧ value result = -value r
  subtract (x y : CertificateRational) (hx : ValidRational x) (hy : ValidRational y) :
    ∃ result, x.subtract y = ok result ∧
      match result with
      | .Err _ => True
      | .Ok z => ValidRational z ∧ value z = value x - value y
  compare (x y : CertificateRational) (hx : ValidRational x) (hy : ValidRational y) :
    ∃ result, x.compare y = ok result ∧
      match result with
      | .Err _ => True
      | .Ok order => order ≠ .gt ↔ value x ≤ value y

def judgment (lo hi τ : ℚ) : TerminalJudgment :=
  if -τ ≤ lo ∧ hi ≤ τ then .Success
  else if τ < lo ∨ hi < -τ then .LowerFailure
  else .ValidWide

def verdict (word : U64) (lo hi : CertificateRational) (decision : TerminalJudgment) : Checked :=
  .Ok ⟨word, Array.make 2#usize [lo, hi], decision, .Conditional⟩

private def liftResult {T E : Type} (call : Result (core.result.Result T E))
    (liftError : E → CertificateRefusal) (next : T → Result Checked) : Result Checked := do
  let result ← call
  match result with
  | .Ok v => next v
  | .Err e => ok (.Err (liftError e))

private def outside (word : U64) (lo hi : CertificateRational)
    (above below : Result (core.result.Result Bool CertificateRefusal)) : Result Checked :=
  liftResult above id fun left =>
    if left then liftResult below id fun right =>
      if right then ok (verdict word lo hi .ValidWide) else ok (verdict word lo hi .LowerFailure)
    else ok (verdict word lo hi .LowerFailure)

private def decideChecks (word : U64) (lo hi : CertificateRational)
    (a b c d : Result (core.result.Result Bool CertificateRefusal)) : Result Checked :=
  liftResult a id fun left =>
    if left then liftResult b id fun right =>
      if right then ok (verdict word lo hi .Success) else outside word lo hi c d
    else outside word lo hi c d

private def finish [RationalProviders] (word : U64) (lo hi positive negative : CertificateRational) : Result Checked :=
  decideChecks word lo hi (at_most negative lo) (at_most hi positive) (at_most lo positive) (at_most negative hi)

private theorem liftResult_ok {T E : Type} (r : core.result.Result T E) (liftError : E → CertificateRefusal)
    (next : T → Result Checked) : liftResult (ok r) liftError next =
      match r with
      | .Ok value => next value
      | .Err err => ok (.Err (liftError err)) := by cases r <;> rfl

private theorem lower_call (lower upper : CertificateRational) :
    Array.index_usize (Array.make 2#usize [lower, upper]) 0#usize = ok lower := rfl

private theorem upper_call (lower upper : CertificateRational) :
    Array.index_usize (Array.make 2#usize [lower, upper]) 1#usize = ok upper := rfl

private abbrev fromCapacity (_ : Capacity) : CertificateRefusal := .Capacity

private def compareCentre [RationalProviders] (word : U64)
    (centre lower upper τ : CertificateRational) : Result Checked :=
  liftResult (centre.subtract upper) fromCapacity fun lo =>
    liftResult (centre.subtract lower) fromCapacity fun hi => do
      let neg ← τ.negate
      finish word lo hi τ neg

private theorem root_flow [RationalProviders] (word : U64) (axis : Axis3)
    (lower upper : CertificateRational) (τ : TractionTolerance) :
    compare_normal_word word axis (Array.make 2#usize [lower, upper]) τ =
      (CertificateRational.from_binary64 word >>= fun decoded => match decoded with
        | none => ok (.Err (.NonfiniteWord axis))
        | some centre => compareCentre word centre lower upper τ) := by
  unfold compare_normal_word
  cases eqDecode : CertificateRational.from_binary64 word with
  | fail reason => rfl
  | div => rfl
  | ok decoded =>
    cases decoded with
    | none => rfl
    | some centre =>
      simp only [compareCentre, bind_tc_ok,
        NavierStokes3NormalJudgmentCapture.core.option.Option.ok_or,
        NavierFreeSurfaceResponsePiecewiseChargeSource.core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch, lower_call, upper_call,
        TractionTolerance.value]
      cases eqLo : centre.subtract upper with
      | fail reason => rfl
      | div => rfl
      | ok subLo =>
        cases subLo with
        | Err err => rfl
        | Ok lo =>
          simp only [bind_tc_ok]
          cases eqHi : centre.subtract lower with
          | fail reason => rfl
          | div => rfl
          | ok subHi =>
            cases subHi with
            | Err err => rfl
            | Ok hi =>
              simp only [bind_tc_ok, liftResult]
              congr 1
              funext neg
              generalize checkA : at_most neg lo = a
              generalize checkB : at_most hi τ = b
              generalize checkC : at_most lo τ = c
              generalize checkD : at_most neg hi = d
              unfold finish
              rw [checkA, checkB, checkC, checkD]
              cases a <;> try rfl
              rename_i resultA
              cases resultA <;> try rfl
              rename_i passA
              cases passA
              · cases c <;> try rfl
                rename_i resultC
                cases resultC <;> try rfl
                rename_i passC
                cases passC <;> try rfl
                cases d <;> try rfl
                rename_i resultD
                cases resultD <;> rfl
              · cases b <;> try rfl
                rename_i resultB
                cases resultB <;> try rfl
                rename_i passB
                cases passB <;> try rfl
                cases c <;> try rfl
                rename_i resultC
                cases resultC <;> try rfl
                rename_i passC
                cases passC <;> try rfl
                cases d <;> try rfl
                rename_i resultD
                cases resultD <;> rfl

private def decisionInput [RationalProviders] (x y : CertificateRational) : Result (core.result.Result Bool CertificateRefusal) := do
  let result ← x.compare y
  match result with
  | .Err _ => ok (.Err .Capacity)
  | .Ok order => ok (.Ok (decide (order ≠ .gt)))

private theorem at_most_flow [RationalProviders] (x y : CertificateRational) :
    at_most x y = decisionInput x y := by
  unfold at_most decisionInput
  cases x.compare y with
  | fail reason => rfl
  | div => rfl
  | ok result =>
    cases result with
    | Err err => rfl
    | Ok order => cases order <;> rfl

private theorem at_most_checked [RationalProviders] (laws : ProviderLaws) (x y : CertificateRational)
    (hx : ValidRational x) (hy : ValidRational y) :
    at_most x y = ok (.Err .Capacity) ∨ at_most x y = ok (.Ok (decide (value x ≤ value y))) := by
  obtain ⟨result, called, meaning⟩ := laws.compare x y hx hy
  rw [at_most_flow]
  unfold decisionInput
  rw [called, bind_tc_ok]
  cases result with
  | Err err => exact Or.inl rfl
  | Ok order =>
    refine Or.inr ?_
    change ok (core.result.Result.Ok (decide (order ≠ .gt))) = _
    by_cases le : value x ≤ value y
    · have h : order ≠ .gt := meaning.mpr le
      simp [h, le]
    · have h : ¬ (order ≠ .gt) := fun different => le (meaning.mp different)
      simp [h, le]

private theorem outside_spec [RationalProviders] (laws : ProviderLaws) (word : U64)
    (lo hi positive negative : CertificateRational)
    (hlo : ValidRational lo) (hhi : ValidRational hi)
    (hp : ValidRational positive) (hn : ValidRational negative)
    (hneg : value negative = -value positive) :
    outside word lo hi (at_most lo positive) (at_most negative hi) = ok (.Err .Capacity) ∨
      outside word lo hi (at_most lo positive) (at_most negative hi) =
        ok (verdict word lo hi (if value positive < value lo ∨ value hi < -value positive
          then .LowerFailure else .ValidWide)) := by
  rcases at_most_checked laws lo positive hlo hp with left | left
  · exact Or.inl (by simp [outside, liftResult_ok, left])
  by_cases leftBound : value lo ≤ value positive
  · rcases at_most_checked laws negative hi hn hhi with right | right
    · exact Or.inl (by simp [outside, liftResult_ok, left, leftBound, right])
    · by_cases rightBound : value negative ≤ value hi
      · have good : ¬ (value positive < value lo ∨ value hi < -value positive) := by
          rw [← hneg]; exact not_or.mpr ⟨not_lt.mpr leftBound, not_lt.mpr rightBound⟩
        exact Or.inr (by simp [outside, liftResult_ok, left, leftBound, right, rightBound, good])
      · have bad : value positive < value lo ∨ value hi < -value positive :=
          Or.inr (hneg ▸ lt_of_not_ge rightBound)
        exact Or.inr (by simp [outside, liftResult_ok, left, leftBound, right, rightBound, bad])
  · have bad : value positive < value lo ∨ value hi < -value positive := Or.inl (lt_of_not_ge leftBound)
    exact Or.inr (by simp [outside, liftResult_ok, left, leftBound, bad])

private theorem finish_spec [RationalProviders] (laws : ProviderLaws) (word : U64)
    (lo hi positive negative : CertificateRational)
    (hlo : ValidRational lo) (hhi : ValidRational hi)
    (hp : ValidRational positive) (hn : ValidRational negative)
    (hneg : value negative = -value positive) :
    finish word lo hi positive negative = ok (.Err .Capacity) ∨
      finish word lo hi positive negative = ok (verdict word lo hi (judgment (value lo) (value hi) (value positive))) := by
  have later := outside_spec laws word lo hi positive negative hlo hhi hp hn hneg
  rcases at_most_checked laws negative lo hn hlo with left | left
  · exact Or.inl (by simp [finish, decideChecks, liftResult_ok, left])
  by_cases leftBound : value negative ≤ value lo
  · rcases at_most_checked laws hi positive hhi hp with right | right
    · exact Or.inl (by simp [finish, decideChecks, liftResult_ok, left, leftBound, right])
    · by_cases rightBound : value hi ≤ value positive
      · have inside : -value positive ≤ value lo ∧ value hi ≤ value positive := ⟨hneg ▸ leftBound, rightBound⟩
        exact Or.inr (by simp [finish, decideChecks, liftResult_ok, left, leftBound, right, rightBound, judgment, inside])
      · have notInside : ¬ (-value positive ≤ value lo ∧ value hi ≤ value positive) := fun h => rightBound h.2
        simpa [finish, decideChecks, liftResult_ok, left, leftBound, right, rightBound, judgment, notInside] using later
  · have notInside : ¬ (-value positive ≤ value lo ∧ value hi ≤ value positive) := by
      rw [← hneg]; exact fun h => leftBound h.1
    simpa [finish, decideChecks, liftResult_ok, left, leftBound, judgment, notInside] using later

/-- The captured numeric helper returns the exact signed interval and verdict, or the
corresponding checked refusal. Capacity freedom on admitted words is a separate obligation. -/
theorem compare_normal_word_spec [RationalProviders] (laws : ProviderLaws) (word : U64) (axis : Axis3)
    (lower upper : CertificateRational) (τ : TractionTolerance)
    (hl : ValidRational lower) (hu : ValidRational upper) (ht : ValidRational τ) :
    let actual := compare_normal_word word axis (Array.make 2#usize [lower, upper]) τ
    if Word.exponent word = 2047 then actual = ok (.Err (.NonfiniteWord axis))
    else actual = ok (.Err .Capacity) ∨
      ∃ lo hi : CertificateRational,
        ValidRational lo ∧ ValidRational hi ∧
        value lo = wordValue word - value upper ∧ value hi = wordValue word - value lower ∧
        actual = ok (verdict word lo hi (judgment (value lo) (value hi) (value τ))) := by
  let Claim (actual : Result Checked) := actual = ok (.Err .Capacity) ∨
    ∃ lo hi : CertificateRational,
      ValidRational lo ∧ ValidRational hi ∧
      value lo = wordValue word - value upper ∧ value hi = wordValue word - value lower ∧
      actual = ok (verdict word lo hi (judgment (value lo) (value hi) (value τ)))
  change if Word.exponent word = 2047 then _ else Claim _
  rw [root_flow]
  obtain ⟨decoded, decodeCall, decodedMeaning⟩ := laws.decode word
  rw [decodeCall, bind_tc_ok]
  cases decoded with
  | none => rw [if_pos decodedMeaning]
  | some centre =>
    obtain ⟨finite, hc, centreValue⟩ := decodedMeaning
    rw [if_neg (ne_of_lt finite)]
    change Claim (compareCentre word centre lower upper τ)
    unfold compareCentre
    obtain ⟨lowResult, lowCall, lowMeaning⟩ := laws.subtract centre upper hc hu
    rw [lowCall]
    cases lowResult with
    | Err capacity => exact Or.inl rfl
    | Ok lo =>
      obtain ⟨hlo, loValue⟩ := lowMeaning
      obtain ⟨hiResult, hiCall, hiMeaning⟩ := laws.subtract centre lower hc hl
      simp only [liftResult_ok, hiCall]
      cases hiResult with
      | Err capacity => exact Or.inl rfl
      | Ok hi =>
        obtain ⟨hhi, hiValue⟩ := hiMeaning
        obtain ⟨negative, negCall, hn, negValue⟩ := laws.negate τ ht
        change Claim (τ.negate >>= fun neg => finish word lo hi τ neg)
        rw [negCall, bind_tc_ok]
        rcases finish_spec laws word lo hi τ negative hlo hhi ht hn negValue with refused | judged
        · exact Or.inl refused
        · exact Or.inr ⟨lo, hi, hlo, hhi, loValue.trans (by rw [centreValue]),
            hiValue.trans (by rw [centreValue]), judged⟩

/-- A nonfinite original binary64 word refuses before reading any arithmetic operand. -/
theorem compare_normal_word_nonfinite [RationalProviders] (laws : ProviderLaws) (word : U64) (axis : Axis3)
    (lower upper : CertificateRational) (τ : TractionTolerance) (nonfinite : Word.exponent word = 2047) :
    compare_normal_word word axis (Array.make 2#usize [lower, upper]) τ = ok (.Err (.NonfiniteWord axis)) := by
  rw [root_flow]
  obtain ⟨decoded, called, meaning⟩ := laws.decode word
  rw [called, bind_tc_ok]
  cases decoded with
  | none => rfl
  | some centre => exact ((ne_of_lt meaning.1) nonfinite).elim

end NavierStokes3NormalJudgmentCapture.Meaning

/-- info: 'NavierStokes3NormalJudgmentCapture.Meaning.compare_normal_word_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3NormalJudgmentCapture.Meaning.compare_normal_word_spec

/-- info: 'NavierStokes3NormalJudgmentCapture.Meaning.compare_normal_word_nonfinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3NormalJudgmentCapture.Meaning.compare_normal_word_nonfinite
