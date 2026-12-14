import Max.BackwardEuler.BackwardEulerClockReplay

/-! # Product-law interpretation of chronological clock replay -/

namespace Max.BackwardEulerClock

open Matrix MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Independent draws stored as the prefix draws and the latest draw. -/
def ClockDraws : ℕ → Type
  | 0 => PUnit
  | n + 1 => ClockDraws n × ℝ

instance clockDrawsMeasurableSpace : (n : ℕ) → MeasurableSpace (ClockDraws n)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | n + 1 =>
    letI := clockDrawsMeasurableSpace n
    inferInstanceAs (MeasurableSpace (ClockDraws n × ℝ))

/-- Each step appends a fresh exponential draw to the prefix law. -/
def clockDrawLaw : (n : ℕ) → Measure (ClockDraws n)
  | 0 => Measure.dirac PUnit.unit
  | n + 1 => (clockDrawLaw n).prod clockLaw

instance clockDrawLawProbability : (n : ℕ) → IsProbabilityMeasure (clockDrawLaw n)
  | 0 => inferInstanceAs (IsProbabilityMeasure (Measure.dirac PUnit.unit))
  | n + 1 =>
    letI := clockDrawLawProbability n
    inferInstanceAs (IsProbabilityMeasure ((clockDrawLaw n).prod clockLaw))

private def sampledReverse (X : Matrix ι ι ℝ) : (word : List (Matrix ι ι ℝ)) →
    ClockDraws word.length → Matrix ι ι ℝ × List ℝ
  | [], _ => (X, [])
  | A :: rest, p =>
    let previous := sampledReverse X rest p.1
    let next := clockCongruence A p.2 previous.1
    (next, previous.2 ++ [previous.1.trace - next.trace])

/-- Sampled terminal second moment and per-stage trace decreases in word order. -/
def sampledClockReplay (word : List (Matrix ι ι ℝ)) (X : Matrix ι ι ℝ)
    (p : ClockDraws word.reverse.length) : Matrix ι ι ℝ × List ℝ :=
  sampledReverse X word.reverse p

private theorem clockReplay_append (u v : List (Matrix ι ι ℝ)) (X : Matrix ι ι ℝ) :
    clockReplay (u ++ v) X =
      ((clockReplay v (clockReplay u X).1).1, (clockReplay u X).2 ++
        (clockReplay v (clockReplay u X).1).2) := by
  induction u generalizing X with
  | nil => cases h : clockReplay v X; simp [clockReplay, h]
  | cons A u ih => simp [clockReplay, ih]

private theorem clockReplay_length (word : List (Matrix ι ι ℝ)) (X : Matrix ι ι ℝ) :
    (clockReplay word X).2.length = word.length := by
  induction word generalizing X with
  | nil => rfl
  | cons A rest ih => simp [clockReplay, ih]

private theorem sampledReverse_length (X : Matrix ι ι ℝ) (word : List (Matrix ι ι ℝ))
    (p : ClockDraws word.length) : (sampledReverse X word p).2.length = word.length := by
  induction word with
  | nil => rfl
  | cons A rest ih => simp [sampledReverse, ih]

private theorem getD_snoc {α : Type*} (xs : List α) (x zero : α) (k : ℕ) :
    (xs ++ [x]).getD k zero = if k = xs.length then x else xs.getD k zero := by
  simp only [List.getD]
  by_cases h : k < xs.length
  · rw [List.getElem?_append_left h, if_neg (Nat.ne_of_lt h)]
  · have missing : xs[k]? = none := List.getElem?_eq_none (by omega)
    rw [List.getElem?_append_right (by omega), missing]
    by_cases eq : k = xs.length
    · simp [eq]
    · have beyond : [x][k - xs.length]? = none := List.getElem?_eq_none (by simp; omega)
      simp [eq, beyond]

private theorem sampledReverse_correct (word : List (Matrix ι ι ℝ)) (X : Matrix ι ι ℝ)
    (acc : ∀ A ∈ word, (A + Aᵀ).PosSemidef) :
    let law := clockDrawLaw word.length
    let sample := sampledReverse X word
    let result := clockReplay word.reverse X
    Integrable (fun p => (sample p).1) law ∧ (∫ p, (sample p).1 ∂law) = result.1 ∧
      ∀ k : ℕ, Integrable (fun p => (sample p).2.getD k 0) law ∧
        (∫ p, (sample p).2.getD k 0 ∂law) = result.2.getD k 0 := by
  induction word with
  | nil =>
    simp [clockDrawLaw, sampledReverse, clockReplay, List.getD]
  | cons A rest ih =>
    obtain ⟨priorIntegrable, priorMean, priorHeat⟩ :=
      ih (fun B member => acc B (List.mem_cons_of_mem _ member))
    obtain ⟨nextIntegrable, nextMean, heatIntegrable, heatMean⟩ :=
      independent_clock_step (acc A List.mem_cons_self) priorIntegrable
    simp only [List.length_cons, List.reverse_cons, sampledReverse, clockDrawLaw,
      clockReplay_append, clockReplay]
    rw [priorMean] at nextMean heatMean
    refine ⟨nextIntegrable, nextMean, fun k => ?_⟩
    simp only [getD_snoc, sampledReverse_length, clockReplay_length, List.length_reverse]
    by_cases eq : k = rest.length
    · simp only [if_pos eq]
      exact ⟨heatIntegrable, heatMean⟩
    · simp only [if_neg eq]
      have lifted : Integrable
          (fun p : ClockDraws rest.length × ℝ => (sampledReverse X rest p.1).2.getD k 0)
          ((clockDrawLaw rest.length).prod clockLaw) :=
        measurePreserving_fst.integrable_comp_of_integrable (priorHeat k).1
      refine ⟨lifted, ?_⟩
      change (∫ p : ClockDraws rest.length × ℝ, (sampledReverse X rest p.1).2.getD k 0
        ∂(clockDrawLaw rest.length).prod clockLaw) = _
      rw [integral_prod _ lifted]
      simpa using (priorHeat k).2

/-- Integrating over the full independent product law gives the replay moment
and each chronological heat. `getD` supplies zero outside the word. -/
theorem sampledClockReplay_expectation (word : List (Matrix ι ι ℝ)) (X : Matrix ι ι ℝ)
    (acc : ∀ A ∈ word, (A + Aᵀ).PosSemidef) :
    let law := clockDrawLaw word.reverse.length
    let sample := sampledClockReplay word X
    let replay := clockReplay word X
    Integrable (fun p => (sample p).1) law ∧ (∫ p, (sample p).1 ∂law) = replay.1 ∧
      ∀ k : ℕ, Integrable (fun p => (sample p).2.getD k 0) law ∧
        (∫ p, (sample p).2.getD k 0 ∂law) = replay.2.getD k 0 := by
  simpa only [sampledClockReplay, List.reverse_reverse] using
    sampledReverse_correct word.reverse X (fun A member => acc A (List.mem_reverse.mp member))

/-- info: 'Max.BackwardEulerClock.sampledClockReplay_expectation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sampledClockReplay_expectation

end

end Max.BackwardEulerClock
