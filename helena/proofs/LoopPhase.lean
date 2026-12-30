import Std

set_option autoImplicit false

/-! A motif with a fixed positive PCM duration and an absolute periodic carrier.
The phase theorems use the table length. The final PCM theorem explicitly
assumes the envelope already repeats after a declared warm-up. -/

namespace Helena.LoopPhase

def returnAfter (table motif : Nat) : Nat := table / Nat.gcd table motif

theorem phase_return_iff (table motif offset repetitions : Nat)
    (tablePositive : 0 < table) (motifPositive : 0 < motif) :
    (offset + motif * repetitions) % table = offset % table ↔
      returnAfter table motif ∣ repetitions := by
  have cancelOffset (advance : Nat) :
      (offset + advance) % table = offset % table ↔ table ∣ advance := by
    rw [Nat.dvd_iff_mod_eq_zero]
    constructor
    · intro same
      have add := Nat.mod_add_mod_eq (a := offset) (b := advance) (c := table)
      rw [same] at add
      have bounded := Nat.mod_lt advance tablePositive
      split at add <;> omega
    · intro phaseZero
      rw [Nat.add_mod, phaseZero, Nat.add_zero, Nat.mod_mod]
  have factor : Nat.lcm motif table = motif * returnAfter table motif := by
    unfold returnAfter
    rw [Nat.lcm_eq_mul_div, Nat.gcd_comm table motif,
      Nat.mul_div_assoc motif (Nat.gcd_dvd_right motif table)]
  rw [cancelOffset, ← Nat.lcm_dvd_mul_self_left_iff_dvd_mul, factor,
    Nat.mul_dvd_mul_iff_left motifPositive]

theorem first_return (table motif offset : Nat)
    (tablePositive : 0 < table) (motifPositive : 0 < motif) :
    let k := returnAfter table motif
    0 < k ∧ (offset + motif * k) % table = offset % table ∧
      ∀ j, 0 < j → (offset + motif * j) % table = offset % table → k ≤ j := by
  dsimp only
  refine ⟨Nat.div_pos (Nat.le_of_dvd tablePositive (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ tablePositive), ?_, ?_⟩
  · exact (phase_return_iff _ _ _ _ tablePositive motifPositive).mpr (Nat.dvd_refl _)
  · intro j positive same
    exact Nat.le_of_dvd positive ((phase_return_iff _ _ _ _ tablePositive motifPositive).mp same)

def PeriodicFrom {α : Type} (signal : Nat → α) (cut period : Nat) : Prop :=
  ∀ t, cut ≤ t → signal (t + period) = signal t

theorem period_multiple {α : Type} {s : Nat → α} {cut period k : Nat}
    (periodic : PeriodicFrom s cut period) :
    PeriodicFrom s cut (period * k) := by
  intro t ready
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, periodic _ (by omega), ih]

/-- Once an amplitude envelope is periodic, mixing it deterministically with
a periodic carrier has the stated common period. A smaller audible period can
arise from symmetry or cancellation. -/
theorem mixed_period {α β γ : Type} (mix : α → β → γ)
    {envelope : Nat → α} {carrier : Nat → β} {cut motif table : Nat}
    (warmed : PeriodicFrom envelope cut motif) (noise : PeriodicFrom carrier 0 table) :
    PeriodicFrom (fun t => mix (envelope t) (carrier t)) cut (Nat.lcm motif table) := by
  obtain ⟨e, envPeriods⟩ := Nat.dvd_lcm_left motif table
  obtain ⟨n, noisePeriods⟩ := Nat.dvd_lcm_right motif table
  intro t ready
  have he := period_multiple (k := e) warmed t ready
  have hn := period_multiple (k := n) noise t (Nat.zero_le t)
  rw [← envPeriods] at he
  rw [← noisePeriods] at hn
  simp [he, hn]

example : (List.range 4).map (fun k => (4 * k) % 6) = [0, 4, 2, 0] := by decide

end Helena.LoopPhase

/-- info: 'Helena.LoopPhase.phase_return_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.LoopPhase.phase_return_iff

/-- info: 'Helena.LoopPhase.first_return' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.LoopPhase.first_return

/-- info: 'Helena.LoopPhase.period_multiple' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.LoopPhase.period_multiple

/-- info: 'Helena.LoopPhase.mixed_period' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.LoopPhase.mixed_period
