import Navier.ExactSumCapture.RateTails

/-! Proof of the three alignment branches in the captured stage kernel. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open kulisch (Term)

namespace Stage

/-- The split preserves the exact sum, including when the leading
pair cancels. A nonzero remainder always has a nonzero head. -/
structure Group (total : ℝ) (r : Window × Storage) (p : I32) (t : I8) : Prop where
  band : -(2^21) ≤ p.val ∧ p.val ≤ 2^20
  split : ∃ h e n, Holds r p h n ∧ Tracks t e ∧ |e| * 2^235 < spacing p ∧
    (h = 0 → e = 0) ∧ total = h + e

theorem whole {r : Window × Storage} {x : ℝ} {n : ℕ} {c : Term}
    (hc : Bounded c) (h : Holds r c.power x n) : Group x r c.power 0#i8 := by
  exact ⟨hc.range, x, 0, n, h, ⟨by simp, by simp⟩, by simpa using spacing_pos c.power,
    fun _ => rfl, (add_zero x).symm⟩

theorem remote_pair {p : I32} {b c : Term} (hb : Bounded b) (hc : Bounded c)
    (far : 320 < p.val - b.power.val) (order : c.power.val ≤ b.power.val) :
    |value b + value c| * 2^235 < spacing p := by
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity))
  have first := distant hb far
  have second := distant (p := p) hc (by omega)
  rw [show (236 : ℕ) = 235 + 1 by decide, pow_succ] at first second
  rw [add_mul]
  linarith only [first, second]

private theorem single {a : Term} (ha : Bounded a) :
    kulisch.add_term zeroWords empty a a.power ⦃ r => Holds r a.power (value a) 1 ⦄ := by
  simpa only [zero_add] using add_term (start a.power) (by decide) a ha le_rfl (by omega)

theorem aligned_spec {a b c : Term} (order : Sorted a b c) :
    kulisch.aligned zeroWords a b c ⦃ out =>
      Group (value a + value b + value c) (out.1.1, out.2) out.1.2.1 out.1.2.2 ⦄ := by
  obtain ⟨ha, hb, hc, ab, bc⟩ := order
  rw [kulisch.aligned, separated_spec ha hb]
  by_cases high : 320 < a.power.val - b.power.val
  · obtain ⟨⟨w, xs⟩, call, h⟩ := spec_imp_exists (single ha)
    obtain ⟨t, tail, tracks⟩ := spec_imp_exists (tail_sign hb hc bc)
    simp! only [decide_eq_true high, bind_tc_ok, ↓reduceIte, empty_call, call, tail, spec_ok]
    have nz := abs_pos.mp ((spacing_pos _).trans_le (leading ha hb high).2)
    exact ⟨ha.range, _, _, _, h, tracks, remote_pair hb hc high bc, fun z => (nz z).elim,
      add_assoc _ _ _⟩
  simp! only [decide_eq_false high, Bool.false_eq_true, ↓reduceIte, bind_tc_ok, separated_spec hb hc]
  by_cases low : 320 < b.power.val - c.power.val
  · obtain ⟨⟨w, xs⟩, call, h⟩ := spec_imp_exists (pair_at b.power ha hb ab le_rfl (by omega))
    have check := h.is_empty
    dsimp only at check
    simp! only [decide_eq_true low, ↓reduceIte, bind_tc_ok, call, check]
    by_cases zero : value a + value b = 0
    · rw [zero] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.cleared
      obtain ⟨⟨v, ys⟩, add, result⟩ := spec_imp_exists (single hc)
      simp! only [zero, zero_add, decide_true, ↓reduceIte, empty_call, bind_tc_ok, add, spec_ok]
      exact whole hc result
    · obtain ⟨t, tail, tracks⟩ := spec_imp_exists (polarity c)
      simp! only [decide_eq_false zero, Bool.false_eq_true, ↓reduceIte, bind_tc_ok, tail, spec_ok]
      refine ⟨hb.range, _, _, _, h, tracks, ?_, fun z => (zero z).elim, rfl⟩
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by norm_num : (2 : ℝ)^235 ≤ 2^236)
        (abs_nonneg _)) (distant hc low)
  · obtain ⟨⟨w, xs⟩, call, h⟩ := spec_imp_exists (pair_at c.power ha hb ab bc (by omega))
    obtain ⟨⟨v, ys⟩, add, result⟩ := spec_imp_exists (add_term h (by decide) c hc le_rfl (by omega))
    dsimp only at add
    simp! only [decide_eq_false low, Bool.false_eq_true, ↓reduceIte, bind_tc_ok, call, add, spec_ok]
    exact whole hc result

end Stage

/-- info: 'Navier.ExactSumCapture.Stage.remote_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Stage.remote_pair

/-- info: 'Navier.ExactSumCapture.Stage.aligned_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Stage.aligned_spec

end
end Navier.ExactSumCapture
