import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Lifting

/-! # Removing primitivity

The common divisor contributes at most twice the logarithm of the exponent
bound. The same elementary estimate on the whole integer difference gives
a separate linear bound for small parameters.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Outer

open Pullback Powered Character
open Max.Arithmetic.CubeProjectionAndThreeLogSchedule

set_option autoImplicit false
noncomputable section

variable {p s g M n : ℕ} {γ b c : Triple}

theorem sizes (bound : vecInfNorm b ≤ M) (hb : b ≠ 0)
    (hg : 0 < g) (e : ∀ i, b i = g * c i) : vecInfNorm c ≤ M ∧ g ≤ M := by
  have size (i : Fin 3) : g * (c i).natAbs ≤ M := by
    have h := Schedule.size bound i
    rwa [e, Int.natAbs_mul, Int.natAbs_natCast] at h
  refine ⟨Relabel.le_norm fun i => (Nat.le_mul_of_pos_left _ hg).trans (size i), ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! bad
    exact hb (funext fun i => by rw [e, bad, mul_zero, Pi.zero_apply])
  exact (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hi)).trans (size i)

theorem log_lower (S : RealLogSpec) (hp : 2 ≤ p) : 1 / 2 < S.L p := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp
  linarith [S.log_two_bounds.1, S.monoOn_pos (by norm_num) h]

theorem valuation_log (S : RealLogSpec) (hp : p.Prime) (hg : 0 < g) :
    (padicValNat p g : ℝ) * S.L p ≤ S.L g := by
  letI : Fact p.Prime := ⟨hp⟩
  have h := Nat.le_of_dvd hg ((padicValNat_dvd_iff_le (p := p) hg.ne').mpr le_rfl)
  have v := S.monoOn_pos (Nat.cast_pos.mpr (Nat.pow_pos hp.pos)) (Nat.cast_le.mpr h)
  rwa [Nat.cast_pow, S.map_pow (Nat.cast_pos.mpr hp.pos)] at v

theorem loss (S : RealLogSpec) (hp : p.Prime) (hg : 0 < g) (bound : g ≤ M) :
    (padicValNat p g : ℝ) ≤ 2 * S.L M := by
  have h := (valuation_log S hp hg).trans
    (S.monoOn_pos (Nat.cast_pos.mpr hg) (Nat.cast_le.mpr bound))
  linarith [mul_le_mul_of_nonneg_left (log_lower S hp.two_le).le
    (Nat.cast_nonneg (padicValNat p g))]

theorem quartic (S : RealLogSpec) (m : Model p s γ) (hn : 20 ≤ n) (hM : 0 < M)
    (ceil : S.L (2 * M) ≤ n) (bound : vecInfNorm b ≤ M) (hb : b ≠ 0) :
    (padicValRat p (Form.value γ b - 1) : ℝ) <
      (s : ℝ) * 160000000000000000 * n ^ 4 + 2 * S.L M := by
  obtain ⟨c, hc, g, hg, e⟩ := primitive hb
  obtain ⟨h, h'⟩ := sizes bound hb hg e
  rw [Lifting.exact_loss m hb (Exceptional.nonzero hc) hg e, Int.cast_add, Int.cast_natCast]
  refine add_lt_add_of_lt_of_le ?_ (loss S m.prime hg h')
  exact_mod_cast Quartic.primitive S m hn hM ceil h hc

theorem linear (S : RealLogSpec) (m : Model p s γ) (bound : vecInfNorm b ≤ M)
    (hb : b ≠ 0) : (padicValRat p (Form.value γ b - 1) : ℝ) < 52 * M := by
  letI : Fact p.Prime := ⟨m.prime⟩
  have hg (i) := lt_trans zero_lt_one (m.large i)
  have hd := nonzero m hb
  rw [Form.valuation m.depth hg m.principal hd, Int.cast_natCast]
  have first := valuation_log S m.prime (Int.natAbs_pos.mpr hd)
  have second := S.strictMonoOn_pos (Nat.cast_pos.mpr (Int.natAbs_pos.mpr hd))
    (Nat.cast_lt.mpr (Small.magnitude hg b))
  rw [Nat.cast_pow, S.map_pow (Nat.cast_pos.mpr (Envelope.product_pos hg))] at second
  have third := mul_le_mul_of_nonneg_left (LogBounds.product_log S hg m.prod).le
    (Nat.cast_nonneg (vecInfNorm b))
  have h : (vecInfNorm b : ℝ) ≤ M := Nat.cast_le.mpr bound
  have low := mul_le_mul_of_nonneg_left (log_lower S m.prime.two_le).le
    (Nat.cast_nonneg (padicValInt p (difference γ b)))
  unfold padicValInt at low ⊢
  linarith

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Outer
