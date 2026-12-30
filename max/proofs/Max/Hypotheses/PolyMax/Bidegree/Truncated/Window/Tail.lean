import Max.Hypotheses.PolyMax.Bidegree.Truncated.Window.Spatial
import Max.Hypotheses.PolyMax.Bidegree.Truncated.Tail

/-! # The shifted lower tail of the relative equations

The extra second degree adds at most 8k central binomial coefficients
to the leading term. The spatial correction still has quadratic growth.
-/

namespace Max.Hypotheses.PolyMax.Bidegree.Truncated

set_option autoImplicit false

private theorem extend (r h s : ℕ) :
    partialSum r (h+s) ≤ partialSum r h + s * r.choose (r/2) := by
  unfold partialSum
  rw [show h+s+1 = h+1+s by omega, Finset.sum_range_add]
  apply Nat.add_le_add_left
  simpa using (Finset.sum_le_sum (s := Finset.range s)
    (fun i _ => Nat.choose_le_middle (h+1+i) r))

private theorem shift (m k : ℕ) :
    32 * 27 * m.choose 3 * (8*k * (m-3).choose ((m-3)/2)) ≤
      2^m * (120*k*(m+1)^2*((m+1).sqrt+1)) := by
  rcases lt_or_ge m 3 with lt|le
  · simp [Nat.choose_eq_zero_of_lt lt]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' le
  rw [Nat.add_sub_cancel]
  have choose : 6 * (r+3).choose 3 = (r+1) * ((r+2)*((r+3)*1)) :=
    (Nat.descFactorial_eq_factorial_mul_choose (r+3) 3).symm
  calc
    _ = 192 * k * (r+2) * (r+3) * (6*(r+1)*r.choose (r/2)) := by
      linarith only [congrArg (fun z => k * r.choose (r/2) * z) choose]
    _ ≤ 192 * k * (r+4) * (r+4) * (5*((r+4).sqrt+1)*2^r) := by
      exact Nat.mul_le_mul (by gcongr <;> omega) (central_bound r)
    _ = _ := by rw [pow_add]; ring

private theorem shifted_main (m k : ℕ) :
    32 * 27 * m.choose 3 * partialSum (m-3) ((m+24+16*k)/2) ≤
      2^m * (9*(m+1)^3 + (210+120*k)*(m+1)^2*((m+1).sqrt+1)) := by
  rw [show (m+24+16*k)/2 = (m+24)/2 + 8*k by omega]
  apply (Nat.mul_le_mul_left _ (extend (m-3) ((m+24)/2) (8*k))).trans
  linarith only [main_term m, shift m k]

/-- Integer envelope with the extra terms linear in the multiplier order. -/
theorem window_le (m k : ℕ) :
    32 * window m k ≤ 2^(m+1) * (envelope (m+1) +
      (120*((m+1).sqrt+1) + 3888) * (m+1)^2 * k) := by
  have cost := (spatial_cost m k ((m+24+16*k)/2)).trans
    (Nat.add_le_add_right (split_cost _ _) _)
  unfold window envelope
  rw [pow_succ 2 m]
  linarith only [cost, shifted_main m k]

end Max.Hypotheses.PolyMax.Bidegree.Truncated
