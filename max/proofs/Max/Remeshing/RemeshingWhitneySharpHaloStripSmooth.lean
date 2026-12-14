import Max.Remeshing.RemeshingWhitneySharpHaloStripBounds

/-! # Optimal smoothing within the symmetric vertex-trace class

Both geometric roots of the original column energy enter the minimizer. The
upper bound includes the left cap, the transition column and the right cap.
-/

namespace Max.RemeshingWhitneyWriteHaloStrip

noncomputable section
set_option autoImplicit false
variable {n : ℕ}

private def scale (k : ℕ) : ℝ := 1/(4*(32*4^k+59))
private def mode (i : ℕ) : ℝ := 32*(-2)^i + 59*(-(1/2))^i

private theorem mode_last (k : ℕ) : scale k * mode k = -amplitude k := by
  have powers : (-2 : ℝ)^k = (-(1/2) : ℝ)^k * 4^k := by
    rw [← mul_pow]
    norm_num
  rw [scale, mode, amplitude, powers]
  field_simp [show (32*(4:ℝ)^k+59) ≠ 0 by positivity]

/-- The optimal symmetric error trace inside the halo, continued by the forced trace outside. -/
def smoothTrace (k i : ℕ) : ℝ := if i ≤ k then scale k * mode i else -amplitude i

def smoothLift (n k : ℕ) : Coarse n := traceField n (smoothTrace k) (-(66/91)*smoothTrace k 0)

theorem smoothTrace_exterior (k i : ℕ) (hi : k ≤ i) : smoothTrace k i = -amplitude i := by
  rcases Nat.eq_or_lt_of_le hi with eq | lt
  · subst i
    simp [smoothTrace, mode_last]
  · simp [smoothTrace, Nat.not_le_of_lt lt]

theorem smooth_lifts (k : ℕ) (hk : k ≤ n) : LiftsExterior (2*k+1) (smoothLift n k) :=
  traceField_lifts hk _ _ (smoothTrace_exterior k)

private theorem smooth_jump (k i : ℕ) :
    (smoothTrace k (i+1)+smoothTrace k i/2)^2 =
      2304*(scale k)^2 * (if i < k then (4:ℝ)^i else 0) := by
  by_cases before : i < k
  · have hi : i ≤ k := before.le
    have hs : i+1 ≤ k := before
    simp only [smoothTrace, if_pos hs, if_pos hi, if_pos before, mode, pow_succ]
    have powers : ((-2:ℝ)^i)^2 = 4^i := by
      rw [← pow_mul, Nat.mul_comm i 2, pow_mul]
      norm_num
    linear_combination 2304*(scale k)^2*powers
  · have hi : k ≤ i := by omega
    rw [smoothTrace_exterior k i hi, smoothTrace_exterior k (i+1) (by omega), amplitude_succ, if_neg before]
    ring

private theorem partial_powers (k : ℕ) (hk : k ≤ n) :
    (∑ i : Fin n, if i.val < k then (4:ℝ)^i.val else 0) = (4^k-1)/3 := by
  let f := fun i : ℕ => -((4:ℝ)^(min i k))/3
  have term (i : Fin n) : (if i.val < k then (4:ℝ)^i.val else 0) = f i.val - f (i.val+1) := by
    by_cases before : i.val < k
    · simp only [if_pos before, f, Nat.min_eq_left before.le, Nat.min_eq_left before, pow_succ]
      ring
    · have hi : k ≤ i.val := by omega
      have hs : k ≤ i.val+1 := by omega
      simp [before, f, Nat.min_eq_right hi, Nat.min_eq_right hs]
  simp only [term]
  rw [telescope_weights f]
  simp only [f, Nat.zero_min, Nat.min_eq_right hk, pow_zero]
  ring

theorem smooth_energy (k : ℕ) (hk : k ≤ n) :
    coarseMass n (smoothLift n k) (smoothLift n k) = 33/(2*(32*4^k+59)) := by
  rw [smoothLift, trace_energy]
  simp only [smooth_jump, ← Finset.mul_sum, partial_powers k hk]
  have initial : smoothTrace k 0 = 91*scale k := by simp [smoothTrace, mode]; ring
  rw [initial, scale]
  field_simp [show (32*(4:ℝ)^k+59) ≠ 0 by positivity]
  ring

theorem smooth_gain_iff (k : ℕ) (hk : k ≤ n) (ε : ℝ) :
    PhysicalBudget (liftMap (smoothLift n k)) ε ↔ 429/(53*(32*4^k+59)) ≤ ε := by
  rw [liftMap_budget_iff, smooth_energy k hk]
  rw [show (26/53:ℝ)*(33/(2*(32*4^k+59))) = 429/(53*(32*4^k+59)) by
    field_simp
    norm_num]

theorem smooth_upper (n k : ℕ) : sharpExcess n (2*k+1) ≤ 429/(53*(32*4^k+59)) := by
  by_cases hk : k ≤ n
  · apply (permitsBudget_iff_sharp ..).1
    rw [permitsBudget_iff_lift]
    refine ⟨_, smooth_lifts k hk, ?_⟩
    rw [smooth_energy k hk]
    apply le_of_eq
    field_simp
    norm_num
  · rw [(sharp_zero_iff n _).2 (by omega)]
    positivity

/-- The abrupt potential cutoff fails at a budget passed by the smooth map, on the same physical pair. -/
theorem cutoff_suboptimal {k : ℕ} (positive : 0 < k) (hk : k ≤ n) :
    PermitsBudget n (2*k+1) (429/(53*(32*4^k+59))) ∧
      ¬ PhysicalBudget (liftMap (cutoffLift n k)) (429/(53*(32*4^k+59))) := by
  refine ⟨(permitsBudget_iff_sharp ..).2 (smooth_upper ..), ?_⟩
  rw [cutoff_gain_iff positive hk, not_le]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [show 0 < (4:ℝ)^k by positivity]

private def prefixWeight (k : ℕ) : ℝ := 264*4^k/(32*4^k+59)

private theorem prefix_step (k : ℕ) (a b : ℝ) :
    prefixWeight (k+1)*b^2 ≤ prefixWeight k*a^2 + 11*(b+a/2)^2 := by
  let C := prefixWeight k
  have pos : 0 < C := by dsimp [C, prefixWeight]; positivity
  have recursion : prefixWeight (k+1) = 44*C/(4*C+11) := by
    dsimp [C, prefixWeight]
    rw [pow_succ]
    field_simp
    first | positivity | ring
  rw [recursion, div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).2
  change _ ≤ (C*a^2+11*(b+a/2)^2)*(4*C+11)
  nlinarith only [sq_nonneg ((4*C+11)*a/2+11*b)]

private theorem prefix_lower (w : ℕ → ℝ) (l : ℝ) (k : ℕ) :
    prefixWeight k*(w k)^2 ≤ (91*l^2+132*l*w 0+132*(w 0)^2)/29 +
      11*∑ i ∈ Finset.range k, (w (i+1)+w i/2)^2 := by
  induction k with
  | zero =>
    norm_num [prefixWeight]
    nlinarith only [sq_nonneg (91*l+66*w 0)]
  | succ j ih =>
    rw [Finset.sum_range_succ]
    linarith only [ih, prefix_step j (w j) (w (j+1))]

/-- The top and bottom vertices of each column share one trace, all midline vertices are zero, both
left cap vertices have one free value, and both right cap vertices equal minus half the final
trace. The single specified trace at k gives a lower certificate for every interior choice. -/
theorem symmetric_trace_optimum (w : ℕ → ℝ) (l : ℝ) (k : ℕ) (hk : k ≤ n)
    (trace : w k = -amplitude k) :
    coarseMass n (smoothLift n k) (smoothLift n k) ≤ coarseMass n (traceField n w l) (traceField n w l) := by
  rw [smooth_energy k hk, trace_energy, Fin.sum_univ_eq_sum_range (fun i => (w (i+1)+w i/2)^2) n]
  have bound := prefix_lower w l k
  rw [trace, neg_sq, amplitude_square, prefixWeight] at bound
  have eq : 264 * (4:ℝ)^k/(32*4^k+59)*(1/(16*4^k)) = 33/(2*(32*4^k+59)) := by
    field_simp
    first | positivity | ring
  rw [eq] at bound
  have suffix := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => (w (i+1)+w i/2)^2)
    (Finset.range_mono hk) (fun _ _ _ => sq_nonneg _)
  linarith

end
end Max.RemeshingWhitneyWriteHaloStrip

/-- info: 'Max.RemeshingWhitneyWriteHaloStrip.smooth_gain_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyWriteHaloStrip.smooth_gain_iff

/-- info: 'Max.RemeshingWhitneyWriteHaloStrip.symmetric_trace_optimum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyWriteHaloStrip.symmetric_trace_optimum
