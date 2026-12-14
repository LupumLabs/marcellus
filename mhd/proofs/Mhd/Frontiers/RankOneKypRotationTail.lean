import Mhd.Frontiers.RankOneKypSparseChart

/-! Uniform rotation cutoffs from the transverse cost penalty and a joint block test. -/

namespace Mhd.RankOneKypRotationTail

open RankOneKypLowerCertificates RankOneKypTailBounds RankOneKypSparseChart

variable {p : ReducedPoint}

/-- A relative bound survives scaling by arbitrarily large frequencies. -/
theorem transverse_lt (h : OuterFeasible p) {k : ℝ} (hk : 0 < k)
    (hc : p.cost ≤ 147 * (1 + k ^ 2)) : |P p| < k * Z p := by
  have hw : p.w ^ 2 < (k * p.z) ^ 2 := by
    linarith only [cost_directional_bound p h.rho_one_le h.diag_one h.diag_rho,
      mul_le_mul_of_nonneg_right hc (sq_nonneg p.z)]
  have hw' := sq_lt_sq.mp hw
  rw [abs_of_pos (mul_pos hk h.z_pos)] at hw'
  unfold P Z
  rw [abs_mul, abs_of_pos h.W_pos, mul_left_comm k]
  exact mul_lt_mul_of_pos_left hw' h.W_pos

/-- Pair both blocks with (1,-1). Their combined residual spends the trace once. -/
theorem sum_residual (h : OuterFeasible p) :
    (a p + b p) * (Z p - P p) ≤ 1 / 5 + X p - T p := by
  have he : Endpoint p 1 := ⟨h.diag_one, h.det14_one, h.det23_one⟩
  have hsum : p.p14 1 + p.p23 1 =
      2 * ((a p + b p) * (Z p - P p) + T p - X p) -
        15 / 4 * (p.z + p.w) * p.y := by
    dsimp [ReducedPoint.p14, ReducedPoint.p23, a, b, Z, P, T, X]
    field_simp [h.W_pos.ne']
    ring
  linarith only [he.form14 1 (-1), he.form23 1 (-1), hsum,
    OuterFeasible.trace_eq (p := p) 1, sq_nonneg (p.z - p.y), sq_nonneg (p.w - p.y)]

/-- If the sum reaches L then both rotations exceed (L-1/4)/2.
The diagonal product bounds then contradict the joint residual. -/
private theorem sum_lt (h : OuterFeasible p) (hA : 0 < p.A) (hB : 0 < p.B)
    {L d : ℝ} (hL : 1 ≤ L) (hd : 0 ≤ d) (hgap : d ≤ Z p - P p)
    (hsep : 4 / 5 < ((L - 1 / 4) / 2) * (L * d - 1 / 5)) :
    a p + b p < L := by
  by_contra! hs
  obtain ⟨hl, hu⟩ := abs_lt.mp (h.rotation_diff_of_sum hA hB (hL.trans hs))
  let m := (L - 1 / 4) / 2
  have hm : 0 ≤ m := by dsimp [m]; linarith only [hL]
  have hx : 0 ≤ X p := (mul_pos h.W_pos (h.x_pos hA)).le
  have ht : T p ≤ 0 := (mul_neg_of_pos_of_neg h.W_pos (h.y_neg hB)).le
  have hxt : m * (X p - T p) ≤ 4 / 5 := by
    have ha : m ≤ a p := by dsimp [m]; linarith only [hl, hs]
    have hb : m ≤ b p := by dsimp [m]; linarith only [hu, hs]
    linarith only [h.α_eq_aX, h.β_eq_neg_bT, h.α_upper, h.β_upper,
      mul_le_mul_of_nonneg_right ha hx, mul_le_mul_of_nonpos_right hb ht]
  have hlt : L * d - 1 / 5 ≤ X p - T p := by
    linarith only [sum_residual h, mul_le_mul hs hgap hd (by linarith only [hL, hs])]
  exact hsep.not_ge ((mul_le_mul_of_nonneg_left hlt hm).trans hxt)

private theorem pair_lt (h : OuterFeasible p) (hA : 0 < p.A) (hB : 0 < p.B)
    {L M : ℝ} (hs : a p + b p < L) (hm : L + 1 / 4 ≤ 2 * M) (hm' : 1 ≤ M) :
    a p < M ∧ b p < M := by
  rcases le_total (a p + b p) 1 with hsmall | hlarge
  · constructor <;> linarith only [hsmall, h.a_pos hA, h.b_pos hB, hm']
  obtain ⟨hl, hu⟩ := abs_lt.mp (h.rotation_diff_of_sum hA hB hlarge)
  constructor <;> linarith only [hl, hu, hs, hm]

theorem rotation_200 (h : OuterFeasible p) (hA : 0 < p.A) (hB : 0 < p.B)
    (hJ : p.cost ≤ 200) : a p < 2 ∧ b p < 2 := by
  have hw := transverse_lt h (k := 5 / 8) (by norm_num) (by linarith only [hJ])
  have hd : 3 / 16 ≤ Z p - P p := by linarith only [h.Z_lower, (abs_lt.mp hw).2]
  have hs := sum_lt h hA hB (L := 15 / 4) (by norm_num) (by norm_num) hd (by norm_num)
  exact pair_lt h hA hB hs (by norm_num) (by norm_num)

theorem rotation_220 (h : OuterFeasible p) (hA : 0 < p.A) (hB : 0 < p.B)
    (hJ : p.cost ≤ 220) : a p < 9 / 4 ∧ b p < 9 / 4 := by
  have hw := transverse_lt h (k := 5 / 7) (by norm_num) (by linarith only [hJ])
  have hd : 1 / 7 ≤ Z p - P p := by linarith only [h.Z_lower, (abs_lt.mp hw).2]
  have hs := sum_lt h hA hB (L := 17 / 4) (by norm_num) (by norm_num) hd (by norm_num)
  exact pair_lt h hA hB hs (by norm_num) (by norm_num)

/-- The cutoff on the entire 231 sublevel needs no frequency bound. -/
theorem uniform_rotation_cutoff (h : OuterFeasible p) (hJ : p.cost ≤ 231) :
    |p.A / p.W| < 25 / 8 ∧ |p.B / p.W| < 25 / 8 := by
  have hf := h.fold_feasible
  have hw := transverse_lt hf (k := 4 / 5) (by norm_num)
    (by rw [signFold_cost]; linarith only [hJ])
  have hd : 1 / 10 ≤ Z (signFold p) - P (signFold p) := by
    linarith only [hf.Z_lower, (abs_lt.mp hw).2]
  have hs := sum_lt hf h.fold_A_pos h.fold_B_pos (L := 6) (by norm_num) (by norm_num)
    hd (by norm_num)
  have hp := pair_lt hf h.fold_A_pos h.fold_B_pos (M := 25 / 8) hs (by norm_num) (by norm_num)
  simpa only [a, b, signFold_A, signFold_B, signFold_W, abs_div, abs_of_pos h.W_pos] using hp

/-- The original frequency-dependent form for the finite search box. -/
theorem rotation_cutoff {R : ℝ} (h : OuterFeasible p) (hR : 1 ≤ R)
    (hWR : p.W ≤ R) (hJ : p.cost ≤ 231) :
    |p.A / p.W| < 11 * R ∧ |p.B / p.W| < 11 * R := by
  have hbound : 25 / 8 ≤ 11 * R := calc
    _ ≤ 11 * max 1 p.W := by linarith only [le_max_left (1 : ℝ) p.W]
    _ ≤ _ := mul_le_mul_of_nonneg_left (max_le hR hWR) (by norm_num)
  obtain ⟨ha, hb⟩ := uniform_rotation_cutoff h hJ
  exact ⟨ha.trans_le hbound, hb.trans_le hbound⟩

/-- The same cutoff in the scaled coordinates of the reduced pencil. -/
theorem scaled_rotation_cutoff {p : ReducedPoint} {R : ℝ}
    (h : OuterFeasible p) (hR : 1 ≤ R) (hWR : p.W ≤ R) (hJ : p.cost ≤ 231) :
    |p.A| < 11 * R ^ 2 ∧ |p.B| < 11 * R ^ 2 := by
  obtain ⟨ha, hb⟩ := rotation_cutoff h hR hWR hJ
  rw [abs_div, abs_of_pos h.W_pos] at ha hb
  have hRpos : 0 < R := by linarith only [hR]
  have hbound : 11 * R * p.W ≤ 11 * R ^ 2 := by
    simpa only [pow_two, mul_assoc] using
      mul_le_mul_of_nonneg_left hWR (show 0 ≤ 11 * R by positivity)
  exact ⟨((div_lt_iff₀ h.W_pos).mp ha).trans_le hbound,
    ((div_lt_iff₀ h.W_pos).mp hb).trans_le hbound⟩

end Mhd.RankOneKypRotationTail
