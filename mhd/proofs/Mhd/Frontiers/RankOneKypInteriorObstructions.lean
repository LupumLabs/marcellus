import Mhd.Frontiers.RankOneKypCostSaturation

/-! Exact controls for sparse witnesses, scale reconstruction and cost saturation. -/

namespace Mhd.RankOneKypInteriorObstructions

open RankOneKypLowerCertificates ReducedPoint RankOneKypSparseChart
open RankOneKypRecoveryArcs RankOneKypTraceGap

noncomputable section

/-- A finite cost-200 point passes the upper endpoint. The two negative
lower determinants have positive product and both fit a 10⁻⁶ tolerance. -/
theorem tolerance_false_positive :
    ∃ p : ReducedPoint, 9449 < p.W ∧ p.W < 9450 ∧ 1 < p.ρ ∧ p.ρ < 7 / 5 ∧
      p.cost = 200 ∧ 0 < p.rotationGap ∧ Endpoint p p.ρ ∧
      -1 / 10 ^ 6 < p.p1 1 ∧ p.p1 1 < 0 ∧ -1 / 10 ^ 6 < p.p2 1 ∧ p.p2 1 < 0 ∧
      -1 / 10 ^ 6 < p.det14 1 ∧ p.det14 1 < 0 ∧ -1 / 10 ^ 6 < p.det23 1 ∧ p.det23 1 < 0 ∧
      0 < p.det14 1 * p.det23 1 ∧ ¬ Endpoint p 1 := by
  let W : ℝ := Real.sqrt (12500000000000000 / 139999999)
  have hw : 0 < W := by unfold W; positivity
  have hq : W ^ 2 = 12500000000000000 / 139999999 := Real.sq_sqrt (by norm_num)
  let p : ReducedPoint := ⟨1 / (4 * W), 1 / (2 * W), 1 / (4 * W), -1 / (4 * W),
    W, W, W, 139999999 / 100000000⟩
  let γ : ℝ := 419999997 / 10 ^ 16
  have entries (r : ℝ) :
      p.p1 r = r - 1 - γ / 4 ∧ p.p2 r = r - 1 - γ / 16 ∧
      p.p3 r = 7 / 5 - r - γ / 16 ∧ p.p4 r = 7 / 5 - r - γ / 16 ∧
      p.p14 r = γ / 8 ∧ p.p23 r = γ / 16 := by
    dsimp [p, p1, p2, p3, p4, p14, p23, γ]
    repeat' first | constructor | (field_simp; ring_nf; rw [hq]; ring)
  obtain ⟨a, b, c, d, e, f⟩ := entries 1
  obtain ⟨a', b', c', d', e', f'⟩ := entries p.ρ
  refine ⟨p, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · change 9449 < W
    nlinarith
  · change W < 9450
    nlinarith
  · norm_num [p]
  · norm_num [p]
  · norm_num [cost, p, hq]
  · simp [rotationGap, p]
    positivity
  · simp only [DiagonalFeasible, a', b', c', d']
    norm_num [p, γ]
  · simp only [det14, a', d', e']
    norm_num [p, γ]
  · simp only [det23, b', c', f']
    norm_num [p, γ]
  · have hn : ¬ Endpoint p 1 := fun h => (show p.p1 1 < 0 by rw [a]; norm_num [γ]).not_ge
      h.diagonal.1
    norm_num [hn, det14, det23, a, b, c, d, e, f, γ]

/-- At cost 245 both pencils vanish. Requiring even one positive pivot
would discard a genuine terminal point with strict storage. -/
theorem zero_pivot_witness :
    ∃ p : ReducedPoint, p.cost = 245 ∧ p.ρ = 1 ∧ Endpoint p 1 ∧
      TerminalFeasible (storage p) (p.A / p.W) (p.B / p.W) p.W p.ρ ∧
      pencil (storage p) (p.A / p.W) (p.B / p.W) p.W (4 / 3) = 0 := by
  let x := Real.sqrt (4 / 105)
  let z := Real.sqrt (4 / 45)
  let y := -Real.sqrt (14 / 225)
  have hx : x ^ 2 = 4 / 105 := Real.sq_sqrt (by norm_num)
  have hz : z ^ 2 = 4 / 45 := Real.sq_sqrt (by norm_num)
  have hy : y ^ 2 = 14 / 225 := by unfold y; rw [neg_sq, Real.sq_sqrt (by norm_num)]
  let p : ReducedPoint := ⟨x, z, 0, y, 105 / 16 * x, -75 / 16 * y, 105 / 16 * z, 1⟩
  have hW : 0 < p.W := by dsimp [p, z]; positivity
  have entries : p.p1 1 = 0 ∧ p.p2 1 = 0 ∧ p.p3 1 = 0 ∧ p.p4 1 = 0 ∧
      p.p14 1 = 0 ∧ p.p23 1 = 0 := by
    dsimp [p, p1, p2, p3, p4, p14, p23]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [hx, hz, hy]
  obtain ⟨a, b, c, d, e, f⟩ := entries
  have h : Endpoint p 1 := by
    constructor <;> simp [DiagonalFeasible, det14, det23, a, b, c, d, e, f]
  refine ⟨p, ?_, rfl, h, terminal_of_endpoints hW le_rfl (by norm_num [p]) h h, ?_⟩
  · norm_num [p, cost, mul_pow, hz]
  · have eq := terminal_pencil_eq_blocks p hW.ne' 1
    rw [one_mul, a, b, c, d, e, f] at eq
    rw [eq]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

open RankOneKypSparseLift RankOneKypCostSaturation RankOneKypOuterProjection

def scaleZeroCandidate : ScaledStorage := ⟨1 / 4, 1 / 2, 1 / 4, -1 / 4⟩

/-- Total division at q = 0 can make both Schur tests pass while the lift fails. -/
theorem zero_scale_false_positive :
    scaleZeroCandidate.tests 1 1 1 (15 / 4 / 0) ∧ ¬ scaleZeroCandidate.lifted 1 1 1 0 := by
  constructor
  · norm_num [scaleZeroCandidate, ScaledStorage.tests, ScaledStorage.block14, ScaledStorage.block23,
      Block.passes]
  · intro h
    linarith only [h.scale_lower]

/-- Closing the ratio interval adds a polynomial root at which no frequency
can have the intended positive cost. -/
theorem closed_ratio_false_positive :
    At200 scaleZeroCandidate 1 1 (7 / 5) ∧ ∀ W : ℝ, 32 * W ^ 2 * (7 / 5) * (7 - 5 * (7 / 5)) ≠ 200 := by
  norm_num [At200, scaleZeroCandidate, ScaledStorage.tests, ScaledStorage.block14, ScaledStorage.block23,
    Block.passes, penalty200]

/-- Raising the frequency while holding physical storage fixed fails at
every larger frequency, even though the same scaled storage remains feasible. -/
theorem fixed_storage_obstruction :
    ∃ U a b W, TerminalFeasible U a b W 1 ∧ 64 * W ^ 2 = 245 ∧
      ∀ W' > W, ¬ TerminalFeasible U a b W' 1 ∧
        Feasible (ScaledStorage.encode (ofStorage U a b W 1)) a b 1 (W' ^ 2) := by
  obtain ⟨p, hc, hr, _, hf, hz⟩ := zero_pivot_witness
  rw [hr] at hf
  have hw := hf.w_pos
  have hcost : 64 * p.W ^ 2 = 245 := by
    rw [cost, hr] at hc
    linarith only [hc]
  refine ⟨_, _, _, _, hf, hcost, ?_⟩
  intro W' hW'
  refine ⟨?_, (lift_terminal hf).mono (by nlinarith only [hw, hW'])⟩
  intro hbad
  have he := terminal_pencil_eq_blocks p hw.ne' 1
  rw [one_mul, hz] at he
  have h₃ : p.p3 1 = 0 := congrArg (fun M => M 2 2) he.symm
  have h₄ : p.p4 1 = 0 := congrArg (fun M => M 3 3) he.symm
  have hz' : 0 < p.z := (outer_of_terminal hf).z_pos
  have hsum : 4 * 1 * (W' * p.z) ≤ 14 / 5 - 2 * (15 / 4) * p.y ^ 2 :=
    (outer_of_terminal hbad).bottom_diagonal_sum
  unfold p3 at h₃
  unfold p4 at h₄
  linarith only [h₃, h₄, hsum, mul_pos (sub_pos.mpr hW') hz']

end
end Mhd.RankOneKypInteriorObstructions
