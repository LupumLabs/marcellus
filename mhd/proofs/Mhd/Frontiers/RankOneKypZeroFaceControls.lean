import Mhd.Frontiers.RankOneKypZeroFace

/-! Exact counterexamples to dropping the endpoint guards in the zero-face bound. -/

namespace Mhd.RankOneKypZeroFaceControls

open RankOneKypLowerCertificates ReducedPoint RankOneKypCollisionBase
open RankOneKypTransverse RankOneKypSparseChart RankOneKypZeroFace

noncomputable section

/-- Moving the upper endpoint alone drops the cost to 147 while the entire
lower endpoint remains feasible. The fourth upper diagonal becomes negative. -/
theorem without_upper_diagonals (r : Root) :
    ∃ p : ReducedPoint, 0 < p.W ∧ 0 < p.A ∧ 0 < p.B ∧
      1 < p.ρ ∧ p.ρ < 7 / 5 ∧ Endpoint p 1 ∧ traceSlack p = 0 ∧
      p.p4 p.ρ = -7 / 30 ∧ ¬ p.DiagonalFeasible p.ρ ∧ p.cost = 147 ∧ p.cost < r.point.cost := by
  let p : ReducedPoint := { boundary with ρ := 6 / 5 }
  obtain ⟨h, ha, hb, ht, _⟩ := (boundary_iff (p := boundary)).mpr rfl
  have he : Endpoint p 1 := ⟨h.diag_one, h.det14_one, h.det23_one⟩
  have hc : p.cost = 147 := by
    have hj := boundary_attains.2.2.2.2
    change 32 * boundary.W ^ 2 * 1 * (7 - 5 * 1) = 245 at hj
    dsimp only [p, cost]
    linarith only [hj]
  have hf : p.p4 p.ρ = -7 / 30 := by
    dsimp only [p, p4, boundary]
    linarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14 / 225)]
  refine ⟨p, h.W_pos, ha, hb, by norm_num [p], by norm_num [p], he, ht, hf, ?_, hc, ?_⟩
  · intro hd
    linarith only [hd.2.2.2, hf]
  · linarith only [hc, r.cost_bounds.1]

/-- At cost 169 both endpoint diagonals pass and block 23 vanishes.
Block 14 has determinant -128/75 despite having two zero diagonals. -/
theorem without_det14 (r : Root) :
    ∃ p : ReducedPoint, 0 < p.W ∧ 0 < p.A ∧ 0 < p.B ∧
      p.ρ = 1 ∧ p.DiagonalFeasible 1 ∧ traceSlack p = 0 ∧
      0 ≤ p.det23 1 ∧ p.det14 1 < 0 ∧ p.cost = 169 ∧ p.cost < r.point.cost := by
  let A := Real.sqrt (65 / 64)
  let y := -Real.sqrt (2 / 75)
  let p : ReducedPoint := ⟨16 / 65 * A, 2 / 5, 0, y, A, -195 / 16 * y, 13 / 8, 1⟩
  have ha : A ^ 2 = 65 / 64 := Real.sq_sqrt (by norm_num)
  have hy : y ^ 2 = 2 / 75 := by dsimp only [y]; rw [neg_sq, Real.sq_sqrt (by norm_num)]
  have he : p.p1 1 = 0 ∧ p.p2 1 = 0 ∧ p.p3 1 = 0 ∧ p.p4 1 = 0 ∧ p.p23 1 = 0 := by
    dsimp only [p, p1, p2, p3, p4, p23]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [ha, hy]
  obtain ⟨e₁, e₂, e₃, e₄, e⟩ := he
  have hc : p.cost = 169 := by norm_num [cost, p]
  have hf : p.det14 1 = -128 / 75 := by
    have ho : p.p14 1 = -8 * y := by dsimp only [p, p14]; ring
    rw [det14, e₁, ho, mul_pow, hy, zero_mul]
    norm_num
  refine ⟨p, by norm_num [p], ?_, ?_, rfl, ?_, ?_, ?_, ?_, hc, ?_⟩
  · dsimp only [p, A]
    positivity
  · dsimp only [p, y]
    ring_nf
    positivity
  · simp [DiagonalFeasible, e₁, e₂, e₃, e₄]
  · dsimp only [traceSlack, p]
    linarith only [hy]
  · simp [det23, e₂, e]
  · linarith only [hf]
  · linarith only [hc, r.cost_bounds.1]

/-- At cost 225 the diagonals and the entire 14 block vanish. This time
the missing 23 off-diagonal is a strictly positive multiple of √2. -/
theorem without_det23 (r : Root) :
    ∃ p : ReducedPoint, 0 < p.W ∧ 0 < p.A ∧ 0 < p.B ∧
      p.ρ = 1 ∧ p.DiagonalFeasible 1 ∧ traceSlack p = 0 ∧
      0 ≤ p.det14 1 ∧ p.det23 1 < 0 ∧ p.cost = 225 ∧ p.cost < r.point.cost := by
  let u := Real.sqrt 2
  let y := -Real.sqrt (4 / 75)
  let p : ReducedPoint :=
    ⟨254 / 2625 * u, 8 / 25, -u / 5 * y, y, 21 / 16 * u, -45 / 8 * y, 15 / 8, 1⟩
  have hu : u ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hy : y ^ 2 = 4 / 75 := by dsimp only [y]; rw [neg_sq, Real.sq_sqrt (by norm_num)]
  have hw : p.w ^ 2 = 8 / 1875 := by
    dsimp only [p]
    rw [mul_pow, div_pow, neg_sq, hu, hy]
    norm_num
  have he : p.p1 1 = 0 ∧ p.p2 1 = 0 ∧ p.p3 1 = 0 ∧ p.p4 1 = 0 ∧ p.p14 1 = 0 := by
    dsimp only [p1, p2, p3, p4, p14]
    rw [hw]
    dsimp only [p]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [hu, hy, congrArg (fun x => x * y) hu]
  obtain ⟨e₁, e₂, e₃, e₄, e⟩ := he
  have hc : p.cost = 225 := by norm_num [cost, p]
  have ho : p.p23 1 = 139 / 350 * u := by
    dsimp only [p, p23]
    linear_combination -3 / 2 * u * hy
  refine ⟨p, by norm_num [p], ?_, ?_, rfl, ?_, ?_, ?_, ?_, hc, ?_⟩
  · dsimp only [p, u]
    positivity
  · dsimp only [p, y]
    ring_nf
    positivity
  · simp [DiagonalFeasible, e₁, e₂, e₃, e₄]
  · rw [traceSlack, hw]
    dsimp only [p]
    linarith only [hy]
  · simp [det14, e₁, e]
  · rw [det23, e₂, ho, mul_pow, hu, zero_mul]
    norm_num
  · linarith only [hc, r.cost_bounds.1]

end
end Mhd.RankOneKypZeroFaceControls
