import Mhd.Frontiers.RankOneKypFeasibility

/-! A pointwise lower bound and a failed one-block exclusion for the rank-one KYP pencil. -/

namespace Mhd.RankOneKypLowerCertificates

noncomputable section

/-- Four entries of the projected storage, two scaled rotations, frequency and ratio. -/
structure ReducedPoint where
  x : ℝ
  z : ℝ
  w : ℝ
  y : ℝ
  A : ℝ
  B : ℝ
  W : ℝ
  ρ : ℝ

namespace ReducedPoint

variable (p : ReducedPoint)

def p1 (r : ℝ) := 4 * r * (p.W * p.z - p.A * p.x) - 1 - 15 / 4 * p.z ^ 2
def p2 (r : ℝ) := 4 * r * p.A * p.x - 1 - 15 / 4 * p.w ^ 2
def p3 (r : ℝ) := -4 * r * (p.W * p.z + p.B * p.y) + 7 / 5 - 15 / 4 * p.y ^ 2
def p4 (r : ℝ) := 4 * r * p.B * p.y + 7 / 5 - 15 / 4 * p.y ^ 2
def p14 (r : ℝ) := 2 * r * (p.B * p.z - p.A * p.w + p.W * p.y) - 15 / 4 * p.z * p.y
def p23 (r : ℝ) := 2 * r * (p.A * p.z - p.B * p.w - p.W * p.x) - 15 / 4 * p.w * p.y

def DiagonalFeasible (r : ℝ) : Prop :=
  0 ≤ p.p1 r ∧ 0 ≤ p.p2 r ∧ 0 ≤ p.p3 r ∧ 0 ≤ p.p4 r

def det14 (r : ℝ) := p.p1 r * p.p4 r - p.p14 r ^ 2
def det23 (r : ℝ) := p.p2 r * p.p3 r - p.p23 r ^ 2
def cost := 32 * p.W ^ 2 * p.ρ * (7 - 5 * p.ρ)
def rotationGap := p.W ^ 4 + 2 * p.W ^ 2 * (p.A ^ 2 + p.B ^ 2) - 35 * (p.A ^ 2 - p.B ^ 2) ^ 2

end ReducedPoint

open ReducedPoint

/-- Retaining the second square bounds the transverse entry relative to z. -/
theorem cost_directional_bound (p : ReducedPoint) (hρ : 1 ≤ p.ρ)
    (h₁ : p.DiagonalFeasible 1) (hρd : p.DiagonalFeasible p.ρ) :
    147 * (p.z ^ 2 + p.w ^ 2) < p.cost * p.z ^ 2 := by
  obtain ⟨d₁, d₂, d₃, d₄⟩ := h₁
  obtain ⟨_, _, d₃', d₄'⟩ := hρd
  simp only [p1, p2, p3, p4, mul_one] at d₁ d₂ d₃ d₄ d₃' d₄'
  let s := p.z ^ 2 + p.w ^ 2
  let e := p.y ^ 2
  let L := (2 + 15 / 4 * s) / 4
  let H := 7 / 10 - 15 / 8 * e
  let h := p.W * p.z
  let u := p.ρ * h
  have hL : 0 < L := by dsimp [L, s]; positivity
  have hLh : L ≤ h := by dsimp [L, s, h]; linarith only [d₁, d₂]
  have hhu : h ≤ u := by
    simpa [u] using mul_le_mul_of_nonneg_right hρ (hL.le.trans hLh)
  have huH : u ≤ H := by dsimp [u, h, H, e]; linarith only [d₃', d₄']
  have he : 0 < e := by
    apply sq_pos_of_ne_zero
    intro hy
    rw [hy] at d₃
    dsimp [L, h, s] at hLh
    nlinarith only [d₃, hLh, sq_nonneg p.z, sq_nonneg p.w]
  have htrace : 0 ≤ 16 / 75 - s - 2 * e := by
    dsimp [s, e]
    linarith only [d₁, d₂, d₃, d₄]
  have hendpoint : 0 < 32 * H * (7 * L - 5 * H) - 147 * s := by
    have hid : 32 * H * (7 * L - 5 * H) - 147 * s =
        e * (126 + (1575 / 4) * (16 / 75 - s - 2 * e) + 225 * e) := by
      dsimp [L, H]
      ring
    rw [hid]
    positivity
  have hu : 0 ≤ u := hL.le.trans (hLh.trans hhu)
  have hmono : 0 ≤ 5 * (u + H) - 7 * L := by linarith only [hL, hLh, hhu, huH]
  have hid : 32 * u * (7 * h - 5 * u) = p.cost * p.z ^ 2 := by
    dsimp [u, h, cost]
    ring
  rw [← hid]
  change 147 * s < _
  linarith only [hendpoint, mul_nonneg hu (sub_nonneg.mpr hLh),
    mul_nonneg (sub_nonneg.mpr huH) hmono]

/-- Both endpoints' four diagonal inequalities already force the strict lower bound.
The lower endpoint may coincide with the upper one. -/
theorem cost_gt_147_of_diagonals (p : ReducedPoint) (hρ : 1 ≤ p.ρ)
    (h₁ : p.DiagonalFeasible 1) (hρd : p.DiagonalFeasible p.ρ) : 147 < p.cost := by
  by_contra! hbad
  linarith only [cost_directional_bound p hρ h₁ hρd, sq_nonneg p.w,
    mul_le_mul_of_nonneg_right hbad (sq_nonneg p.z)]

open Matrix RankOneKypTraceGap

private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

/-- Extract the four projected entries. The off-diagonal entries of
`Q = U - (6/5)I` are the corresponding entries of `U`. -/
def ofStorage (U : Mat4) (a b W ρ : ℝ) : ReducedPoint :=
  ⟨U 0 1, U 0 2, U 1 3, U 2 3, W * a, W * b, W, ρ⟩

private theorem pencil_diagonal_relaxation {U : Mat4} {a b ω t : ℝ}
    (ht : 1 < t) (ht' : t ≤ 4 / 3) (hF : (pencil U a b ω t).PosSemidef) (i : Fin 4) :
    let Q := U - (6 / 5 : ℝ) • 1
    0 ≤ 2 * ω * (U * skew a b - skew a b * U) i i +
        (diagonal ![-1, -1, 7 / 5, 7 / 5] : Mat4) i i -
        15 / 4 * ((Q i 2) ^ 2 + (Q i 3) ^ 2) := by
  let Q := U - (6 / 5 : ℝ) • 1
  let C := 1 - (3 / 2 : ℝ) • U
  let top := diagonal (![1, 1, 0, 0] : Fin 4 → ℝ)
  let bot := diagonal (![0, 0, 1, 1] : Fin 4 → ℝ)
  have upper (D : Mat4) : (D * top * Dᵀ) i i = (D i 0) ^ 2 + (D i 1) ^ 2 := by
    rw [mul_apply]
    norm_num [top, mul_diagonal, Fin.sum_univ_four, cons_val_two, cons_val_three, sq]
  have lower (D : Mat4) : (D * bot * Dᵀ) i i = (D i 2) ^ 2 + (D i 3) ^ 2 := by
    rw [mul_apply]
    norm_num [bot, mul_diagonal, Fin.sum_univ_four, cons_val_two, cons_val_three, sq]
  have h := hF.diag_nonneg (i := i)
  change 0 ≤ 2 * ω * (U * skew a b - skew a b * U) i i +
      (diagonal ![-1, -1, 7 / 5, 7 / 5] : Mat4) i i -
      (15 / 4 * (Q * bot * Qᵀ) i i + (4 / 3 - t) / t * (U * top * Uᵀ) i i +
        (4 / 3 - t) / (t - 1) * (C * bot * Cᵀ) i i) at h
  rw [lower, upper, lower] at h
  have hα := div_nonneg (sub_nonneg.mpr ht') (show 0 ≤ t by linarith)
  have hβ := div_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr ht.le)
  change 0 ≤ _ + _ - 15 / 4 * ((Q i 2) ^ 2 + (Q i 3) ^ 2)
  linarith only [h, mul_nonneg hα (add_nonneg (sq_nonneg (U i 0)) (sq_nonneg (U i 1))),
    mul_nonneg hβ (add_nonneg (sq_nonneg (C i 2)) (sq_nonneg (C i 3)))]

/-- Every full feasible endpoint satisfies the four scalar diagonal inequalities. -/
theorem diagonals_of_pencil {U : Mat4} {a b W ρ r t : ℝ} (hU : U.IsSymm)
    (ht : 1 < t) (ht' : t ≤ 4 / 3) (hF : (pencil U a b (r * W) t).PosSemidef) :
    (ofStorage U a b W ρ).DiagonalFeasible r := by
  have h₀ := pencil_diagonal_relaxation ht ht' hF 0
  have h₁ := pencil_diagonal_relaxation ht ht' hF 1
  have h₂ := pencil_diagonal_relaxation ht ht' hF 2
  have h₃ := pencil_diagonal_relaxation ht ht' hF 3
  norm_num [skew, sub_apply, smul_apply, smul_eq_mul, one_apply, Fin.ext_iff, mul_apply,
    vecMul, dotProduct, Fin.sum_univ_four, cons_val_two, cons_val_three, hU.apply 0 1,
    hU.apply 0 2, hU.apply 2 3] at h₀ h₁ h₂ h₃
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [ofStorage, p1, p2, p3, p4]
  · nlinarith only [h₀, sq_nonneg (U 0 3)]
  · nlinarith only [h₁, sq_nonneg (U 1 2)]
  · nlinarith only [h₂, sq_nonneg (U 2 2 - 6 / 5)]
  · nlinarith only [h₃, sq_nonneg (U 3 3 - 6 / 5)]

/-- The strict objective bound applies to the original two pencils and to the finite
terminal face `t = 4/3`, including frequency collision. -/
theorem cost_gt_147_of_pencils {U : Mat4} {a b W ρ t : ℝ} (hU : U.IsSymm)
    (ht : 1 < t) (ht' : t ≤ 4 / 3) (hρ : 1 ≤ ρ)
    (hW : (pencil U a b W t).PosSemidef) (hV : (pencil U a b (ρ * W) t).PosSemidef) :
    147 < 32 * W ^ 2 * ρ * (7 - 5 * ρ) :=
  cost_gt_147_of_diagonals (ofStorage U a b W ρ) hρ
    (diagonals_of_pencil hU ht ht' (by simpa using hW)) (diagonals_of_pencil hU ht ht' hV)

/-- Exact input for the one-block test with the strict rotation inequality. -/
def oneBlockPoint : ReducedPoint :=
  ⟨423 / 2000, 3557 / 10000, 59 / 1250, -503 / 2500,
   299 / 250, 15471 / 10000, 7 / 4, 10001 / 10000⟩

/-- The physical storage matrix reconstructed from the four retained entries. -/
def storage (p : ReducedPoint) : Mat4 :=
  !![6 / 5, p.x, p.z, 0; p.x, 6 / 5, 0, p.w; p.z, 0, 6 / 5, p.y; 0, p.w, p.y, 6 / 5]

/-- In the four-entry storage model, the two principal blocks are the entire
terminal pencil. The only variable denominator in the reconstruction is `W`. -/
theorem terminal_pencil_eq_blocks (p : ReducedPoint) (hW : p.W ≠ 0) (r : ℝ) :
    pencil (storage p) (p.A / p.W) (p.B / p.W) (r * p.W) (4 / 3) =
      !![p.p1 r, 0, 0, p.p14 r; 0, p.p2 r, p.p23 r, 0;
         0, p.p23 r, p.p3 r, 0; p.p14 r, 0, 0, p.p4 r] := by
  let S := skew (p.A / p.W) (p.B / p.W)
  let Q := storage p - (6 / 5 : ℝ) • 1
  let D := diagonal (![0, 0, 1, 1] : Fin 4 → ℝ)
  have hterm : pencil (storage p) (p.A / p.W) (p.B / p.W) (r * p.W) (4 / 3) =
      (2 * (r * p.W)) • (storage p * S - S * storage p) +
      diagonal ![-1, -1, 7 / 5, 7 / 5] - (15 / 4 : ℝ) • (Q * D * Qᵀ) := by
    change _ - (_ + ((4 / 3 - 4 / 3) / (4 / 3) : ℝ) • _ +
      ((4 / 3 - 4 / 3) / (4 / 3 - 1) : ℝ) • _) = _
    simp
    rfl
  have hpen (i j : Fin 4) : (Q * D * Qᵀ) i j = Q i 2 * Q j 2 + Q i 3 * Q j 3 := by
    rw [mul_apply]
    norm_num [D, mul_diagonal, Fin.sum_univ_four, cons_val_two, cons_val_three]
  rw [hterm]
  ext i j
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, hpen]
  fin_cases i <;> fin_cases j <;>
    norm_num [S, Q, storage, skew, mul_apply, vecMul, dotProduct,
      Fin.sum_univ_four, sub_apply, add_apply, smul_apply, smul_eq_mul, one_apply,
      Fin.ext_iff, cons_val_two, cons_val_three, p1, p2, p3, p4, p14, p23] <;>
    field_simp [hW] <;> ring_nf <;> simp

/-- Both original storage inequalities are strict at the one-block counterexample. -/
theorem one_block_storage :
    (storage oneBlockPoint - (1 / 2 : ℝ) • 1).PosDef ∧
    ((2 : ℝ) • 1 - storage oneBlockPoint).PosDef := by
  have hU : (storage oneBlockPoint).IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  constructor
  · apply RankOneKypWitness.posDef_of_positive_minors (hU.sub (isSymm_one.smul _)) <;>
      norm_num [RankOneKypWitness.leadingMinor4, RankOneKypWitness.leadingMinor3,
        RankOneKypWitness.leadingMinor2, RankOneKypWitness.minor2, sub_apply, smul_apply,
        smul_eq_mul, one_apply, Fin.ext_iff, storage, oneBlockPoint, cons_val_two, cons_val_three]
  · apply RankOneKypWitness.posDef_of_positive_minors ((isSymm_one.smul _).sub hU) <;>
      norm_num [RankOneKypWitness.leadingMinor4, RankOneKypWitness.leadingMinor3,
        RankOneKypWitness.leadingMinor2, RankOneKypWitness.minor2, sub_apply, smul_apply,
        smul_eq_mul, one_apply, Fin.ext_iff, storage, oneBlockPoint, cons_val_two, cons_val_three]

/-- The second principal block and the rotation inequality hold at this sub-200
point. The omitted first determinant is strictly negative at both endpoints. -/
theorem one_block_sub_200 :
    let p := oneBlockPoint
    0 < p.W ∧ 1 < p.ρ ∧ p.ρ < 7 / 5 ∧
    p.cost = 1959705951 / 10000000 ∧ p.cost < 200 ∧
    p.rotationGap = 671371372153433 / 2000000000000000 ∧ 0 < p.rotationGap ∧
    p.DiagonalFeasible 1 ∧ p.DiagonalFeasible p.ρ ∧
    0 < p.det23 1 ∧ 0 < p.det23 p.ρ ∧ p.det14 1 < 0 ∧ p.det14 p.ρ < 0 := by
  norm_num [oneBlockPoint, cost, rotationGap, DiagonalFeasible, det14, det23,
    p1, p2, p3, p4, p14, p23]

/-- The direction `(1,0,0,-1)` has negative quadratic form in each full
terminal endpoint matrix of the one-block counterexample. -/
theorem one_block_fails_full_endpoint {r : ℝ} (hr : r = 1 ∨ r = oneBlockPoint.ρ) :
    ¬ (pencil (storage oneBlockPoint) (oneBlockPoint.A / oneBlockPoint.W)
      (oneBlockPoint.B / oneBlockPoint.W) (r * oneBlockPoint.W) (4 / 3)).PosSemidef := by
  rw [terminal_pencil_eq_blocks oneBlockPoint (by norm_num [oneBlockPoint]) r]
  intro hpos
  have hquad := hpos.dotProduct_mulVec_nonneg (![(1 : ℝ), 0, 0, -1] : Fin 4 → ℝ)
  rcases hr with rfl | rfl <;>
    norm_num [star_trivial, dotProduct, mulVec, Fin.sum_univ_four, cons_val_two,
      cons_val_three, oneBlockPoint, p1, p4, p14] at hquad

end

end Mhd.RankOneKypLowerCertificates
