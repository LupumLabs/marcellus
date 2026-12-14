import Mhd.Frontiers.RankOneKypOuterProjection

/-! The four-entry chart is exact for terminal existence, including singular endpoints. -/

namespace Mhd.RankOneKypSparseChart

open Matrix RankOneKypTraceGap RankOneKypLowerCertificates ReducedPoint
open RankOneKypOuterProjection RankOneKypRecoveryArcs

noncomputable section

/-- Separate minors retain the zero-pivot faces of both blocks. -/
structure Endpoint (p : ReducedPoint) (r : ℝ) : Prop where
  diagonal : p.DiagonalFeasible r
  block14 : 0 ≤ p.det14 r
  block23 : 0 ≤ p.det23 r

variable {p : ReducedPoint} {r : ℝ}

private theorem block_nonneg {a b d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (h : 0 ≤ a * d - b ^ 2) (u v : ℝ) :
    0 ≤ a * u ^ 2 + 2 * b * u * v + d * v ^ 2 := by
  rcases ha.eq_or_lt with ha | ha
  · subst a
    have hb : b = 0 := by nlinarith
    simpa [hb] using mul_nonneg hd (sq_nonneg v)
  apply nonneg_of_mul_nonneg_right _ ha
  linarith only [sq_nonneg (a * u + b * v), mul_nonneg h (sq_nonneg v)]

/-- The two diagonal signs are needed even when the determinant vanishes. -/
theorem block_iff {a b d : ℝ} :
    (0 ≤ a ∧ 0 ≤ d ∧ 0 ≤ a * d - b ^ 2) ↔
      ∀ u v : ℝ, 0 ≤ a * u ^ 2 + 2 * b * u * v + d * v ^ 2 := by
  constructor
  · rintro ⟨ha, hd, h⟩
    exact block_nonneg ha hd h
  intro h
  have ha : 0 ≤ a := by simpa using h 1 0
  have hd : 0 ≤ d := by simpa using h 0 1
  refine ⟨ha, hd, ?_⟩
  rcases ha.eq_or_lt with ha | ha
  · subst a
    linarith only [h (-(d + 1)) b, mul_nonneg hd (sq_nonneg b)]
  apply nonneg_of_mul_nonneg_right _ ha
  linarith only [h (-b) a]

theorem Endpoint.form14 (h : Endpoint p r) (u v : ℝ) :
    0 ≤ p.p1 r * u ^ 2 + 2 * p.p14 r * u * v + p.p4 r * v ^ 2 :=
  block_nonneg h.diagonal.1 h.diagonal.2.2.2 h.block14 u v

theorem Endpoint.form23 (h : Endpoint p r) (u v : ℝ) :
    0 ≤ p.p2 r * u ^ 2 + 2 * p.p23 r * u * v + p.p3 r * v ^ 2 :=
  block_nonneg h.diagonal.2.1 h.diagonal.2.2.1 h.block23 u v

def normSq (p : ReducedPoint) := p.x ^ 2 + p.z ^ 2 + p.w ^ 2 + p.y ^ 2

/-- Test the pencil on the four columns of centered storage. The commutator
cancels in the sum and the Gram penalty controls the squared trace term. -/
theorem Endpoint.norm_bound (h : Endpoint p r) : normSq p ≤ 16 / 75 := by
  let t := p.z ^ 2 + p.w ^ 2 + 2 * p.y ^ 2
  have ht : t ≤ 16 / 75 := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h.diagonal
    dsimp [t, p1, p2, p3, p4] at *
    linarith only [h₁, h₂, h₃, h₄]
  have hf : normSq p ≤ 6 / 5 * t - 15 / 16 * t ^ 2 := by
    have hcols := add_nonneg (add_nonneg (h.form23 p.x p.z) (h.form23 p.w p.y))
      (add_nonneg (h.form14 p.x p.w) (h.form14 p.z p.y))
    dsimp [t, normSq, p1, p2, p3, p4, p14, p23] at hcols ⊢
    linarith only [hcols, sq_nonneg (p.x * p.z + p.w * p.y),
      sq_nonneg (p.x * p.w + p.z * p.y), sq_nonneg (p.z ^ 2 - p.w ^ 2)]
  linarith only [hf, ht, sq_nonneg (t - 16 / 75)]

theorem Endpoint.pencil_psd (h : Endpoint p r) (hW : 0 < p.W) :
    (pencil (storage p) (p.A / p.W) (p.B / p.W) (r * p.W) (4 / 3)).PosSemidef := by
  rw [terminal_pencil_eq_blocks p hW.ne']
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · apply isHermitian_iff_isSymm.mpr
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro v
    simp [star_trivial, dotProduct, mulVec, Fin.sum_univ_four, cons_val_two, cons_val_three]
    linarith only [h.form14 (v 0) (v 3), h.form23 (v 1) (v 2)]

private theorem storage_form (p : ReducedPoint) (hf : normSq p ≤ 16 / 75)
    (u v s t : ℝ) :
    0 ≤ (u ^ 2 + v ^ 2 + s ^ 2 + t ^ 2) / 2 +
      2 * (u * (p.x * v + p.z * s) + t * (p.w * v + p.y * s)) := by
  have hb := mul_nonneg (sub_nonneg.mpr (show normSq p ≤ 1 / 4 by linarith))
    (add_nonneg (sq_nonneg v) (sq_nonneg s))
  unfold normSq at hb
  linarith only [hb, sq_nonneg (u + 2 * (p.x * v + p.z * s)),
    sq_nonneg (t + 2 * (p.w * v + p.y * s)), sq_nonneg (p.x * s - p.z * v),
    sq_nonneg (p.w * s - p.y * v)]

private theorem sum_pos (v : Fin 4 → ℝ) (hv : v ≠ 0) :
    0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  by_contra! h
  apply hv
  ext i
  fin_cases i <;> simp <;>
    nlinarith only [h, sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]

/-- One endpoint already places the reconstructed storage strictly inside both walls. -/
theorem Endpoint.strict_storage (h : Endpoint p r) :
    (storage p - (1 / 2 : ℝ) • 1).PosDef ∧ ((2 : ℝ) • 1 - storage p).PosDef := by
  have hs : (storage p).IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  constructor
  · apply PosDef.of_dotProduct_mulVec_pos
      (isHermitian_iff_isSymm.mpr (hs.sub (isSymm_one.smul _)))
    intro v hv
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp [storage, star_trivial, dotProduct, Fin.sum_univ_four,
      cons_val_two, cons_val_three]
    linarith only [sum_pos v hv, storage_form p h.norm_bound (v 0) (v 1) (v 2) (v 3)]
  · apply PosDef.of_dotProduct_mulVec_pos
      (isHermitian_iff_isSymm.mpr ((isSymm_one.smul _).sub hs))
    intro v hv
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp [storage, star_trivial, dotProduct, Fin.sum_univ_four,
      cons_val_two, cons_val_three]
    linarith only [sum_pos v hv, storage_form p h.norm_bound (-(v 0)) (v 1) (v 2) (-(v 3))]

/-- No storage cutoff, rotation guard or positive block pivot is required as input. -/
theorem terminal_of_endpoints (hW : 0 < p.W) (hl : 1 ≤ p.ρ) (hu : p.ρ < 7 / 5)
    (h₁ : Endpoint p 1) (hρ : Endpoint p p.ρ) :
    TerminalFeasible (storage p) (p.A / p.W) (p.B / p.W) p.W p.ρ := by
  obtain ⟨lo, hi⟩ := h₁.strict_storage
  exact ⟨hW, hl, hu, lo.posSemidef, hi.posSemidef, by simpa using h₁.pencil_psd hW,
    by simpa only [mul_comm p.ρ] using hρ.pencil_psd hW⟩

/-- Projection and reconstruction preserve the same physical scalars, hence the cost. -/
theorem terminal_exists_iff (a b W ρ : ℝ) :
    (∃ U, TerminalFeasible U a b W ρ) ↔
    0 < W ∧ 1 ≤ ρ ∧ ρ < 7 / 5 ∧ ∃ x z w y : ℝ,
      let q : ReducedPoint := ⟨x, z, w, y, W * a, W * b, W, ρ⟩
      Endpoint q 1 ∧ Endpoint q ρ := by
  constructor
  · rintro ⟨U, h⟩
    have ho := outer_of_terminal h
    exact ⟨h.w_pos, h.rho_lower, h.rho_upper, U 0 1, U 0 2, U 1 3, U 2 3,
      ⟨ho.diag_one, ho.det14_one, ho.det23_one⟩, ⟨ho.diag_rho, ho.det14_rho, ho.det23_rho⟩⟩
  · rintro ⟨hW, hl, hu, x, z, w, y, h₁, hρ⟩
    let q : ReducedPoint := ⟨x, z, w, y, W * a, W * b, W, ρ⟩
    refine ⟨storage q, ?_⟩
    simpa [q, hW.ne'] using terminal_of_endpoints (p := q) hW hl hu h₁ hρ

end
end Mhd.RankOneKypSparseChart
