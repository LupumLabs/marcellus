import Mhd.Frontiers.HallModalStorage

/-! Independent modal storage at every nonnegative Hall contrast. The two
multipliers use a single scale. A repeated multiplier requires just one choice. -/

namespace Mhd.HallContrast

open Matrix RankOneKypRecoveryBounds

noncomputable section

/-- The matrix may depend on the distinct magnetic multiplier. -/
def Separate (strict : Bool) (c l : ℝ) : Prop :=
  0 < l ∧ ∀ r, r = 1 ∨ r = ratio c →
    ∃ U : Mat4, U.IsSymm ∧ (U - (1/2 : ℝ) • 1).PosDef ∧
      ((2 : ℝ) • 1 - U).PosDef ∧ Accepted strict (residual U r l)

theorem Common.separate {s : Bool} {c l : ℝ} (h : Common s c l) : Separate s c l := by
  obtain ⟨hl, U, hU, hlo, hhi, h₁, h₂⟩ := h
  refine ⟨hl, fun r hr => ⟨U, hU, hlo, hhi, ?_⟩⟩
  rcases hr with rfl | rfl
  · exact h₁
  · exact h₂

/-- Both unpenalized blocks are congruent to `I/5`. -/
def individual (r : ℝ) : Design := ⟨3/10, -3/10, 3/(5*r), 3*r/10⟩

/-- Squared Frobenius norm of the off-diagonal two-by-two matrix at unit scale. -/
def energy (r : ℝ) : ℝ := 6/25 + (4/(5*r))^2 + (4/(5*r)-3*r/10)^2

theorem energy_eq {r : ℝ} (hr : r ≠ 0) :
    energy r = 9*r^2/100 + 32/(25*r^2) - 6/25 := by
  unfold energy
  field_simp
  ring

theorem individual_normSq (r ε : ℝ) :
    normSq (individual r) ε = 2*ε*energy r := by
  unfold normSq individual energy
  ring

theorem individual_left {r : ℝ} (hr : r ≠ 0) (ε : ℝ) :
    left (individual r) r ε =
      Block.penalize ⟨1/5, 1/15, 0⟩ ε (4/(5*r)) (-1/5) := by
  unfold left individual
  congr 1
  · congr 1 <;> dsimp only <;> field_simp <;> ring
  · dsimp only
    ring
  · norm_num

theorem individual_right {r : ℝ} (hr : r ≠ 0) (ε : ℝ) :
    right (individual r) r ε =
      Block.penalize ⟨1/5, 1/15, 0⟩ ε (4/(5*r)-3*r/10) (-1/5) := by
  unfold right individual
  congr 1
  · congr 1 <;> dsimp only <;> field_simp <;> ring
  · dsimp only
    ring
  · norm_num

private theorem individual_block {ε z : ℝ} (he : 0 ≤ ε)
    (hb : ε * (z^2 + 3/25) < 4/75) :
    (Block.penalize ⟨1/5, 1/15, 0⟩ ε z (-1/5)).Strict := by
  unfold Block.Strict Block.penalize
  constructor <;> dsimp only <;> linarith only [he, hb]

/-- A single multiplier admits the explicit design as soon as the scaled
energy is below the strict residual budget. -/
theorem individual_storage {r l : ℝ} (hr : r ≠ 0) (hl : 0 < l)
    (hb : 75/4 * energy r < l^2) :
    let U := sparse (individual r) l
    U.IsSymm ∧ (U - (1/2 : ℝ) • 1).PosDef ∧
      ((2 : ℝ) • 1 - U).PosDef ∧ (residual U r l).PosDef := by
  have he : 0 ≤ (l^2)⁻¹ := by positivity
  have hm : (l^2)⁻¹ * energy r < 4/75 := by
    rw [← div_eq_inv_mul, div_lt_iff₀ (sq_pos_of_pos hl)]
    linarith only [hb]
  have hn : normSq (individual r) (l^2)⁻¹ < (7/10 : ℝ)^2 := by
    rw [individual_normSq]
    linarith only [hm]
  obtain ⟨hlo, hhi⟩ := sparse_bounds hl.ne' hn
  refine ⟨sparse_symm .., hlo, hhi, sparse_posDef hl.ne' ?_ ?_⟩
  · rw [individual_left hr]
    apply individual_block he
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ he) hm
    unfold energy
    linarith only [sq_nonneg (4/(5*r)-3*r/10)]
  · rw [individual_right hr]
    apply individual_block he
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ he) hm
    unfold energy
    linarith only [sq_nonneg (4/(5*r))]

theorem energy_bound {r l : ℝ} (hr : 1 ≤ r) (hl : 5*r ≤ l) :
    75/4 * energy r < l^2 := by
  have hp : 0 < r := by linarith
  have hs : 1 ≤ r^2 := by nlinarith only [hr, sq_nonneg (r-1)]
  have hd : 32/(25*r^2) ≤ 32/25 := by
    rw [div_le_iff₀ (by positivity : 0 < 25*r^2)]
    linarith only [hs]
  rw [energy_eq hp.ne']
  nlinarith only [hd, hs, pow_le_pow_left₀ (by positivity : 0 ≤ 5*r) hl 2]

/-- An explicit sufficient scale valid for all finite nonnegative contrasts. -/
theorem separate_of_scale {c l : ℝ} (hc : 0 ≤ c) (hl : 5 * ratio c ≤ l) :
    Separate true c l := by
  have hR : 1 ≤ ratio c := by unfold ratio; linarith
  have hp : 0 < l := by linarith only [hR, hl]
  refine ⟨hp, fun r hr => ⟨sparse (individual r) l, ?_⟩⟩
  have hb : 1 ≤ r ∧ 5*r ≤ l := by
    rcases hr with rfl | rfl <;> constructor <;> linarith only [hl, hR]
  exact individual_storage (by linarith only [hb.1]) hp (energy_bound hb.1 hb.2)

theorem separate_of_contrast {c : ℝ} (hc : 0 ≤ c) : ∃ l, Separate true c l :=
  ⟨5 * ratio c, separate_of_scale hc le_rfl⟩

theorem separate_one : Separate true 1 16 :=
  separate_of_scale (by norm_num) (by norm_num [ratio])

/-- Projection onto the entries interchanging the two parity classes,
followed by restoration of the storage center. -/
def oddProjection (U : Mat4) : Mat4 :=
  let D : Mat4 := diagonal ![1, -1, -1, 1]
  (6/5 : ℝ) • 1 + (1/2 : ℝ) • (U - D * U * D)

theorem oddProjection_eq {U : Mat4} (hU : U.IsSymm) {l : ℝ} (hl : l ≠ 0) :
    oddProjection U = sparse (normalize U l) l := by
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  let M : Mat4 := !![6/5, U 0 1, U 0 2, 0; U 0 1, 6/5, 0, U 1 3;
    U 0 2, 0, 6/5, U 2 3; 0, U 1 3, U 2 3, 6/5]
  have hM : oddProjection U = M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [M, oddProjection, diagonal_mul, mul_diagonal, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, one_apply, Fin.ext_iff, cons_val_two, cons_val_three,
        hU.apply 0 1, hU.apply 0 2, hU.apply 1 3, hU.apply 2 3] <;>
      ring_nf <;> first | rfl | exact hU.apply _ _
  rw [hM]
  have hx (x : ℝ) : 2 * (Real.sqrt 3/2*l*x)/(Real.sqrt 3*l) = x := by field_simp
  have hz (z : ℝ) : 4 * (3*l/4*z)/(3*l) = z := by field_simp
  have hw (z w : ℝ) : (4 * (3*l/4*z)/3-l*(z-w))/l = w := by field_simp; ring
  simp only [sparse, normalize, hx, hz, hw]
  rfl

private theorem parity_average (F : Mat4) (q : Fin 4 → ℝ) :
    let dq := ![q 0, -q 1, -q 2, q 3]
    let a := ![q 0, 0, 0, q 3]
    let b := ![0, q 1, q 2, 0]
    (star q ⬝ᵥ (F *ᵥ q) + star dq ⬝ᵥ (F *ᵥ dq)) / 2 =
      star a ⬝ᵥ (F *ᵥ a) + star b ⬝ᵥ (F *ᵥ b) := by
  norm_num [star_trivial, dotProduct, mulVec, Fin.sum_univ_four, cons_val_two, cons_val_three]
  ring

/-- The odd-projection identity tested on every vector. The two added squares
are the entries of the discarded even storage in the penalized coordinates. -/
theorem oddProjection_residual {U : Mat4} (hU : U.IsSymm) {l : ℝ} (hl : l ≠ 0)
    (r : ℝ) (q : Fin 4 → ℝ) :
    let F := residual U r l
    let dq := ![q 0, -q 1, -q 2, q 3]
    star q ⬝ᵥ (residual (oddProjection U) r l *ᵥ q) =
      (star q ⬝ᵥ (F *ᵥ q) + star dq ⬝ᵥ (F *ᵥ dq)) / 2 +
      15/4 * ((U 0 3 * q 0 + (U 3 3 - 6/5)*q 3)^2 +
        (U 1 2 * q 1 + (U 2 2 - 6/5)*q 2)^2) := by
  dsimp only
  rw [oddProjection_eq hU hl, sparse_eval _ _ hl, left_test hU hl, right_test hU hl,
    parity_average]
  ring

/-- The storage interval is recovered from the *residuals* of the full
matrix. Neither bound on the input matrix is needed. -/
theorem oddProjection_bounds {U : Mat4} (hU : U.IsSymm) {c l : ℝ} (hl : 0 < l)
    (h₁ : (residual U 1 l).PosSemidef) (h₂ : (residual U (ratio c) l).PosSemidef) :
    (oddProjection U - (1/2 : ℝ) • 1).PosDef ∧ ((2 : ℝ) • 1 - oddProjection U).PosDef := by
  have hn : l ≠ 0 := by linarith
  obtain ⟨ha, hb⟩ := weak_blocks hU hn h₁
  have hw : Weak (normalize U l) c (l^2)⁻¹ := ⟨ha, hb, weak_blocks hU hn h₂⟩
  rw [oddProjection_eq hU hn]
  exact sparse_bounds hn (hw.uniform_small (inv_nonneg.mpr (sq_nonneg l)))

open RankOneKypWitness in
/-- Bounds alone permit a projected eigenvalue of `12/25`. The original
matrix is strictly admissible for the interval. No residual test is assumed. -/
theorem projection_bounds_counterexample :
    ∃ U : Mat4, U.IsSymm ∧ (U - (1/2 : ℝ) • 1).PosDef ∧
      ((2 : ℝ) • 1 - U).PosDef ∧ ¬(oddProjection U - (1/2 : ℝ) • 1).PosSemidef := by
  let U : Mat4 := !![5/4, 18/25, 0, 0; 18/25, 5/4, 0, 0;
    0, 0, 5/4, 0; 0, 0, 0, 5/4]
  have hU : U.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨U, hU, ?_, ?_, ?_⟩
  · apply posDef_of_positive_minors (hU.sub (isSymm_one.smul _)) <;>
      norm_num [leadingMinor4, leadingMinor3, leadingMinor2, minor2, Matrix.sub_apply,
        Matrix.smul_apply, one_apply, Fin.ext_iff, U, cons_val_two, cons_val_three]
  · apply posDef_of_positive_minors ((isSymm_one.smul _).sub hU) <;>
      norm_num [leadingMinor4, leadingMinor3, leadingMinor2, minor2, Matrix.sub_apply,
        Matrix.smul_apply, one_apply, Fin.ext_iff, U, cons_val_two, cons_val_three]
  · intro h
    have ht := h.dotProduct_mulVec_nonneg ![1, -1, 0, 0]
    norm_num [star_trivial, dotProduct, mulVec, Fin.sum_univ_four, cons_val_two,
      cons_val_three] at ht
    norm_num [oddProjection, U, diagonal_mul, mul_diagonal, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, one_apply, Fin.ext_iff] at ht

end
end Mhd.HallContrast
