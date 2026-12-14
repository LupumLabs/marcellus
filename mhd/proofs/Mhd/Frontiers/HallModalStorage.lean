import Mhd.Frontiers.HallContrastBlocks
import Mhd.Frontiers.RankOneKypRecoveryBounds
import Mhd.Frontiers.RankOneKypFeasibility

/-! Common Hall storage for two magnetic rates with fixed internal rotation.
The two principal quadratic tests retain the exact penalty of the odd storage.
Discarding the remaining squares is necessary even without storage bounds.
The converse verifies the strict storage margins independently. -/

namespace Mhd.HallContrast

open Matrix RankOneKypTraceGap RankOneKypPerspective RankOneKypRecoveryBounds

noncomputable section

/-- Only the magnetic coupling varies with the multiplier `r`. -/
def generator (r l : ℝ) : Mat4 :=
  let Ω := Real.sqrt 3 / 2 * l
  let W := 3*l/4
  !![0, Ω, -(r*W), 0; -Ω, 0, 0, 0; r*W, 0, 0, Ω; 0, 0, -Ω, 0]

/-- The supply and Gram term are those of the terminal KYP face. -/
def residual (U : Mat4) (r l : ℝ) : Mat4 :=
  J0 + (2 : ℝ) • (U * generator r l - generator r l * U) - terminalPenalty U

/-- The normalized rotations in the original KYP pencil must depend on the mode. -/
theorem residual_eq_pencil (U : Mat4) {r l : ℝ} (hr : r ≠ 0) (hl : l ≠ 0) :
    let Ω := Real.sqrt 3 / 2 * l
    let w := r * (3*l/4)
    residual U r l = pencil U (Ω/w) (Ω/w) w (4/3) := by
  let Ω := Real.sqrt 3 / 2 * l
  let w := r * (3*l/4)
  have hw : w ≠ 0 := by unfold w; positivity
  have hg : generator r l = w • skew (Ω/w) (Ω/w) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [generator, skew, Matrix.smul_apply, cons_val_two, cons_val_three, Ω,
        mul_div_cancel₀ _ hw, show r * (3*l/4) = w from rfl]
  change residual U r l = pencil U (Ω/w) (Ω/w) w (4/3)
  rw [residual, hg, pencil_terminal_eq, drift, Matrix.mul_smul, Matrix.smul_mul,
    ← smul_sub, smul_smul]

def Accepted (strict : Bool) (F : Mat4) : Prop :=
  if strict then F.PosDef else F.PosSemidef

/-- The storage interval is open for either convention on terminal residuals. -/
def Common (strict : Bool) (c l : ℝ) : Prop :=
  0 < l ∧ ∃ U : Mat4, U.IsSymm ∧ (U - (1/2 : ℝ) • 1).PosDef ∧
    ((2 : ℝ) • 1 - U).PosDef ∧ Accepted strict (residual U 1 l) ∧
      Accepted strict (residual U (ratio c) l)

theorem Common.weak {c l : ℝ} (h : Common true c l) : Common false c l := by
  obtain ⟨hl, U, hU, hlo, hhi, h₁, h₂⟩ := h
  change (residual U 1 l).PosDef at h₁
  change (residual U (ratio c) l).PosDef at h₂
  exact ⟨hl, U, hU, hlo, hhi, h₁.posSemidef, h₂.posSemidef⟩

/-- Normalization only uses the four entries odd under parity. -/
def normalize (U : Mat4) (l : ℝ) : Design :=
  ⟨Real.sqrt 3 / 2 * l * U 0 1, Real.sqrt 3 / 2 * l * U 2 3,
    3*l/4 * U 0 2, l * (U 0 2 - U 1 3)⟩

private theorem penalty_entry (U : Mat4) (i j : Fin 4) :
    let Q := U - (6/5 : ℝ) • 1
    terminalPenalty U i j = 15/4 * (Q i 2 * Q j 2 + Q i 3 * Q j 3) := by
  simp only [terminalPenalty, Matrix.smul_apply, smul_eq_mul]
  rw [mul_apply]
  norm_num [lowerProjector, mul_diagonal, Fin.sum_univ_four, cons_val_two, cons_val_three]

private theorem sqrt_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private theorem sqrt_ne : Real.sqrt 3 ≠ 0 := by positivity

private theorem sqrt_cube : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
  rw [pow_succ, sqrt_sq]

private theorem sqrt_four : Real.sqrt 3 ^ 4 = 9 := by
  rw [show 4 = 2 * 2 by norm_num, pow_mul, sqrt_sq]
  norm_num

set_option maxHeartbeats 800000 in
/-- Compression to coordinates `(0,3)` keeps the penalty from column 2.
The remaining square is the penalty from column 3. -/
theorem left_test {U : Mat4} (hU : U.IsSymm) {l : ℝ} (hl : l ≠ 0) (r u v : ℝ) :
    let x := ![u, 0, 0, v]
    (left (normalize U l) r (l^2)⁻¹).eval u (Real.sqrt 3 * v) =
      star x ⬝ᵥ (residual U r l *ᵥ x) +
        15/4 * (U 0 3 * u + (U 3 3 - 6/5)*v)^2 := by
  norm_num [star_trivial, dotProduct, mulVec, Fin.sum_univ_four, cons_val_two, cons_val_three]
  norm_num [Fin.sum_univ_four, cons_val_two, cons_val_three, residual, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, penalty_entry, one_apply, Fin.ext_iff,
    J0, generator, Matrix.mul_apply, vecMul, dotProduct, hU.apply 0 1, hU.apply 0 2, hU.apply 1 3, hU.apply 2 3,
    left, Block.eval, Block.penalize, HallContrast.normalize]
  field_simp
  ring_nf
  simp only [sqrt_sq, sqrt_cube, sqrt_four]
  ring

set_option maxHeartbeats 800000 in
/-- Compression to coordinates `(1,2)` keeps the penalty from column 3.
The remaining square is the penalty from column 2. -/
theorem right_test {U : Mat4} (hU : U.IsSymm) {l : ℝ} (hl : l ≠ 0) (r u v : ℝ) :
    let x := ![0, u, v, 0]
    (right (normalize U l) r (l^2)⁻¹).eval u (Real.sqrt 3 * v) =
      star x ⬝ᵥ (residual U r l *ᵥ x) +
        15/4 * (U 1 2 * u + (U 2 2 - 6/5)*v)^2 := by
  norm_num [star_trivial, dotProduct, mulVec, Fin.sum_univ_four, cons_val_two, cons_val_three]
  norm_num [Fin.sum_univ_four, cons_val_two, cons_val_three, residual, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, penalty_entry, one_apply, Fin.ext_iff,
    J0, generator, Matrix.mul_apply, vecMul, dotProduct, hU.apply 0 1, hU.apply 0 2, hU.apply 1 3, hU.apply 2 3,
    right, Block.eval, Block.penalize, HallContrast.normalize]
  field_simp
  ring_nf
  simp only [sqrt_sq, sqrt_cube, sqrt_four]
  ring

/-- Necessary even for full symmetric storage outside the prescribed interval. -/
theorem weak_blocks {U : Mat4} (hU : U.IsSymm) {r l : ℝ} (hl : l ≠ 0)
    (h : (residual U r l).PosSemidef) :
    (left (normalize U l) r (l^2)⁻¹).Weak ∧ (right (normalize U l) r (l^2)⁻¹).Weak := by
  constructor
  · intro u v
    rw [← mul_div_cancel₀ v sqrt_ne, left_test hU hl]
    exact add_nonneg (h.dotProduct_mulVec_nonneg _) (by positivity)
  · intro u v
    rw [← mul_div_cancel₀ v sqrt_ne, right_test hU hl]
    exact add_nonneg (h.dotProduct_mulVec_nonneg _) (by positivity)

theorem necessary {c l : ℝ} (h : Common false c l) : ∃ p, Weak p c (l^2)⁻¹ := by
  obtain ⟨hl, U, hU, _, _, h₁, h₂⟩ := h
  obtain ⟨hA, hB⟩ := weak_blocks hU hl.ne' (r := 1) h₁
  exact ⟨normalize U l, hA, hB, weak_blocks hU hl.ne' (r := ratio c) h₂⟩

private theorem strict_of_positive {B : Block}
    (h : ∀ u v, u ≠ 0 ∨ v ≠ 0 → 0 < B.eval u v) : B.Strict := by
  have ha : 0 < B.a := by simpa [Block.eval] using h 1 0 (Or.inl one_ne_zero)
  refine ⟨ha, pos_of_mul_pos_right ?_ ha.le⟩
  have hd := h (-B.d) B.a (Or.inr ha.ne')
  unfold Block.eval at hd
  linarith only [hd]

theorem strict_blocks {U : Mat4} (hU : U.IsSymm) {r l : ℝ} (hl : l ≠ 0)
    (h : (residual U r l).PosDef) :
    (left (normalize U l) r (l^2)⁻¹).Strict ∧ (right (normalize U l) r (l^2)⁻¹).Strict := by
  have hn (u v : ℝ) (hne : u ≠ 0 ∨ v ≠ 0) :
      u ≠ 0 ∨ v / Real.sqrt 3 ≠ 0 := hne.imp_right (fun hv => div_ne_zero hv sqrt_ne)
  constructor
  · apply strict_of_positive
    intro u v hne
    rw [← mul_div_cancel₀ v sqrt_ne, left_test hU hl]
    refine add_pos_of_pos_of_nonneg (h.dotProduct_mulVec_pos ?_) (by positivity)
    intro he
    exact (hn u v hne).elim (fun hu => hu (congrFun he 0)) (fun hv => hv (congrFun he 3))
  · apply strict_of_positive
    intro u v hne
    rw [← mul_div_cancel₀ v sqrt_ne, right_test hU hl]
    refine add_pos_of_pos_of_nonneg (h.dotProduct_mulVec_pos ?_) (by positivity)
    intro he
    exact (hn u v hne).elim (fun hu => hu (congrFun he 1)) (fun hv => hv (congrFun he 2))

theorem necessary_strict {c l : ℝ} (h : Common true c l) : ∃ p, Strict p c (l^2)⁻¹ := by
  obtain ⟨hl, U, hU, _, _, h₁, h₂⟩ := h
  obtain ⟨hA, hB⟩ := strict_blocks hU hl.ne' (r := 1) h₁
  exact ⟨normalize U l, hA, hB, strict_blocks hU hl.ne' (r := ratio c) h₂⟩

private def pattern (a x y z w : ℝ) : Mat4 :=
  !![a, x, z, 0; x, a, 0, w; z, 0, a, y; 0, w, y, a]

private theorem pattern_symm (a x y z w : ℝ) : (pattern a x y z w).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Reconstruction with `L = l * (z-w)` for both rates. -/
def sparse (p : Design) (l : ℝ) : Mat4 :=
  pattern (6/5) (2*p.X/(Real.sqrt 3*l)) (2*p.Y/(Real.sqrt 3*l))
    (4*p.Z/(3*l)) ((4*p.Z/3-p.L)/l)

theorem normalize_sparse (p : Design) {l : ℝ} (hl : l ≠ 0) :
    normalize (sparse p l) l = p := by
  cases p
  simp [normalize, sparse, pattern, cons_val_two, cons_val_three]
  field_simp [sqrt_ne]
  norm_num

theorem residual_symm {U : Mat4} (hU : U.IsSymm) (r l : ℝ) :
    (residual U r l).IsHermitian := by
  have hg : (generator r l)ᵀ = -generator r l := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [generator, cons_val_two, cons_val_three]
  have hp := isHermitian_iff_isSymm.mp (terminalPenalty_posSemidef U).isHermitian
  apply isHermitian_iff_isSymm.mpr
  refine (IsSymm.add (isSymm_diagonal _) (IsSymm.smul ?_ _)).sub hp
  rw [Matrix.IsSymm, transpose_sub, transpose_mul, transpose_mul, hg, hU.eq,
    Matrix.neg_mul, Matrix.mul_neg]
  abel

private theorem pattern_eval (x y z w r : ℝ) {l : ℝ} (hl : l ≠ 0) (q : Fin 4 → ℝ) :
    let U := pattern (6/5) x y z w
    star q ⬝ᵥ (residual U r l *ᵥ q) =
      (left (normalize U l) r (l^2)⁻¹).eval (q 0) (Real.sqrt 3 * q 3) +
      (right (normalize U l) r (l^2)⁻¹).eval (q 1) (Real.sqrt 3 * q 2) := by
  dsimp only
  rw [left_test (pattern_symm ..) hl, right_test (pattern_symm ..) hl]
  norm_num [star_trivial, dotProduct, mulVec, Fin.sum_univ_four, cons_val_two, cons_val_three]
  norm_num [Fin.sum_univ_four, cons_val_two, cons_val_three, residual, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, penalty_entry, one_apply, Fin.ext_iff,
    J0, generator, Matrix.mul_apply, vecMul, dotProduct, pattern]
  ring

/-- On sparse storage the two tests add up to the entire quadratic form. -/
theorem sparse_eval (p : Design) (r : ℝ) {l : ℝ} (hl : l ≠ 0) (q : Fin 4 → ℝ) :
    star q ⬝ᵥ (residual (sparse p l) r l *ᵥ q) =
      (left p r (l^2)⁻¹).eval (q 0) (Real.sqrt 3 * q 3) +
      (right p r (l^2)⁻¹).eval (q 1) (Real.sqrt 3 * q 2) := by
  have he := pattern_eval (2*p.X/(Real.sqrt 3*l)) (2*p.Y/(Real.sqrt 3*l))
    (4*p.Z/(3*l)) ((4*p.Z/3-p.L)/l) r hl q
  have hn := normalize_sparse p hl
  unfold sparse at hn ⊢
  simpa only [hn] using he

theorem sparse_symm (p : Design) (l : ℝ) : (sparse p l).IsSymm := pattern_symm ..

theorem sparse_posSemidef {p : Design} {r l : ℝ} (hl : l ≠ 0)
    (ha : (left p r (l^2)⁻¹).Weak) (hb : (right p r (l^2)⁻¹).Weak) :
    (residual (sparse p l) r l).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg (residual_symm (sparse_symm p l) _ _)
  intro q
  rw [sparse_eval p r hl]
  exact add_nonneg (ha ..) (hb ..)

theorem sparse_posDef {p : Design} {r l : ℝ} (hl : l ≠ 0)
    (ha : (left p r (l^2)⁻¹).Strict) (hb : (right p r (l^2)⁻¹).Strict) :
    (residual (sparse p l) r l).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos (residual_symm (sparse_symm p l) _ _)
  intro q hq
  rw [sparse_eval p r hl]
  by_cases hA : q 0 = 0 ∧ q 3 = 0
  · have hB : q 1 ≠ 0 ∨ q 2 ≠ 0 := by
      by_contra! hz
      apply hq
      ext i
      fin_cases i
      · exact hA.1
      · exact hz.1
      · exact hz.2
      · exact hA.2
    exact add_pos_of_nonneg_of_pos (ha.weak ..)
      (hb.positive _ _ (hB.imp_right (mul_ne_zero sqrt_ne)))
  · exact add_pos_of_pos_of_nonneg (ha.positive _ _
      ((not_and_or.mp hA).imp_right (mul_ne_zero sqrt_ne))) (hb.weak ..)

open RankOneKypWitness in
private theorem pattern_posDef {a x y z w : ℝ} (ha : 0 < a)
    (hb : x^2 + y^2 + z^2 + w^2 < a^2) : (pattern a x y z w).PosDef := by
  apply posDef_of_positive_minors (pattern_symm ..) ha
  · simp [leadingMinor2, minor2, pattern]
    nlinarith only [hb, sq_nonneg y, sq_nonneg z, sq_nonneg w]
  · have he : leadingMinor3 (pattern a x y z w) = a * (a^2 - (x^2 + z^2)) := by
      simp [leadingMinor3, minor2, pattern, cons_val_two]
      ring
    rw [he]
    exact mul_pos ha (by nlinarith only [hb, sq_nonneg y, sq_nonneg w])
  · have he : leadingMinor4 (pattern a x y z w) =
        a^2 * (a^2 - (x^2 + y^2 + z^2 + w^2)) + (x*y-z*w)^2 := by
      simp [leadingMinor4, leadingMinor2, minor2, pattern, cons_val_two, cons_val_three]
      ring
    rw [he]
    exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos ha) (sub_pos.mpr hb)) (sq_nonneg _)

private theorem pattern_bounds (x y z w : ℝ)
    (hb : 2 * (x^2 + y^2 + z^2 + w^2) < (7/10 : ℝ)^2) :
    (pattern (6/5) x y z w - (1/2 : ℝ) • 1).PosDef ∧
    ((2 : ℝ) • 1 - pattern (6/5) x y z w).PosDef := by
  have hlo : pattern (6/5) x y z w - (1/2 : ℝ) • 1 = pattern (7/10) x y z w := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pattern, Matrix.sub_apply, Matrix.smul_apply, one_apply, Fin.ext_iff,
        cons_val_two, cons_val_three]
  have hhi : (2 : ℝ) • 1 - pattern (6/5) x y z w = pattern (4/5) (-x) (-y) (-z) (-w) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pattern, Matrix.sub_apply, Matrix.smul_apply, one_apply, Fin.ext_iff,
        cons_val_two, cons_val_three]
  rw [hlo, hhi]
  exact ⟨pattern_posDef (by norm_num) (by linarith only [hb]),
    pattern_posDef (by norm_num) (by linarith only [hb])⟩

/-- The Frobenius bound is imposed on the reconstructed matrix, independently
of the discarded part of any other candidate. -/
theorem sparse_bounds {p : Design} {l : ℝ} (hl : l ≠ 0)
    (hb : normSq p (l^2)⁻¹ < (7/10 : ℝ)^2) :
    (sparse p l - (1/2 : ℝ) • 1).PosDef ∧ ((2 : ℝ) • 1 - sparse p l).PosDef := by
  apply pattern_bounds
  convert hb using 1
  unfold normSq
  simp only [div_pow, mul_pow, sqrt_sq]
  field_simp
  ring

theorem sufficient_weak {p : Design} {c l : ℝ} (hl : 0 < l)
    (hs : Weak p c (l^2)⁻¹) : Common false c l := by
  obtain ⟨hlo, hhi⟩ := sparse_bounds hl.ne' (hs.uniform_small (inv_nonneg.mpr (sq_nonneg l)))
  exact ⟨hl, sparse p l, sparse_symm p l, hlo, hhi, sparse_posSemidef hl.ne' hs.1 hs.2.1,
    sparse_posSemidef hl.ne' hs.2.2.1 hs.2.2.2⟩

theorem sufficient_strict {p : Design} {c l : ℝ} (hl : 0 < l)
    (hs : Strict p c (l^2)⁻¹) : Common true c l := by
  obtain ⟨hlo, hhi⟩ := sparse_bounds hl.ne' (hs.weak.uniform_small (inv_nonneg.mpr (sq_nonneg l)))
  exact ⟨hl, sparse p l, sparse_symm p l, hlo, hhi, sparse_posDef hl.ne' hs.1 hs.2.1,
    sparse_posDef hl.ne' hs.2.2.1 hs.2.2.2⟩

/-- At every positive rate the residual tests supply both open storage bounds. -/
theorem weak_iff {c l : ℝ} (hl : 0 < l) :
    Common false c l ↔ ∃ p, Weak p c (l^2)⁻¹ :=
  ⟨necessary, fun ⟨_,hp⟩ => sufficient_weak hl hp⟩

theorem strict_iff {c l : ℝ} (hl : 0 < l) :
    Common true c l ↔ ∃ p, Strict p c (l^2)⁻¹ :=
  ⟨necessary_strict, fun ⟨_,hp⟩ => sufficient_strict hl hp⟩

/-- Moving the storage toward the center compensates exactly for a higher rate. -/
def rescale (U : Mat4) (t : ℝ) : Mat4 := t • U + ((1-t)*(6/5)) • 1

theorem residual_rescale (U : Mat4) (r t l : ℝ) :
    residual (rescale U t) r l = residual U r (t*l) + (1-t^2) • terminalPenalty U := by
  have hg : generator r (t*l) = t • generator r l := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [generator, Matrix.smul_apply, cons_val_two, cons_val_three] <;> ring
  have hQ : rescale U t - (6/5 : ℝ) • 1 = t • (U - (6/5 : ℝ) • 1) := by
    unfold rescale
    module
  have hP : terminalPenalty (rescale U t) = (t^2) • terminalPenalty U := by
    rw [terminalPenalty, hQ]
    simp only [terminalPenalty, transpose_smul, Matrix.smul_mul, Matrix.mul_smul]
    module
  rw [residual, residual, hg, hP]
  simp only [rescale, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one]
  module

theorem Common.mono {s : Bool} {c l l' : ℝ} (h : Common s c l) (hle : l ≤ l') :
    Common s c l' := by
  obtain ⟨hl, U, hU, hlo, hhi, h₁, h₂⟩ := h
  have hl' := hl.trans_le hle
  let t := l / l'
  have ht : 0 < t := div_pos hl hl'
  have ht' : t ≤ 1 := (div_le_one hl').mpr hle
  have he : t*l' = l := div_mul_cancel₀ l hl'.ne'
  have hr (r : ℝ) (hh : Accepted s (residual U r l)) :
      Accepted s (residual (rescale U t) r l') := by
    rw [residual_rescale, he]
    have hp := (terminalPenalty_posSemidef U).smul
      (show 0 ≤ 1-t^2 by nlinarith only [ht, ht', mul_le_mul_of_nonneg_right ht' ht.le])
    cases s
    · exact PosSemidef.add hh hp
    · exact PosDef.add_posSemidef hh hp
  refine ⟨hl', rescale U t, (hU.smul t).add (isSymm_one.smul _), ?_, ?_, hr 1 h₁,
    hr (ratio c) h₂⟩
  · convert (hlo.smul ht).add_posSemidef (PosSemidef.one.smul
      (show 0 ≤ (1-t)*(7/10) by linarith only [ht'])) using 1
    unfold rescale
    module
  · convert (hhi.smul ht).add_posSemidef (PosSemidef.one.smul
      (show 0 ≤ (1-t)*(4/5) by linarith only [ht'])) using 1
    unfold rescale
    module

end
end Mhd.HallContrast
