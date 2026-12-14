import Mhd.Frontiers.RankOneKypPencilEntries

/-! Exact obstructions to recovering strict feasibility from a boundary pencil. -/

namespace Mhd.RankOneKypRecoveryObstructions

open Matrix RankOneKypTraceGap

def kernelArc (e c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, e; e, c * e ^ 2]

private theorem kernelArc_form (e c : ℝ) (v : Fin 2 → ℝ) :
    star v ⬝ᵥ (kernelArc e c *ᵥ v) = (v 0 + e * v 1) ^ 2 + (c - 1) * (e * v 1) ^ 2 := by
  simp [kernelArc, dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply]
  ring

/-- The same first-order direction admits a PSD arc, but the kernel needs a
quadratic correction at least as large as the squared off-diagonal slope. -/
theorem kernelArc_posSemidef_iff {e c : ℝ} (he : e ≠ 0) :
    (kernelArc e c).PosSemidef ↔ 1 ≤ c := by
  constructor
  · intro h
    have hq := h.dotProduct_mulVec_nonneg ![-e, 1]
    rw [kernelArc_form] at hq
    simp at hq
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hq (sq_pos_of_ne_zero he))
  · intro hc
    apply PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr ?_) (fun v => ?_)
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [kernelArc]
    · rw [kernelArc_form]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg _))

abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

noncomputable def sparseStorage (x y z w s : ℝ) : Mat4 :=
  !![6/5, s*x, s*z, 0; s*x, 6/5, 0, s*w; s*z, 0, 6/5, s*y; 0, s*w, s*y, 6/5]

private def penaltyKernel (y z : ℝ) : Fin 4 → ℝ := ![-y, 0, 0, z]

private theorem sparseStorage_symm (x y z w s : ℝ) : (sparseStorage x y z w s).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sparseStorage]

private theorem pencil_entry_unit_denominators {U : Mat4} (hU : U.IsSymm) (a b W : ℝ)
    {t : ℝ} (ht0 : t ≠ 0) (ht1 : t - 1 ≠ 0) (i j : Fin 4) :
    pencil U a b W t i j = RankOneKypWitness.pencilEntry U 1 1 a b W 1 t 1 0 i j := by
  symm
  simpa using RankOneKypWitness.pencilEntry_eq (a := a) (b := b) (ωn := W) (margin := 0) hU
    one_ne_zero one_ne_zero one_ne_zero ht0 one_ne_zero ht1 i j

private theorem sparsePencil_form (x y z w s a b W : ℝ) {t : ℝ}
    (ht0 : t ≠ 0) (ht1 : t - 1 ≠ 0) :
    let k := penaltyKernel y z
    star k ⬝ᵥ (pencil (sparseStorage x y z w s) a b W t *ᵥ k) =
      (2 * W * s) * (2 * a * y * (w * z - x * y))
        - y ^ 2 + (7 / 5) * z ^ 2
        - ((4 / 3 - t) / t) * ((36 / 25) * y ^ 2 + s ^ 2 * (w * z - x * y) ^ 2)
        - ((4 / 3 - t) / (t - 1)) * ((16 / 25) * z ^ 2) := by
  let U := sparseStorage x y z w s
  have hentry := pencil_entry_unit_denominators (sparseStorage_symm x y z w s) a b W ht0 ht1
  change star (penaltyKernel y z) ⬝ᵥ (pencil U a b W t *ᵥ penaltyKernel y z) = _
  simp [penaltyKernel, dotProduct, mulVec, Fin.sum_univ_four, Pi.star_apply,
    cons_val_two, cons_val_three, show pencil U a b W t =
      RankOneKypWitness.pencilEntry U 1 1 a b W 1 t 1 0 from funext (fun i => funext (hentry i))]
  simp [RankOneKypWitness.pencilEntry, RankOneKypWitness.pencilEntryTerms,
    RankOneKypWitness.baseEntry, RankOneKypWitness.projectedProduct,
    RankOneKypWitness.skewNumerator, U, sparseStorage, Fin.sum_univ_succ,
    smul_eq_mul, cons_val_two, cons_val_three]
  field_simp
  ring

/-- Scaling the storage deviation while keeping its frequency product fixed fails at a
zero pencil. The restored penalty is strictly negative on a surviving kernel vector. -/
theorem scaled_collision_not_posSemidef {x y z w s a b W t : ℝ}
    (hzero : pencil (sparseStorage x y z w 1) a b W (4 / 3) = 0)
    (hs : s ≠ 0) (hz : z ≠ 0) (ht : 1 < t) (ht' : t < 4 / 3) :
    ¬ (pencil (sparseStorage x y z w s) a b (W / s) t).PosSemidef := by
  have hbase := sparsePencil_form x y z w 1 a b W (t := 4 / 3) (by norm_num) (by norm_num)
  dsimp only at hbase
  rw [hzero] at hbase
  norm_num at hbase
  have hscale : 2 * (W / s) * s = 2 * W := by field_simp
  intro hp
  have hn := hp.dotProduct_mulVec_nonneg (penaltyKernel y z)
  have hform := sparsePencil_form x y z w s a b (W / s)
    (by linarith : t ≠ 0) (sub_pos.mpr ht).ne'
  dsimp only at hform
  rw [hform, hscale] at hn
  have hα : 0 ≤ (4 / 3 - t) / t := by positivity
  have hβ : 0 < (4 / 3 - t) / (t - 1) := by positivity
  have htop : 0 ≤ (36 / 25 : ℝ) * y ^ 2 + s ^ 2 * (w*z-x*y) ^ 2 := by positivity
  have hbottom : 0 < (16 / 25 : ℝ) * z ^ 2 := by positivity
  linarith only [hn, hbase, mul_nonneg hα htop, mul_pos hβ hbottom]

set_option maxHeartbeats 600000 in
/-- The exceptional `w = 0` branch supplies a finite zero pencil for the scaling test. -/
theorem exceptional_collision_zero {x y z : ℝ}
    (hx : x ^ 2 = 4 / 105) (hy : y ^ 2 = 14 / 225) (hz : z ^ 2 = 4 / 45) :
    let W := 7 / (12 * z)
    pencil (sparseStorage x y z 0 1) (x / z) (-7 / (24 * y * W)) W (4 / 3) = 0 := by
  have hy0 : y ≠ 0 := by intro h; norm_num [h] at hy
  have hz0 : z ≠ 0 := by intro h; norm_num [h] at hz
  let W : ℝ := 7 / (12 * z)
  have hW0 : W ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hz0)
  let a := x / z
  let b := -7 / (24 * y * W)
  have hWz : W * z = 7 / 12 := by dsimp [W]; field_simp
  have hWax : W * a * x = 1 / 4 := by
    dsimp [W, a]
    field_simp
    nlinarith only [hx, hz]
  have hWby : W * b * y = -7 / 24 := by dsimp [b]; field_simp
  have haz : a * z = x := by dsimp [a]; field_simp
  have hcross : W * b * z + W * y = (15 / 8) * z * y := by
    apply mul_right_cancel₀ (mul_ne_zero hz0 hy0)
    calc
      (W * b * z + W * y) * (z * y) = (W * b * y) * z ^ 2 + (W * z) * y ^ 2 := by ring
      _ = ((15 / 8) * z * y) * (z * y) := by rw [hWby, hz, hWz, hy]; ring_nf; rw [hz, hy]; norm_num
  change pencil (sparseStorage x y z 0 1) a b W (4 / 3) = 0
  ext i j
  rw [pencil_entry_unit_denominators (sparseStorage_symm x y z 0 1) a b W (by norm_num)
    (by norm_num)]
  fin_cases i <;> fin_cases j <;>
    norm_num [RankOneKypWitness.pencilEntry, RankOneKypWitness.pencilEntryTerms,
      RankOneKypWitness.baseEntry, RankOneKypWitness.projectedProduct,
      RankOneKypWitness.skewNumerator, sparseStorage, Fin.sum_univ_succ,
      smul_eq_mul, cons_val_two, cons_val_three, one_apply, Fin.ext_iff, hW0, hz, hy, haz] <;>
    nlinarith only [hWz, hWax, hWby, hcross, hz, hy, haz]

/-- The concrete exceptional branch also lies strictly inside the physical storage interval. -/
theorem exceptional_collision_storage {x y z : ℝ}
    (hx : x ^ 2 = 4 / 105) (hy : y ^ 2 = 14 / 225) (hz : z ^ 2 = 4 / 45) :
    (sparseStorage x y z 0 1 - (1 / 2 : ℝ) • 1).PosDef ∧
    ((2 : ℝ) • 1 - sparseStorage x y z 0 1).PosDef := by
  have hU := sparseStorage_symm x y z 0 1
  constructor
  · apply RankOneKypWitness.posDef_of_positive_minors (hU.sub (isSymm_one.smul _)) <;>
      norm_num [RankOneKypWitness.leadingMinor4, RankOneKypWitness.leadingMinor3,
        RankOneKypWitness.leadingMinor2, RankOneKypWitness.minor2, sub_apply, smul_apply,
        smul_eq_mul, one_apply, Fin.ext_iff, sparseStorage, cons_val_two, cons_val_three] <;>
      ring_nf <;> norm_num [hx, hy, hz]
  · apply RankOneKypWitness.posDef_of_positive_minors ((isSymm_one.smul _).sub hU) <;>
      norm_num [RankOneKypWitness.leadingMinor4, RankOneKypWitness.leadingMinor3,
        RankOneKypWitness.leadingMinor2, RankOneKypWitness.minor2, sub_apply, smul_apply,
        smul_eq_mul, one_apply, Fin.ext_iff, sparseStorage, cons_val_two, cons_val_three] <;>
      ring_nf <;> norm_num [hx, hy, hz]

/-- A genuine finite collision point has strict storage and a zero pencil, yet the
scaling path fails throughout the strict `t` interval. -/
theorem exists_collision_scaling_obstruction :
    ∃ x y z a b W : ℝ, 0 < W ∧
      (sparseStorage x y z 0 1 - (1 / 2 : ℝ) • 1).PosDef ∧
      ((2 : ℝ) • 1 - sparseStorage x y z 0 1).PosDef ∧
      pencil (sparseStorage x y z 0 1) a b W (4 / 3) = 0 ∧
      ∀ s t : ℝ, s ≠ 0 → 1 < t → t < 4 / 3 →
        ¬ (pencil (sparseStorage x y z 0 s) a b (W / s) t).PosSemidef := by
  let x := Real.sqrt (4 / 105)
  let y := Real.sqrt (14 / 225)
  let z := Real.sqrt (4 / 45)
  let W : ℝ := 7 / (12 * z)
  have hx : x ^ 2 = 4 / 105 := Real.sq_sqrt (by norm_num)
  have hy : y ^ 2 = 14 / 225 := Real.sq_sqrt (by norm_num)
  have hz : z ^ 2 = 4 / 45 := Real.sq_sqrt (by norm_num)
  have hzpos : 0 < z := Real.sqrt_pos.2 (by norm_num)
  have hW : 0 < W := by dsimp [W]; positivity
  have hzero := exceptional_collision_zero hx hy hz
  have hstorage := exceptional_collision_storage hx hy hz
  exact ⟨x, y, z, x / z, -7 / (24 * y * W), W, hW, hstorage.1, hstorage.2, hzero,
    fun _ _ hs ht ht' => scaled_collision_not_posSemidef hzero hs hzpos.ne' ht ht'⟩

end Mhd.RankOneKypRecoveryObstructions
