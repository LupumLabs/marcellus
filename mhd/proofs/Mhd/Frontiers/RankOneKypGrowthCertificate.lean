import Mhd.Frontiers.RankOneKypGrowthData

/-! A rational Gram certificate for the augmented collision Hessian. -/

namespace Mhd.RankOneKypGrowthCertificate

open Matrix RankOneKypCollisionBase RankOneKypGrowthData RankOneKypJointDualData
open RankOneKypLowerCertificates

noncomputable section

private abbrev Mat7 := Matrix (Fin 7) (Fin 7) ℝ

/-- Midpoints of the seven public coordinate enclosures of width 10⁻⁶. -/
def midpoint : ReducedPoint :=
  ⟨369577 / 2000000, 642275 / 2000000, 217965 / 2000000, -443455 / 2000000,
    2826311 / 2000000, 2741283 / 2000000, 3785407 / 2000000, 1⟩

/-- Entrywise residual bound for a factor of the augmented midpoint matrix shifted by 17/4. -/
def MidpointGramCheck (G : Matrix (Fin 7) (Fin 7) ℝ) : Prop :=
  ∀ i j : Fin 7,
    |halfHessian physicalWeightCenter i j +
      20 * ((jacobian midpoint)ᵀ * jacobian midpoint) i j -
      (Gᵀ * G) i j - (17 / 4) * (1 : Mat7) i j| ≤ 1 / 1000

-- A triangular factor for the rational midpoint matrix, rounded to millionths.
private def gramFactor : Mat7 := fun i j =>
  (!![39502171, -20190875, 1320997, 783267, 3550156, 417742, -3378840;
     0, 54437734, -5202947, 10961582, 593834, -139680, -1893314;
     0, 0, 38121551, -2747145, -2900615, -1193250, 886529;
     0, 0, 0, 50037576, -674697, -938658, 3772658;
     0, 0, 0, 0, 2231464, -4971764, -1598613;
     0, 0, 0, 0, 0, 3032740, -9586290;
     0, 0, 0, 0, 0, 0, 2818676] : Mat7) i j / 1000000

set_option maxHeartbeats 1200000 in
private theorem jacobian_error (r : Root) (i : Fin 6) (j : Fin 7) :
    |jacobian r.point i j - jacobian midpoint i j| ≤ 1 / 100000 := by
  obtain ⟨hx, hx'⟩ := r.x_bounds
  obtain ⟨hz, hz'⟩ := r.z_bounds
  obtain ⟨hw, hw'⟩ := r.w_bounds
  obtain ⟨hy, hy'⟩ := r.y_bounds
  obtain ⟨ha, ha'⟩ := r.A_bounds
  obtain ⟨hb, hb'⟩ := r.B_bounds
  obtain ⟨hf, hf'⟩ := r.W_bounds
  fin_cases i <;> fin_cases j <;>
    norm_num [jacobian, Root.point, midpoint, cons_val_succ] <;>
    apply abs_le.mpr <;> constructor <;> linarith

private theorem midpoint_jacobian_bound (i : Fin 6) (j : Fin 7) :
    |jacobian midpoint i j| ≤ 79 / 10 := by
  fin_cases i <;> fin_cases j <;> norm_num [jacobian, midpoint, cons_val_succ]

set_option maxHeartbeats 1200000 in
private theorem halfHessian_error (r : Root) (i j : Fin 7) :
    |halfHessian (weights r) i j - halfHessian physicalWeightCenter i j| ≤ 8 / 1000 := by
  have h (k : Fin 6) : -(1 / 1000) ≤ weights r k - physicalWeightCenter k ∧
      weights r k - physicalWeightCenter k ≤ 1 / 1000 := abs_le.mp (physical_weights_bounds r k)
  obtain ⟨h₀, h₀'⟩ := h 0
  obtain ⟨h₁, h₁'⟩ := h 1
  obtain ⟨h₂, h₂'⟩ := h 2
  obtain ⟨h₃, h₃'⟩ := h 3
  obtain ⟨h₄, h₄'⟩ := h 4
  obtain ⟨h₅, h₅'⟩ := h 5
  fin_cases i <;> fin_cases j <;>
    norm_num [halfHessian, cons_val_succ] <;> apply abs_le.mpr <;> constructor <;> linarith

set_option maxHeartbeats 4000000 in
private theorem factor_residual : MidpointGramCheck gramFactor := by
  intro i j
  have h0 : physicalWeightCenter 0 = 341602 / 1000 := rfl
  have h1 : physicalWeightCenter 1 = 330733 / 1000 := rfl
  have h2 : physicalWeightCenter 2 = 186905 / 1000 := rfl
  have h3 : physicalWeightCenter 3 = 129570 / 1000 := rfl
  have h4 : physicalWeightCenter 4 = -84681 / 1000 := rfl
  have h5 : physicalWeightCenter 5 = -16230 / 1000 := rfl
  fin_cases i <;> fin_cases j <;>
    norm_num [halfHessian, h0, h1, h2, h3, h4, h5, jacobian, midpoint, gramFactor, Matrix.mul_apply,
      Matrix.one_apply, Fin.sum_univ_succ, cons_val_succ]

/-- The built-in rational factor satisfies the midpoint certificate. -/
theorem exists_midpointGramCheck : ∃ G, MidpointGramCheck G :=
  ⟨gramFactor, factor_residual⟩

-- The six row products propagate the Jacobian enclosure to its Gram matrix.
private theorem jacobian_gram_error (r : Root) (i j : Fin 7) :
    |((jacobian r.point)ᵀ * jacobian r.point) i j -
      ((jacobian midpoint)ᵀ * jacobian midpoint) i j| ≤ 96 / 100000 := by
  let K := jacobian r.point
  let J := jacobian midpoint
  have hK (a : Fin 6) (b : Fin 7) : |K a b| ≤ 8 := by
    calc
      _ = |(K a b - J a b) + J a b| := by rw [sub_add_cancel]
      _ ≤ |K a b - J a b| + |J a b| := abs_add_le _ _
      _ ≤ 8 := by linarith only [jacobian_error r a b, midpoint_jacobian_bound a b]
  have term (k : Fin 6) : |K k i * K k j - J k i * J k j| ≤ 16 / 100000 := by
    rw [show K k i * K k j - J k i * J k j =
      (K k i - J k i) * K k j + J k i * (K k j - J k j) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    have h₁ := mul_le_mul (jacobian_error r k i) (hK k j) (abs_nonneg _) (by norm_num)
    have h₂ := mul_le_mul (midpoint_jacobian_bound k i) (jacobian_error r k j)
      (abs_nonneg _) (by norm_num)
    linarith only [h₁, h₂]
  change |(Kᵀ * K) i j - (Jᵀ * J) i j| ≤ _
  simp only [mul_apply, transpose_apply, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k, |K k i * K k j - J k i * J k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin 6, (16 / 100000 : ℝ) := Finset.sum_le_sum fun k _ => term k
    _ = _ := by norm_num

-- For seven coordinates, a uniform entry error of 1/32 costs at most 7/32
-- times the squared Euclidean norm. The proof uses 2 |a b| ≤ a² + b².
private theorem error_quadratic (E : Mat7) (hE : ∀ i j, |E i j| ≤ 1 / 32) (v : Fin 7 → ℝ) :
    -(7 / 32) * sqNorm v ≤ v ⬝ᵥ (E *ᵥ v) := by
  have term (i j : Fin 7) :
      -(1 / 64) * (v i ^ 2 + v j ^ 2) ≤ v i * (E i j * v j) := by
    have hp : |v i| * |v j| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
      nlinarith only [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
    have hm := mul_le_mul_of_nonneg_right (hE i j) (mul_nonneg (abs_nonneg (v i)) (abs_nonneg (v j)))
    apply le_trans _ (neg_abs_le _)
    rw [abs_mul, abs_mul]
    linarith only [hm, hp]
  calc
    _ = ∑ i, ∑ j, -(1 / 64) * (v i ^ 2 + v j ^ 2) := by
      simp [sqNorm, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, nsmul_eq_mul]
      ring
    _ ≤ ∑ i, ∑ j, v i * (E i j * v j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => term i j
    _ = _ := by simp [dotProduct, mulVec, Finset.mul_sum]

private theorem dot_self_eq_sqNorm {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    v ⬝ᵥ v = sqNorm v := by simp only [dotProduct, sqNorm, pow_two]

private theorem posDef_of_gram_error (P G : Mat7) (hP : P.IsHermitian)
    (he : ∀ i j, |P i j - (Gᵀ * G) i j - (1 / 4) * (1 : Mat7) i j| ≤ 1 / 32) :
    P.PosDef := by
  refine .of_dotProduct_mulVec_pos hP fun v hv => ?_
  let E := P - Gᵀ * G - (1 / 4 : ℝ) • (1 : Mat7)
  have hlow := error_quadratic E he v
  have hG := (posSemidef_conjTranspose_mul_self G).dotProduct_mulVec_nonneg v
  simp only [E, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, dot_self_eq_sqNorm] at hlow
  simp only [conjTranspose_eq_transpose_of_trivial, star_trivial] at hG ⊢
  have hn : 0 < sqNorm v := by
    simpa only [star_trivial, one_mulVec, dot_self_eq_sqNorm] using
      (show (1 : Mat7).PosDef from .one).dotProduct_mulVec_pos hv
  linarith

/-- A midpoint Gram certificate transfers through the root enclosure to strict domination
by the augmented half-Hessian at the exact collision. -/
theorem augmentedHessian_posDef_of_replay (r : Root) {G : Matrix (Fin 7) (Fin 7) ℝ}
    (hG : MidpointGramCheck G) :
    (halfHessian (weights r) + (20 : ℝ) • ((jacobian r.point)ᵀ * jacobian r.point) -
      (4 : ℝ) • 1).PosDef := by
  apply posDef_of_gram_error _ G
  · have hM : (halfHessian (weights r)).IsHermitian := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    have hK : ((jacobian r.point)ᵀ * jacobian r.point).IsHermitian := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        isHermitian_conjTranspose_mul_self (jacobian r.point)
    exact (hM.add (hK.smul (IsSelfAdjoint.all (20 : ℝ)))).sub (isHermitian_one.smul (IsSelfAdjoint.all (4 : ℝ)))
  · intro i j
    let a := halfHessian (weights r) i j - halfHessian physicalWeightCenter i j
    let b := ((jacobian r.point)ᵀ * jacobian r.point) i j -
      ((jacobian midpoint)ᵀ * jacobian midpoint) i j
    let c := halfHessian physicalWeightCenter i j +
      20 * ((jacobian midpoint)ᵀ * jacobian midpoint) i j -
      (Gᵀ * G) i j - (17 / 4) * (1 : Mat7) i j
    calc
      _ = |(a + 20 * b) + c| := by
        congr 1
        simp only [a, b, c, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      _ ≤ |a + 20 * b| + |c| := abs_add_le _ _
      _ ≤ (|a| + |20 * b|) + |c| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ 1 / 32 := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 20)]
        linarith only [halfHessian_error r i j, jacobian_gram_error r i j, hG i j]

/-- The augmented half-Hessian at the exact algebraic collision strictly dominates
four times the identity on all seven retained coordinates. -/
theorem augmentedHessian_posDef (r : Root) :
    (halfHessian (weights r) + (20 : ℝ) • ((jacobian r.point)ᵀ * jacobian r.point) -
      (4 : ℝ) • 1).PosDef :=
  augmentedHessian_posDef_of_replay r factor_residual

theorem augmentedHessian_posSemidef (r : Root) :
    (halfHessian (weights r) + (20 : ℝ) • ((jacobian r.point)ᵀ * jacobian r.point) -
      (4 : ℝ) • 1).PosSemidef :=
  (augmentedHessian_posDef r).posSemidef

/-- A midpoint Gram certificate bounds the exact augmented quadratic form on every displacement. -/
theorem augmentedHessian_quadratic_ge_of_replay (r : Root) {G : Matrix (Fin 7) (Fin 7) ℝ}
    (hG : MidpointGramCheck G) (h : Fin 7 → ℝ) :
    4 * sqNorm h ≤
      h ⬝ᵥ (halfHessian (weights r) *ᵥ h) + 20 * sqNorm (jacobian r.point *ᵥ h) := by
  have hP := (augmentedHessian_posDef_of_replay r hG).posSemidef.dotProduct_mulVec_nonneg h
  simp only [star_trivial, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_add, dotProduct_smul, smul_eq_mul, dot_self_eq_sqNorm] at hP
  have hGram : h ⬝ᵥ (((jacobian r.point)ᵀ * jacobian r.point) *ᵥ h) =
      sqNorm (jacobian r.point *ᵥ h) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dot_self_eq_sqNorm]
  linarith only [hP, hGram]

/-- Quadratic-form version of the augmentation bound for an arbitrary retained displacement. -/
theorem augmentedHessian_quadratic_ge (r : Root) (h : Fin 7 → ℝ) :
    4 * sqNorm h ≤
      h ⬝ᵥ (halfHessian (weights r) *ᵥ h) + 20 * sqNorm (jacobian r.point *ᵥ h) :=
  augmentedHessian_quadratic_ge_of_replay r factor_residual h

end
end Mhd.RankOneKypGrowthCertificate
