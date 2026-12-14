import Mhd.Frontiers.RankOneKypGrowthCertificate
import Mhd.Frontiers.RankOneKypGrowthMargins

/-! Finite-radius estimates for the retained storage and scaled rotations. -/

namespace Mhd.RankOneKypSparseGrowth

open Matrix RankOneKypLowerCertificates RankOneKypCollisionBase RankOneKypGrowthData
open RankOneKypGrowthCertificate

noncomputable section

private theorem sqNorm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    0 ≤ sqNorm v :=
  Finset.sum_nonneg fun i _ => sq_nonneg (v i)

private theorem coord_sq_le (h : Fin 7 → ℝ) (i : Fin 7) : h i ^ 2 ≤ sqNorm h :=
  Finset.single_le_sum (fun j _ => sq_nonneg (h j)) (Finset.mem_univ i)

private theorem coord_abs_le {h : Fin 7 → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hball : sqNorm h ≤ s ^ 2) (i : Fin 7) : |h i| ≤ s := by
  apply (sq_le_sq₀ (abs_nonneg _) hs).mp
  rw [sq_abs]
  exact (coord_sq_le h i).trans hball

private theorem coord_product_le (h : Fin 7 → ℝ) (i j : Fin 7) (hne : i ≠ j) :
    |h i * h j| ≤ sqNorm h / 2 := by
  have hpair : h i ^ 2 + h j ^ 2 ≤ sqNorm h := calc
    _ = ∑ k ∈ ({i, j} : Finset (Fin 7)), h k ^ 2 := (Finset.sum_pair hne).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun k _ _ => sq_nonneg (h k))
  rw [abs_mul]
  nlinarith only [hpair, sq_abs (h i), sq_abs (h j), sq_nonneg (|h i| - |h j|)]

private theorem remainder_sqNorm_le (h : Fin 7 → ℝ) :
    sqNorm (remainder h) ≤ 400 * (sqNorm h) ^ 2 := by
  let b : Fin 6 → ℝ := ![31 / 4, 23 / 4, 31 / 4, 23 / 4, 39 / 8, 39 / 8]
  have hprod (i j : Fin 7) (hne : i ≠ j) :=
    abs_le.mp (coord_product_le h i j hne)
  have h61 := hprod 6 1 (by decide)
  have h40 := hprod 4 0 (by decide)
  have h53 := hprod 5 3 (by decide)
  have h51 := hprod 5 1 (by decide)
  have h42 := hprod 4 2 (by decide)
  have h63 := hprod 6 3 (by decide)
  have h13 := hprod 1 3 (by decide)
  have h41 := hprod 4 1 (by decide)
  have h52 := hprod 5 2 (by decide)
  have h60 := hprod 6 0 (by decide)
  have h23 := hprod 2 3 (by decide)
  have hb (i : Fin 6) : |remainder h i| ≤ b i * sqNorm h := by
    apply abs_le.mpr
    fin_cases i <;> simp only [remainder, b, cons_val_zero', cons_val_succ']
    · constructor <;> nlinarith only [h61.1, h61.2, h40.1, h40.2,
        coord_sq_le h 1, sq_nonneg (h 1)]
    · constructor <;> nlinarith only [h40.1, h40.2, coord_sq_le h 2, sq_nonneg (h 2)]
    · constructor <;> nlinarith only [h61.1, h61.2, h53.1, h53.2,
        coord_sq_le h 3, sq_nonneg (h 3)]
    · constructor <;> nlinarith only [h53.1, h53.2, coord_sq_le h 3, sq_nonneg (h 3)]
    · constructor <;> nlinarith only [h51.1, h51.2, h42.1, h42.2, h63.1, h63.2, h13.1, h13.2]
    · constructor <;> nlinarith only [h41.1, h41.2, h52.1, h52.2, h60.1, h60.2, h23.1, h23.2]
  calc
    sqNorm (remainder h) ≤ ∑ i : Fin 6, (b i * sqNorm h) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hbi := (abs_nonneg _).trans (hb i)
      exact sq_le_sq.mpr (by simpa only [abs_of_nonneg hbi] using hb i)
    _ = (7481 / 32) * (sqNorm h) ^ 2 := by
      simp [b, Fin.sum_univ_succ]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

private theorem psd_entry_sq_le {F : Matrix (Fin 4) (Fin 4) ℝ}
    (hF : F.PosSemidef) (i j : Fin 4) :
    F i j ^ 2 ≤ F i i * F j j := by
  have h := (hF.submatrix (![i, j] : Fin 2 → Fin 4)).det_nonneg
  have hs := (isHermitian_iff_isSymm.mp hF.isHermitian).apply i j
  simp only [det_fin_two, submatrix_apply, cons_val_zero, cons_val_one, hs,
    ← pow_two, sub_nonneg] at h
  exact h

private theorem residual_sqNorm_le_trace_sq (p : ReducedPoint)
    (hp : (endpoint p 1).PosSemidef) :
    sqNorm (residual p) ≤ (trace (endpoint p 1)) ^ 2 := by
  have h₀ : 0 ≤ p.p1 1 := hp.diag_nonneg (i := 0)
  have h₁ : 0 ≤ p.p2 1 := hp.diag_nonneg (i := 1)
  have h₂ : 0 ≤ p.p3 1 := hp.diag_nonneg (i := 2)
  have h₃ : 0 ≤ p.p4 1 := hp.diag_nonneg (i := 3)
  have h₀₃ : (p.p14 1) ^ 2 ≤ p.p1 1 * p.p4 1 := psd_entry_sq_le hp 0 3
  have h₁₂ : (p.p23 1) ^ 2 ≤ p.p2 1 * p.p3 1 := psd_entry_sq_le hp 1 2
  simp [trace, endpoint, sqNorm, RankOneKypGrowthData.residual, Fin.sum_univ_succ]
  nlinarith only [h₀₃, h₁₂, mul_nonneg h₀ h₃, mul_nonneg h₁ h₂,
    mul_nonneg (add_nonneg h₀ h₃) (add_nonneg h₁ h₂)]

theorem linear_residual_sqNorm_le (r : Root) (p : ReducedPoint)
    (hp : (endpoint p 1).PosSemidef) :
    sqNorm (jacobian r.point *ᵥ displacement r p) ≤
      2 * (trace (endpoint p 1)) ^ 2 + 800 * (distSq r p) ^ 2 := by
  let k := jacobian r.point *ᵥ displacement r p
  let e := remainder (displacement r p)
  have hsum : sqNorm k ≤ 2 * sqNorm (residual p) + 2 * sqNorm e := by
    simp only [sqNorm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : residual p i = k i + e i := congrFun (residual_expansion r p) i
    rw [hi]
    nlinarith only [sq_nonneg (k i + 2 * e i)]
  have hrem : sqNorm e ≤ 400 * (distSq r p) ^ 2 := remainder_sqNorm_le _
  linarith only [hsum, residual_sqNorm_le_trace_sq p hp, hrem]

private theorem square_le_of_abs_le {a b : ℝ} (hb : 0 ≤ b) (h : |a| ≤ b) :
    a ^ 2 ≤ b ^ 2 := by
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg a) hb).mpr h

private theorem trace_on_ball (r : Root) (p : ReducedPoint)
    (hball : distSq r p ≤ (1 / 1000 : ℝ) ^ 2) :
    trace (endpoint p 1) ≤ 1 / 200 := by
  let h := displacement r p
  let a : Fin 3 → ℝ := ![r.z, r.w, 2 * r.y]
  let b : Fin 3 → ℝ := ![h 1, h 2, h 3]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3)) a b
  simp [a, b, Fin.sum_univ_three] at hcs
  have hz : r.z ^ 2 ≤ (1 / 3 : ℝ) ^ 2 :=
    square_le_of_abs_le (by norm_num) (abs_le.mpr
      ⟨by linarith only [r.z_bounds.1], by linarith only [r.z_bounds.2]⟩)
  have hw : r.w ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
    square_le_of_abs_le (by norm_num) (abs_le.mpr
      ⟨by linarith only [r.w_bounds.1], by linarith only [r.w_bounds.2]⟩)
  have hy : r.y ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
    square_le_of_abs_le (by norm_num) (abs_le.mpr
      ⟨by linarith only [r.y_bounds.1], by linarith only [r.y_bounds.2]⟩)
  have ha : r.z ^ 2 + (r.w ^ 2 + (2 * r.y) ^ 2) ≤ 4 / 9 := by
    nlinarith only [hz, hw, hy]
  have hb : h 1 ^ 2 + (h 2 ^ 2 + h 3 ^ 2) ≤ distSq r p := by
    change _ ≤ sqNorm h
    simp [sqNorm, Fin.sum_univ_succ]
    nlinarith only [sq_nonneg (h 0), sq_nonneg (h 4), sq_nonneg (h 5), sq_nonneg (h 6)]
  have hcs_bound := mul_le_mul ha (hb.trans hball)
    (show 0 ≤ h 1 ^ 2 + (h 2 ^ 2 + h 3 ^ 2) by positivity) (by norm_num)
  let L := -(15 / 2) * (r.z * h 1 + (r.w * h 2 + 2 * r.y * h 3))
  have hL : L ^ 2 ≤ (1 / 200 : ℝ) ^ 2 := by
    dsimp only [L]
    nlinarith only [hcs, hcs_bound]
  have hLabs : |L| ≤ 1 / 200 :=
    (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by rwa [sq_abs])
  have htrace : trace (endpoint p 1) = L - (15 / 4) * (h 1 ^ 2 + h 2 ^ 2 + 2 * h 3 ^ 2) := by
    change trace (endpoint p 1) =
      -(15 / 2) * (r.z * (p.z - r.z) + (r.w * (p.w - r.w) + 2 * r.y * (p.y - r.y))) -
        (15 / 4) * ((p.z - r.z) ^ 2 + (p.w - r.w) ^ 2 + 2 * (p.y - r.y) ^ 2)
    rw [endpoint_trace]
    linear_combination -(15 / 4) * r.trace_sq
  calc
    trace (endpoint p 1) ≤ L := by
      rw [htrace]
      exact sub_le_self _ (by positivity)
    _ ≤ 1 / 200 := (le_abs_self L).trans hLabs

private theorem product_change_le {a b a' b' s : ℝ}
    (ha : |a| ≤ 2) (hb : |b| ≤ 2) (hs : 0 ≤ s)
    (ha' : |a' - a| ≤ s) (hb' : |b' - b| ≤ s) :
    |a' * b' - a * b| ≤ 4 * s + s ^ 2 := by
  have h₁ : |a * (b' - b)| ≤ 2 * s := by
    rw [abs_mul]
    exact mul_le_mul ha hb' (abs_nonneg _) (by norm_num)
  have h₂ : |b * (a' - a)| ≤ 2 * s := by
    rw [abs_mul]
    exact mul_le_mul hb ha' (abs_nonneg _) (by norm_num)
  have h₃ : |(a' - a) * (b' - b)| ≤ s ^ 2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul ha' hb' (abs_nonneg _) hs
  calc
    _ = |a * (b' - b) + b * (a' - a) + (a' - a) * (b' - b)| := by congr 1; ring
    _ ≤ (|a * (b' - b)| + |b * (a' - a)|) + |(a' - a) * (b' - b)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by linarith only [h₁, h₂, h₃]

private theorem coordinates_abs_le (r : Root) (i : Fin 7) : |coordinates r.point i| ≤ 2 := by
  apply abs_le.mpr
  fin_cases i <;> simp only [coordinates, Root.point, cons_val_zero', cons_val_succ']
  · constructor <;> linarith only [r.x_bounds.1, r.x_bounds.2]
  · constructor <;> linarith only [r.z_bounds.1, r.z_bounds.2]
  · constructor <;> linarith only [r.w_bounds.1, r.w_bounds.2]
  · constructor <;> linarith only [r.y_bounds.1, r.y_bounds.2]
  · constructor <;> linarith only [r.A_bounds.1, r.A_bounds.2]
  · constructor <;> linarith only [r.B_bounds.1, r.B_bounds.2]
  · constructor <;> linarith only [r.W_bounds.1, r.W_bounds.2]

private theorem ratioPotential_on_ball (r : Root) (p : ReducedPoint)
    (hball : distSq r p ≤ (1 / 1000 : ℝ) ^ 2) :
    -5 ≤ ratioPotential p - ratioPotential r.point := by
  let m : ℝ := 4 * (1 / 1000 : ℝ) + (1 / 1000 : ℝ) ^ 2
  have hd (i : Fin 7) : |displacement r p i| ≤ (1 / 1000 : ℝ) :=
    coord_abs_le (by norm_num) hball i
  have hp (i j : Fin 7) :
      |coordinates p i * coordinates p j - coordinates r.point i * coordinates r.point j| ≤ m :=
    product_change_le (coordinates_abs_le r i) (coordinates_abs_le r j) (by norm_num) (hd i) (hd j)
  have hWW : p.W * p.W - r.W * r.W ≤ m := (abs_le.mp (hp 6 6)).2
  have hWz : -m ≤ p.W * p.z - r.W * r.z := (abs_le.mp (hp 6 1)).1
  have hBy : -m ≤ p.B * p.y - r.B * r.y := (abs_le.mp (hp 5 3)).1
  have hBz : p.B * p.z - r.B * r.z ≤ m := (abs_le.mp (hp 5 1)).2
  have hAw : -m ≤ p.A * p.w - r.A * r.w := (abs_le.mp (hp 4 2)).1
  have hWy : p.W * p.y - r.W * r.y ≤ m := (abs_le.mp (hp 6 3)).2
  have hAz : p.A * p.z - r.A * r.z ≤ m := (abs_le.mp (hp 4 1)).2
  have hBw : -m ≤ p.B * p.w - r.B * r.w := (abs_le.mp (hp 5 2)).1
  have hWx : -m ≤ p.W * p.x - r.W * r.x := (abs_le.mp (hp 6 0)).1
  have hm : 1216 * m ≤ 5 := by norm_num [m]
  simp only [ratioPotential, Root.point]
  nlinarith only [hWW, hWz, hBy, hBz, hAw, hWy, hAz, hBw, hWx, hm]

theorem W_sq_on_ball (r : Root) (p : ReducedPoint)
    (hball : distSq r p ≤ (1 / 1000 : ℝ) ^ 2) : p.W ^ 2 ≤ 4 := by
  have hw : |p.W - r.W| ≤ 1 / 1000 := coord_abs_le (by norm_num) hball 6
  obtain ⟨hl, hu⟩ := abs_le.mp hw
  have h : p.W ^ 2 ≤ (2 : ℝ) ^ 2 := square_le_of_abs_le (by norm_num) (abs_le.mpr
    ⟨by linarith only [hl, r.W_bounds.1], by linarith only [hu, r.W_bounds.2]⟩)
  norm_num at h
  exact h

/-- The augmented quadratic bound and exact endpoint pairings imply growth on the closed ball. -/
theorem sparse_growth_of_bounds (r : Root) (p : ReducedPoint)
    (hball : distSq r p ≤ (1 / 1000 : ℝ) ^ 2)
    (hrlo : 0 ≤ p.ρ - 1) (hrhi : p.ρ - 1 ≤ 1 / 1000)
    (hl : (endpoint p 1).PosSemidef)
    (hpair : 8 * trace (endpoint p 1) ≤
      trace (lowerWeight r * endpoint p 1) + trace (upperWeight * endpoint p p.ρ))
    (hratio : 13 ≤ ratioPotential r.point)
    (hcoercive : 4 * distSq r p ≤
      displacement r p ⬝ᵥ (halfHessian (weights r) *ᵥ displacement r p) +
      20 * sqNorm (jacobian r.point *ᵥ displacement r p)) :
    7 * trace (endpoint p 1) + 7 * (p.ρ - 1) + 3 * distSq r p ≤ p.cost - r.point.cost := by
  let τ := trace (endpoint p 1)
  let d := p.ρ - 1
  let s₂ := distSq r p
  have hτ : 0 ≤ τ := hl.trace_nonneg
  have hs₂ : 0 ≤ s₂ := sqNorm_nonneg _
  have hTraceLoss : 40 * τ ^ 2 ≤ (1 / 5) * τ := by
    have h := mul_le_mul_of_nonneg_right (trace_on_ball r p hball) hτ
    nlinarith only [h]
  have hDistLoss : 16000 * s₂ ^ 2 ≤ (2 / 125) * s₂ := by
    have h := mul_le_mul_of_nonneg_right hball hs₂
    nlinarith only [h]
  have hratio' : 8 ≤ ratioPotential p := by
    linarith only [hratio, ratioPotential_on_ball r p hball]
  have hRatioGain : 8 * d ≤ d * ratioPotential p := by
    simpa only [mul_comm d] using mul_le_mul_of_nonneg_right hratio' hrlo
  have hRatioLoss : 160 * p.W ^ 2 * d ^ 2 ≤ (16 / 25) * d := calc
    _ ≤ 640 * d ^ 2 := by
      have h := mul_le_mul_of_nonneg_right (W_sq_on_ball r p hball) (sq_nonneg d)
      nlinarith only [h]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hrhi hrlo
      nlinarith only [h]
  have hQ : 4 * s₂ - 40 * τ ^ 2 - 16000 * s₂ ^ 2 ≤
      displacement r p ⬝ᵥ (halfHessian (weights r) *ᵥ displacement r p) := by
    have h := linear_residual_sqNorm_le r p hl
    change sqNorm (jacobian r.point *ᵥ displacement r p) ≤ 2 * τ ^ 2 + 800 * s₂ ^ 2 at h
    change 4 * s₂ ≤ _ at hcoercive
    linarith only [h, hcoercive]
  have hstrong : (39 / 5) * τ + (184 / 25) * d + (498 / 125) * s₂ ≤
      p.cost - r.point.cost := by
    have hpair' : 8 * τ ≤ _ := hpair
    have hcost := cost_identity r p
    change p.cost - r.point.cost =
      trace (lowerWeight r * endpoint p 1) + trace (upperWeight * endpoint p p.ρ) +
      displacement r p ⬝ᵥ (halfHessian (weights r) *ᵥ displacement r p) +
      d * ratioPotential p - 160 * p.W ^ 2 * d ^ 2 at hcost
    linarith only [hpair', hcost, hTraceLoss, hDistLoss, hRatioGain, hRatioLoss, hQ]
  change 7 * τ + 7 * d + 3 * s₂ ≤ _
  exact (by linarith only [hτ, hrlo, hs₂] :
    7 * τ + 7 * d + 3 * s₂ ≤ (39 / 5) * τ + (184 / 25) * d + (498 / 125) * s₂).trans hstrong

/-- A midpoint Gram certificate gives finite growth with both sparse PSD endpoints. -/
theorem sparse_growth_of_replay (r : Root) (p : ReducedPoint)
    {G : Matrix (Fin 7) (Fin 7) ℝ} (hG : MidpointGramCheck G)
    (hball : distSq r p ≤ (1 / 1000 : ℝ) ^ 2)
    (hrlo : 0 ≤ p.ρ - 1) (hrhi : p.ρ - 1 ≤ 1 / 1000)
    (hl : (endpoint p 1).PosSemidef) (hu : (endpoint p p.ρ).PosSemidef) :
    7 * trace (endpoint p 1) + 7 * (p.ρ - 1) + 3 * distSq r p ≤ p.cost - r.point.cost :=
  sparse_growth_of_bounds r p hball hrlo hrhi hl
    (RankOneKypGrowthMargins.trace_pairings_ge r p hl hu)
    (RankOneKypGrowthMargins.ratioPotential_ge r)
    (augmentedHessian_quadratic_ge_of_replay r hG (displacement r p))

/-- Both sparse PSD endpoints imply finite growth in the retained coordinates and ratio. -/
theorem sparse_growth (r : Root) (p : ReducedPoint)
    (hball : distSq r p ≤ (1 / 1000 : ℝ) ^ 2)
    (hrlo : 0 ≤ p.ρ - 1) (hrhi : p.ρ - 1 ≤ 1 / 1000)
    (hl : (endpoint p 1).PosSemidef) (hu : (endpoint p p.ρ).PosSemidef) :
    7 * trace (endpoint p 1) + 7 * (p.ρ - 1) + 3 * distSq r p ≤ p.cost - r.point.cost := by
  obtain ⟨G, hG⟩ := exists_midpointGramCheck
  exact sparse_growth_of_replay r p hG hball hrlo hrhi hl hu

end
end Mhd.RankOneKypSparseGrowth
