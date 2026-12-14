import Mhd.Frontiers.RankOneKypStrictTangentSparse
import Mhd.Frontiers.RankOneKypSparsePremiumRays

/-! Quantitative tangent bounds in the physical design variables. -/

namespace Mhd.RankOneKypStrictTangent

open Matrix RankOneKypCollisionBase RankOneKypGrowthData RankOneKypJointDual
open RankOneKypJointDualData RankOneKypRecoveryBounds
open RankOneKypSparsePremium (penaltyCenter entry_enclosures)

noncomputable section

private theorem product_error {a b u v : ℝ} (ha : |a - u| ≤ 1/1000)
    (hb : |v - b| ≤ 1/50000) (hu : |u| ≤ 342) (hv : |v| ≤ 5/2) :
    |a*b - u*v| ≤ 1/100 := by
  have h : |b| ≤ 3 := by
    have ht := abs_sub_abs_le_abs_sub b v
    rw [abs_sub_comm b v] at ht
    linarith only [ht, hb, hv]
  rw [show a*b - u*v = (a-u)*b + u*(b-v) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_sub_comm b v]
  have h₁ := mul_le_mul ha h (abs_nonneg b) (by norm_num : (0:ℝ) ≤ 1/1000)
  have h₂ := mul_le_mul hu hb (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 342)
  linarith only [h₁,h₂]

private theorem weight_bound (r : Root) (k : Fin 6) :
    |weights r k - physicalWeightCenter k| ≤ 1/1000 := physical_weights_bounds r k

private theorem entry_error (r : Root) (k : Fin 6) (i j : Fin 4)
    (hu : |physicalWeightCenter k| ≤ 342) (hv : |penaltyCenter i j| ≤ 5/2) :
    |weights r k * penalty r i j - physicalWeightCenter k * penaltyCenter i j| ≤ 1/100 := by
  exact product_error (weight_bound r k) (entry_enclosures r i j).1 hu hv

theorem gamma_bounds (r : Root) : 988.80 < gamma r ∧ gamma r < 988.82 := by
  have h₀ := abs_le.mp (weight_bound r 0)
  have h₁ := abs_le.mp (weight_bound r 1)
  have h₂ := abs_le.mp (weight_bound r 2)
  have h₃ := abs_le.mp (weight_bound r 3)
  norm_num [gamma, multiplier, trace, blockWeight, Fin.sum_univ_four,
    physicalWeightCenter, cons_val_two, cons_val_three] at h₀ h₁ h₂ h₃ ⊢
  constructor <;> linarith

private theorem cons_five {α : Type*} (x : α) (u : Fin 5 → α) :
    vecCons x u 5 = u 4 := rfl

local macro "bound_center" : tactic => `(tactic|
  norm_num [physicalWeightCenter, penaltyCenter, cons_val_two, cons_val_three,
    cons_val_four, cons_five])

theorem beta_bounds (r : Root) : 1777.20 < beta r ∧ beta r < 1777.34 := by
  have h₀ := abs_le.mp (entry_error r 0 0 0 (by bound_center) (by bound_center))
  have h₁ := abs_le.mp (entry_error r 1 1 1 (by bound_center) (by bound_center))
  have h₂ := abs_le.mp (entry_error r 2 2 2 (by bound_center) (by bound_center))
  have h₃ := abs_le.mp (entry_error r 3 3 3 (by bound_center) (by bound_center))
  have h₄ := abs_le.mp (entry_error r 4 0 3 (by bound_center) (by bound_center))
  have h₅ := abs_le.mp (entry_error r 5 1 2 (by bound_center) (by bound_center))
  have hs := isHermitian_iff_isSymm.mp (penalty_psd r).isHermitian
  unfold beta multiplier
  rw [trace_blockWeight, hs.apply 0 3, hs.apply 1 2]
  norm_num [physicalWeightCenter, penaltyCenter, cons_val_two, cons_val_three,
    cons_val_four, cons_five] at h₀ h₁ h₂ h₃ h₄ h₅
  constructor <;> linarith

theorem block_iff (X : Mat4) :
    X ∈ Set.range blockWeight ↔ X.IsSymm ∧ cross X = 0 := by
  rw [RankOneKypSparsePremium.range_iff]
  apply and_congr_right
  intro hs
  constructor
  · intro h
    have a : X 0 1 = 0 := congrFun (congrFun h 0) 0
    have b : X 0 2 = 0 := congrFun (congrFun h 0) 1
    have c : X 1 3 = 0 := (hs.apply 3 1).trans (congrFun (congrFun h 1) 0)
    have d : X 2 3 = 0 := (hs.apply 3 2).trans (congrFun (congrFun h 1) 1)
    funext i
    fin_cases i <;> assumption
  · intro h
    ext i j
    fin_cases i <;> fin_cases j
    · exact congrFun h 0
    · exact congrFun h 1
    · exact (hs.apply 1 3).trans (congrFun h 2)
    · exact (hs.apply 2 3).trans (congrFun h 3)

theorem sparse_costs_eq (r : Root) (δ η m : ℝ) :
    sparseCosts r δ η m = RankOneKypSparsePremium.tangentCosts r δ η m := by
  ext j
  rw [sparse_cost_iff]
  simp only [RankOneKypSparsePremium.tangentCosts, Set.mem_setOf_eq, block_iff, and_assoc,
    demand]

theorem sparse_price_eq (r : Root) (δ η m : ℝ) :
    sparsePrice r δ η m = RankOneKypSparsePremium.price r δ η m := by
  rw [sparsePrice, sparse_costs_eq, RankOneKypSparsePremium.price]

theorem sparse_nonadditive (r : Root) :
    sparsePrice r 1 1 0 + 119.7 < sparsePrice r 1 0 0 + sparsePrice r 0 1 0 := by
  simp only [sparse_price_eq]
  exact RankOneKypSparsePremium.nonadditivity r

theorem pencil_gap (r : Root) : price r 0 1 0 + 1225.94 < sparsePrice r 0 1 0 := by
  rw [sparse_price_eq, price]
  linarith only [(beta_bounds r).2, RankOneKypSparsePremium.pencil_axis_lower r]

theorem sparse_without_pencil (r : Root) {δ : ℝ} (hδ : 0 ≤ δ) (m : ℝ) :
    sparsePrice r δ 0 m = price r δ 0 m := by
  have h := sparse_minimum r hδ le_rfl m
  refine le_antisymm (h.2 ((sparse_eq_iff r hδ 0 m).mpr rfl)) ?_
  obtain ⟨d, hd, _, he⟩ := h.1
  exact (price_lower hδ hd).trans_eq he

theorem alpha_lower (r : Root) : 35 < alpha r := by
  have h := RankOneKypSparsePremium.speed_axis_lower r
  rw [← sparse_price_eq, sparse_without_pencil r (by norm_num), price] at h
  have hw := (sq_le_sq₀ r.W_pos.le (by norm_num : (0 : ℝ) ≤ 1892704 / 10^6)).mpr r.W_bounds.2.le
  linarith only [h, hw]

theorem nuclear_premium (r : Root) {η : ℝ} (hη : 0 ≤ η) (m : ℝ) :
    sparsePrice r 0 η m = price r 0 η m + η * RankOneKypSparsePremium.premium r := by
  rw [sparse_price_eq, RankOneKypSparsePremium.pure_pencil_price r hη, price, beta, gamma]
  ring

theorem premium_lower (r : Root) : 1225.94 < RankOneKypSparsePremium.premium r := by
  have h := pencil_gap r
  rw [nuclear_premium r (by norm_num)] at h
  linarith only [h]

theorem sparse_margin (r : Root) {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η) (m : ℝ) :
    sparsePrice r δ η m = sparsePrice r δ η 0 + m * gamma r := by
  simp only [sparse_price_eq]
  exact RankOneKypSparsePremium.margin_shift r hδ hη m

/-- The mixed-ray premium is positive, but smaller than the sum-of-axes prediction
by a quantity bounded below in terms of the smaller of the two perturbations. -/
theorem mixed_premium (r : Root) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (m : ℝ) :
    0 < sparsePrice r δ η m - price r δ η m ∧
      sparsePrice r δ η m - price r δ η m <
        η * RankOneKypSparsePremium.premium r - 119.7 * min δ η := by
  have h := RankOneKypSparsePremium.mixed_ray_gap r hδ hη m
  rw [← sparse_price_eq, ← sparse_price_eq, ← sparse_price_eq,
    sparse_without_pencil r (by norm_num), nuclear_premium r (by norm_num)] at h
  refine ⟨sub_pos.mpr (sparse_strict r hδ.le hη m), ?_⟩
  change sparsePrice r δ η m + _ < _ + m * gamma r at h
  unfold price at *
  linarith only [h]

end
end Mhd.RankOneKypStrictTangent
