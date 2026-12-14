import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.Refutation

/-! Product theorem for compatible volume and skeleton lifts over a
subspace `B ≤ W` standing for the cellwise gradients `⊕ ∇H¹₀(K)`. With `g = P_W h`,
`joint_restriction` gives `∑ ‖P_{B_K} h‖² = ‖P_B h‖² ≤ ‖g‖²`.
`product_lift` gives `‖σ + v‖ ≤ C_v C_e ‖g‖` for a volume lift
`σ` with the divergences of `h` and a skeleton lift `v` with the residual functional. Equal
functionals then force `‖h‖ ≤ ‖σ + v‖` on the native-orthogonal fields. These are abstract
implications. The identification of `‖P_{B_K} h‖` with the dual norm of `div h` on `K`, and the
existence of lifts with given constants, are premises. No constant is evaluated here. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling

noncomputable section

open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (W B : Submodule ℝ E) [W.HasOrthogonalProjection] [B.HasOrthogonalProjection]

/-- For `B ≤ W` the cell data of `h` are those of `g = P_W h`: `P_B (P_W h) = P_B h`. -/
theorem projection_projection_of_le (hBW : B ≤ W) (h : E) :
    B.starProjection (W.starProjection h) = B.starProjection h :=
  DFunLike.congr_fun (starProjection_comp_starProjection_of_le hBW) h

section Family

variable {ι : Type*} [Fintype ι] (Bf : ι → Submodule ℝ E) [∀ i, (Bf i).HasOrthogonalProjection]

/-- For pairwise orthogonal `Bf i`, the projection onto their supremum is the sum. -/
theorem projection_iSup_eq_sum
    (horth : Pairwise fun i j => ∀ x ∈ Bf i, ∀ y ∈ Bf j, inner ℝ x y = 0)
    [(⨆ i, Bf i).HasOrthogonalProjection] (h : E) :
    (⨆ i, Bf i).starProjection h = ∑ i, (Bf i).starProjection h := by
  apply eq_starProjection_of_mem_orthogonal
  · exact sum_mem fun i _ => mem_iSup_of_mem i ((Bf i).starProjection_apply_mem h)
  · rw [mem_orthogonal]
    intro u hu
    refine iSup_induction Bf (motive := fun u => inner ℝ u (h - ∑ i, (Bf i).starProjection h) = 0)
      hu (fun j x hx => ?_) (inner_zero_left _) fun x y hx hy => by
        rw [inner_add_left, hx, hy, add_zero]
    rw [inner_sub_right, inner_sum, Finset.sum_eq_single j]
    · rw [← inner_sub_right]
      exact inner_right_of_mem_orthogonal hx ((Bf j).sub_starProjection_mem_orthogonal h)
    · intro i _ hij
      rw [real_inner_comm]
      exact horth hij _ ((Bf i).starProjection_apply_mem h) _ hx
    · simp

/-- The squared norm of a sum of pairwise orthogonal projections adds up. -/
theorem norm_sq_sum_projection
    (horth : Pairwise fun i j => ∀ x ∈ Bf i, ∀ y ∈ Bf j, inner ℝ x y = 0) (h : E) :
    ‖∑ i, (Bf i).starProjection h‖ ^ 2 = ∑ i, ‖(Bf i).starProjection h‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.sum_eq_single i, real_inner_self_eq_norm_sq]
  · intro j _ hji
    exact horth (Ne.symm hji) _ ((Bf i).starProjection_apply_mem h) _
      ((Bf j).starProjection_apply_mem h)
  · simp

/-- For pairwise orthogonal `Bf i ≤ W`, the cell data add up to the squared
projection onto `⨆ i, Bf i`, which is at most `‖P_W h‖²`. The joint restriction constant is
one; no factor for the number of cells enters. -/
theorem joint_restriction (horth : Pairwise fun i j => ∀ x ∈ Bf i, ∀ y ∈ Bf j, inner ℝ x y = 0)
    [(⨆ i, Bf i).HasOrthogonalProjection] (hle : ∀ i, Bf i ≤ W) (h : E) :
    ∑ i, ‖(Bf i).starProjection h‖ ^ 2 = ‖(⨆ i, Bf i).starProjection h‖ ^ 2 ∧
      ‖(⨆ i, Bf i).starProjection h‖ ^ 2 ≤ ‖W.starProjection h‖ ^ 2 := by
  refine ⟨by rw [projection_iSup_eq_sum Bf horth, norm_sq_sum_projection Bf horth], ?_⟩
  rw [← projection_projection_of_le W _ (iSup_le hle)]
  exact norm_sq_projection_le _ _

end Family

/-- Under `B ≤ W`, `P_B σ = P_B h` and `P_W v = P_W h - P_W σ`, the skeleton lift has
zero cell data `P_B v = 0`. -/
theorem lift_cell_data_zero (hBW : B ≤ W) {h σ v : E}
    (hσB : B.starProjection σ = B.starProjection h)
    (hvW : W.starProjection v = W.starProjection h - W.starProjection σ) :
    B.starProjection v = 0 := by
  rw [← projection_projection_of_le W B hBW v, hvW, map_sub, projection_projection_of_le W B hBW,
    projection_projection_of_le W B hBW, hσB, sub_self]

private theorem sq_add_mul_le (a b c d : ℝ) :
    (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a * d - b * c)]

/-- The scalar estimate used by `product_lift`, with `a = √(C_v² - 1)` and `s = √(C_e² - 1)`. -/
private theorem product_lift_scalar {Cv Ce d q t z y p x : ℝ} (hCv : 1 ≤ Cv) (hCe : 1 ≤ Ce)
    (hd : 0 ≤ d) (ht : 0 ≤ t) (hz : 0 ≤ z) (hy : 0 ≤ y) (hp : 0 ≤ p) (hx : 0 ≤ x)
    (hzt : z ^ 2 + t ^ 2 ≤ (Cv ^ 2 - 1) * d ^ 2) (hyp : y ^ 2 ≤ (Ce ^ 2 - 1) * p ^ 2)
    (hpq : p ≤ q + t) (hxzy : x ≤ z + y) :
    x ^ 2 ≤ (Cv ^ 2 * Ce ^ 2 - 1) * (d ^ 2 + q ^ 2) := by
  obtain ⟨A, hA0, hA2⟩ : ∃ A : ℝ, 0 ≤ A ∧ A ^ 2 = Cv ^ 2 - 1 :=
    ⟨Real.sqrt (Cv ^ 2 - 1), Real.sqrt_nonneg _, Real.sq_sqrt (by nlinarith)⟩
  obtain ⟨S, hS0, hS2⟩ : ∃ S : ℝ, 0 ≤ S ∧ S ^ 2 = Ce ^ 2 - 1 :=
    ⟨Real.sqrt (Ce ^ 2 - 1), Real.sqrt_nonneg _, Real.sq_sqrt (by nlinarith)⟩
  have hySp : y ≤ S * p := by
    refine (pow_le_pow_iff_left₀ hy (mul_nonneg hS0 hp) two_ne_zero).mp ?_
    rw [mul_pow, hS2]
    exact hyp
  have hzt' : z + S * t ≤ Ce * A * d := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
    calc (z + S * t) ^ 2 = (1 * z + S * t) ^ 2 := by ring
      _ ≤ (1 ^ 2 + S ^ 2) * (z ^ 2 + t ^ 2) := sq_add_mul_le 1 S z t
      _ = Ce ^ 2 * (z ^ 2 + t ^ 2) := by rw [hS2]; ring
      _ ≤ Ce ^ 2 * (A ^ 2 * d ^ 2) := by
        rw [hA2]
        exact mul_le_mul_of_nonneg_left hzt (sq_nonneg Ce)
      _ = (Ce * A * d) ^ 2 := by ring
  have hSp := mul_le_mul_of_nonneg_left hpq hS0
  rw [mul_add] at hSp
  have hxle : x ≤ Ce * A * d + S * q := by linarith
  calc x ^ 2 ≤ (Ce * A * d + S * q) ^ 2 := pow_le_pow_left₀ hx hxle 2
    _ ≤ ((Ce * A) ^ 2 + S ^ 2) * (d ^ 2 + q ^ 2) := sq_add_mul_le (Ce * A) S d q
    _ = (Cv ^ 2 * Ce ^ 2 - 1) * (d ^ 2 + q ^ 2) := by rw [mul_pow, hA2, hS2]; ring

/-- For `B ≤ W`, a volume lift `σ` with `P_B σ = P_B h` and
`‖σ‖ ≤ C_v ‖P_B h‖`, and a skeleton lift `v` with `P_W v = P_W h - P_W σ` and
`‖v‖ ≤ C_e ‖P_W v‖`, give `‖σ + v‖ ≤ C_v C_e ‖P_W h‖` when `1 ≤ C_v` and `1 ≤ C_e`.
The counterexamples for the two lower bounds are
`Controls.Lift.volume_constant_required` and `Controls.Lift.skeleton_constant_required`. -/
theorem product_lift (hBW : B ≤ W) {h σ v : E} {Cv Ce : ℝ} (hCv : 1 ≤ Cv) (hCe : 1 ≤ Ce)
    (hσB : B.starProjection σ = B.starProjection h) (hσ : ‖σ‖ ≤ Cv * ‖B.starProjection h‖)
    (hvW : W.starProjection v = W.starProjection h - W.starProjection σ)
    (hv : ‖v‖ ≤ Ce * ‖W.starProjection v‖) :
    ‖σ + v‖ ≤ Cv * Ce * ‖W.starProjection h‖ := by
  have hgBB : B.starProjection h ∈ B := B.starProjection_apply_mem h
  have hgBW : W.starProjection (B.starProjection h) = B.starProjection h :=
    W.starProjection_eq_self_iff.mpr (hBW hgBB)
  -- `g = g_B + g_H` with `g_H ⊥ g_B`.
  have hgH : W.starProjection h - B.starProjection h ∈ Bᗮ := by
    rw [← projection_projection_of_le W B hBW h]
    exact B.sub_starProjection_mem_orthogonal _
  have hsplit : ‖W.starProjection h‖ ^ 2 =
      ‖B.starProjection h‖ ^ 2 + ‖W.starProjection h - B.starProjection h‖ ^ 2 := by
    rw [← norm_sq_add_of_inner_eq_zero (inner_right_of_mem_orthogonal hgBB hgH),
      add_sub_cancel]
  -- `σ = g_B + e` with `e ⊥ B`.
  have hσe : σ = B.starProjection h + (σ - B.starProjection h) := by abel
  have heB : σ - B.starProjection h ∈ Bᗮ := by
    rw [← B.starProjection_apply_eq_zero_iff, map_sub, hσB, B.starProjection_eq_self_iff.mpr hgBB,
      sub_self]
  have hσsplit : ‖σ‖ ^ 2 = ‖B.starProjection h‖ ^ 2 + ‖σ - B.starProjection h‖ ^ 2 := by
    rw [← norm_sq_add_of_inner_eq_zero (inner_right_of_mem_orthogonal hgBB heB), ← hσe]
  have hσ2 : ‖σ‖ ^ 2 ≤ Cv ^ 2 * ‖B.starProjection h‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hσ 2
  have hepyth := W.norm_sq_eq_add_norm_sq_starProjection (σ - B.starProjection h)
  -- The skeleton lift sees `g_H - P_W e`.
  have hvW' : W.starProjection v = (W.starProjection h - B.starProjection h) -
      W.starProjection (σ - B.starProjection h) := by
    rw [hvW, map_sub W.starProjection σ, hgBW]
    abel
  have hvpyth := W.norm_sq_eq_add_norm_sq_starProjection v
  have hv2 : ‖v‖ ^ 2 ≤ Ce ^ 2 * ‖W.starProjection v‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hv 2
  have hp : ‖W.starProjection v‖ ≤ ‖W.starProjection h - B.starProjection h‖ +
      ‖W.starProjection (σ - B.starProjection h)‖ := by
    rw [hvW']
    exact norm_sub_le _ _
  -- The stream part of `σ + v`.
  have hWo : Wᗮ.starProjection (σ + v) =
      Wᗮ.starProjection (σ - B.starProjection h) + Wᗮ.starProjection v := by
    have hσv : σ + v = B.starProjection h + ((σ - B.starProjection h) + v) := by abel
    rw [hσv, map_add, map_add,
      Wᗮ.starProjection_apply_eq_zero_iff.mpr (W.le_orthogonal_orthogonal (hBW hgBB)), zero_add]
  have hx : ‖Wᗮ.starProjection (σ + v)‖ ≤
      ‖Wᗮ.starProjection (σ - B.starProjection h)‖ + ‖Wᗮ.starProjection v‖ := by
    rw [hWo]
    exact norm_add_le _ _
  have hW : W.starProjection (σ + v) = W.starProjection h := by
    rw [map_add, hvW]
    abel
  have hsum := W.norm_sq_eq_add_norm_sq_starProjection (σ + v)
  rw [hW] at hsum
  have hcore := product_lift_scalar (d := ‖B.starProjection h‖) hCv hCe (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (by linarith)
    (by linarith) hp hx
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [hsum]
  calc ‖W.starProjection h‖ ^ 2 + ‖Wᗮ.starProjection (σ + v)‖ ^ 2
      ≤ ‖W.starProjection h‖ ^ 2 + (Cv ^ 2 * Ce ^ 2 - 1) * (‖B.starProjection h‖ ^ 2 +
          ‖W.starProjection h - B.starProjection h‖ ^ 2) := by linarith
    _ = (Cv * Ce * ‖W.starProjection h‖) ^ 2 := by rw [← hsplit]; ring

/-- Equal functionals force `‖h‖ ≤ ‖u‖` for a represented `h ∈ X ⊓ Zᗮ`, when the represented
streams `X ⊓ Wᗮ` lie in the native kernel `Z`, `u ∈ X` and `P_W u = P_W h`. -/
theorem norm_le_of_same_functional (X Z : Submodule ℝ E) (hXZ : X ⊓ Wᗮ ≤ Z) {h u : E}
    (hhX : h ∈ X) (huX : u ∈ X) (hhZ : h ∈ Zᗮ)
    (hfun : W.starProjection u = W.starProjection h) : ‖h‖ ≤ ‖u‖ := by
  have hdiff : u - h ∈ Z := hXZ (mem_inf.mpr ⟨X.sub_mem huX hhX,
    W.starProjection_apply_eq_zero_iff.mp (by rw [map_sub, hfun, sub_self])⟩)
  have hpyth := norm_sq_add_of_inner_eq_zero
    (inner_left_of_mem_orthogonal hdiff hhZ : inner ℝ h (u - h) = 0)
  rw [add_sub_cancel] at hpyth
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    (by nlinarith [sq_nonneg ‖u - h‖])

/-- Right-inverse form. With represented lifts `σ, v ∈ X` meeting `product_lift`, a
represented field `h ∈ X ⊓ Zᗮ` with `X ⊓ Wᗮ ≤ Z` has `‖h‖ ≤ C_v C_e ‖P_W h‖`, the comparison
`minimumError Z 0 h ≤ C_v C_e · minimumError Wᗮ 0 h` and the floor `(C_v C_e)⁻²`. -/
theorem comparison_of_product_lift (X Z : Submodule ℝ E) [Z.HasOrthogonalProjection]
    (hXZ : X ⊓ Wᗮ ≤ Z) (hBW : B ≤ W) {h σ v : E} {Cv Ce : ℝ} (hCv : 1 ≤ Cv) (hCe : 1 ≤ Ce)
    (hhX : h ∈ X) (hhZ : h ∈ Zᗮ) (hσX : σ ∈ X) (hvX : v ∈ X)
    (hσB : B.starProjection σ = B.starProjection h) (hσ : ‖σ‖ ≤ Cv * ‖B.starProjection h‖)
    (hvW : W.starProjection v = W.starProjection h - W.starProjection σ)
    (hv : ‖v‖ ≤ Ce * ‖W.starProjection v‖) :
    ‖h‖ ≤ Cv * Ce * ‖W.starProjection h‖ ∧
      minimumError Z 0 h ≤ Cv * Ce * minimumError Wᗮ 0 h ∧
      ((Cv * Ce) ^ 2)⁻¹ * ‖h‖ ^ 2 ≤ ‖W.starProjection h‖ ^ 2 := by
  have hfun : W.starProjection (σ + v) = W.starProjection h := by
    rw [map_add, hvW]
    abel
  have hle := (norm_le_of_same_functional W X Z hXZ hhX (X.add_mem hσX hvX) hhZ hfun).trans
    (product_lift W B hBW hCv hCe hσB hσ hvW hv)
  refine ⟨hle, ?_, (floor_iff_comparison W h (by positivity)).mpr hle⟩
  rw [minimumError_streams, minimumError_of_mem_orthogonal Z hhZ]
  exact hle

/-- The acceptance test. Under `comparison_of_product_lift`, `C_v C_e ≤ 21/10` gives the floor
`100/441` on `h`. -/
theorem floor_of_product_lift (X Z : Submodule ℝ E) [Z.HasOrthogonalProjection]
    (hXZ : X ⊓ Wᗮ ≤ Z) (hBW : B ≤ W) {h σ v : E} {Cv Ce : ℝ} (hCv : 1 ≤ Cv) (hCe : 1 ≤ Ce)
    (hprod : Cv * Ce ≤ 21 / 10) (hhX : h ∈ X) (hhZ : h ∈ Zᗮ) (hσX : σ ∈ X) (hvX : v ∈ X)
    (hσB : B.starProjection σ = B.starProjection h) (hσ : ‖σ‖ ≤ Cv * ‖B.starProjection h‖)
    (hvW : W.starProjection v = W.starProjection h - W.starProjection σ)
    (hv : ‖v‖ ≤ Ce * ‖W.starProjection v‖) :
    100 / 441 * ‖h‖ ^ 2 ≤ ‖W.starProjection h‖ ^ 2 := by
  have hle := (comparison_of_product_lift W B X Z hXZ hBW hCv hCe hhX hhZ hσX hvX hσB hσ hvW
    hv).1
  have hP := norm_nonneg (W.starProjection h)
  have hh := norm_nonneg h
  have h21 : ‖h‖ ≤ 21 / 10 * ‖W.starProjection h‖ :=
    hle.trans (mul_le_mul_of_nonneg_right hprod hP)
  nlinarith [mul_self_le_mul_self hh h21]

/-- A witness bounds every product lift from below. If `P_H q` meets the hypotheses of
`projection_quotient_lt_of_witness` with `H ≤ X ⊓ Zᗮ`, any lifts for it as in
`comparison_of_product_lift` have `1 < (C_v C_e)² β`. -/
theorem product_lift_gt_of_witness (H X Z : Submodule ℝ E) [H.HasOrthogonalProjection]
    [Z.HasOrthogonalProjection] (hHX : H ≤ X) (hHZ : H ≤ Zᗮ) (hXZ : X ⊓ Wᗮ ≤ Z) (hBW : B ≤ W)
    {q z : E} (hz : z ∈ Wᗮ) {N s e β : ℝ} (hN : N ≤ ‖q‖ ^ 2) (hs : ‖q - z‖ ≤ s)
    (he : ‖q - H.starProjection q‖ ≤ e) (hNe : e ^ 2 < N) (hβ : (s + e) ^ 2 < β * (N - e ^ 2))
    {σ v : E} {Cv Ce : ℝ} (hCv : 1 ≤ Cv) (hCe : 1 ≤ Ce) (hσX : σ ∈ X) (hvX : v ∈ X)
    (hσB : B.starProjection σ = B.starProjection (H.starProjection q))
    (hσ : ‖σ‖ ≤ Cv * ‖B.starProjection (H.starProjection q)‖)
    (hvW : W.starProjection v = W.starProjection (H.starProjection q) - W.starProjection σ)
    (hv : ‖v‖ ≤ Ce * ‖W.starProjection v‖) : 1 < (Cv * Ce) ^ 2 * β := by
  have hmem := H.starProjection_apply_mem q
  obtain ⟨hne, hlt⟩ := projection_quotient_lt_of_witness W H hz hN hs he hNe hβ
  have hfloor := (comparison_of_product_lift W B X Z hXZ hBW hCv hCe (hHX hmem) (hHZ hmem) hσX
    hvX hσB hσ hvW hv).2.2
  have hpos : 0 < ‖H.starProjection q‖ ^ 2 := by positivity
  have hC2 : 0 < (Cv * Ce) ^ 2 := by positivity
  have hinv : ((Cv * Ce) ^ 2)⁻¹ < β := by
    by_contra hge
    nlinarith [mul_le_mul_of_nonneg_right (not_lt.mp hge) hpos.le]
  have h1 := mul_lt_mul_of_pos_left hinv hC2
  rwa [mul_inv_cancel₀ hC2.ne'] at h1

/-- Conditional order-64 instance. Under the bounds of `refutes_floor_order64` and
`H ≤ X ⊓ Zᗮ`, any product lift for `P_H q` has `C_v C_e > 202788/10⁵`. -/
theorem product_lift_gt_order64 (H X Z : Submodule ℝ E) [H.HasOrthogonalProjection]
    [Z.HasOrthogonalProjection] (hHX : H ≤ X) (hHZ : H ≤ Zᗮ) (hXZ : X ⊓ Wᗮ ≤ Z) (hBW : B ≤ W)
    {q z : E} (hz : z ∈ Wᗮ) (hN : 1 - 1 / 10 ^ 14 ≤ ‖q‖ ^ 2)
    (hs : ‖q - z‖ ≤ 4931253 / 10 ^ 7) (he : ‖q - H.starProjection q‖ ≤ 3 / 10 ^ 7)
    {σ v : E} {Cv Ce : ℝ} (hCv : 1 ≤ Cv) (hCe : 1 ≤ Ce) (hσX : σ ∈ X) (hvX : v ∈ X)
    (hσB : B.starProjection σ = B.starProjection (H.starProjection q))
    (hσ : ‖σ‖ ≤ Cv * ‖B.starProjection (H.starProjection q)‖)
    (hvW : W.starProjection v = W.starProjection (H.starProjection q) - W.starProjection σ)
    (hv : ‖v‖ ≤ Ce * ‖W.starProjection v‖) : 202788 / 10 ^ 5 < Cv * Ce := by
  obtain ⟨hNe, hβ, hc⟩ := order64_closing_arithmetic
  have h1 := product_lift_gt_of_witness W B H X Z hHX hHZ hXZ hBW hz hN hs he hNe hβ hCv hCe
    hσX hvX hσB hσ hvW hv
  by_contra hle
  have hsq : (Cv * Ce) ^ 2 ≤ (202788 / 10 ^ 5) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (not_lt.mp hle) 2
  nlinarith

namespace Controls.Lift

abbrev Space := EuclideanSpace ℝ (Fin 1)

def unit : Space := !₂[1]

private theorem unit_sq : ‖unit‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  norm_num [unit]

/-- `1 ≤ C_v` cannot be dropped from `product_lift`. With `W = ⊤`, `B = ⊥`, `h = v = 1`, `σ = 0`,
`C_v = 1/2`, `C_e = 1` every other hypothesis holds and `‖σ + v‖ = 1 > C_v C_e ‖P_W h‖`. -/
theorem volume_constant_required :
    (⊥ : Submodule ℝ Space) ≤ ⊤ ∧
      (⊥ : Submodule ℝ Space).starProjection 0 = (⊥ : Submodule ℝ Space).starProjection unit ∧
      ‖(0 : Space)‖ ≤ 1 / 2 * ‖(⊥ : Submodule ℝ Space).starProjection unit‖ ∧
      (⊤ : Submodule ℝ Space).starProjection unit =
        (⊤ : Submodule ℝ Space).starProjection unit - (⊤ : Submodule ℝ Space).starProjection 0 ∧
      ‖unit‖ ≤ 1 * ‖(⊤ : Submodule ℝ Space).starProjection unit‖ ∧
      ¬ ‖0 + unit‖ ≤ 1 / 2 * 1 * ‖(⊤ : Submodule ℝ Space).starProjection unit‖ := by
  have hu : ‖unit‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [unit_sq]; norm_num)
  refine ⟨bot_le, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [starProjection_bot, starProjection_top, hu]
  norm_num

/-- `1 ≤ C_e` cannot be dropped from `product_lift`. With `W = B = ⊤`, `h = σ = 1`, `v = 0`,
`C_v = 1`, `C_e = 1/2` every other hypothesis holds and `‖σ + v‖ = 1 > C_v C_e ‖P_W h‖`. -/
theorem skeleton_constant_required :
    (⊤ : Submodule ℝ Space) ≤ ⊤ ∧
      ‖unit‖ ≤ 1 * ‖(⊤ : Submodule ℝ Space).starProjection unit‖ ∧
      (⊤ : Submodule ℝ Space).starProjection 0 =
        (⊤ : Submodule ℝ Space).starProjection unit -
          (⊤ : Submodule ℝ Space).starProjection unit ∧
      ‖(0 : Space)‖ ≤ 1 / 2 * ‖(⊤ : Submodule ℝ Space).starProjection 0‖ ∧
      ¬ ‖unit + 0‖ ≤ 1 * (1 / 2) * ‖(⊤ : Submodule ℝ Space).starProjection unit‖ := by
  have hu : ‖unit‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [unit_sq]; norm_num)
  refine ⟨le_rfl, ?_, ?_, ?_, ?_⟩ <;>
    simp [starProjection_top, hu]
  norm_num

end Controls.Lift

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling
