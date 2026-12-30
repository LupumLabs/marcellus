import Max.Hypotheses.PolyMax.Energy.Newton.Limit

/-! # Newton representation from smooth kernel tests

At any continuity point away from the poles, monotone convergence
recovers the inverse-distance integral of the nonnegative density.
The finite signed residues contribute without any sign restrictions.
-/

namespace Max.Hypotheses.PolyMax.Energy.Newton

open MeasureTheory Filter Topology Laplacian
open scoped Real ENNReal

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {m : Fin n → ℝ} {f g : Space → ℝ} {x y : Space}

theorem kernel_limit (ne : x ≠ y) :
    Tendsto (fun ε => kernel x ε y) (𝓝[>] (0:ℝ)) (𝓝 (dist x y)⁻¹) := by
  have t : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have u := ((tendsto_const_nhds (x := ‖y-x‖^2)).add (t.pow 2)).sqrt
  rw [zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq (norm_nonneg _)] at u
  rw [dist_comm, dist_eq_norm]
  exact u.inv₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne.symm))

theorem integrable_kernel (ig : Integrable g) (x : Space) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun y => g y * kernel x ε y) :=
  ig.mul_bdd (smooth x hε).continuous.aestronglyMeasurable
    (Eventually.of_forall fun y => (Real.norm_of_nonneg (nonneg x ε y)).trans_le (le_inv x hε y))

theorem monotone_limit (ig : Integrable g) (pos : ∀ y, 0 ≤ g y) {L : ℝ}
    (lim : Tendsto (fun ε => ∫ y, g y * kernel x ε y) (𝓝[>] (0:ℝ)) (𝓝 L)) :
    Integrable (fun y => g y / dist x y) ∧ (∫ y, g y / dist x y) = L := by
  let t := fun i : ℕ => 1 / ((i:ℝ) + 1)
  have ht (i) : 0 < t i := by unfold t; positivity
  have h : Tendsto t atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall ht⟩
  let G := fun i y => g y * kernel x (t i) y
  let B := fun y => g y / dist x y
  have hi (i) : Integrable (G i) := integrable_kernel ig x (ht i)
  have hn (i) : 0 ≤ᵐ[volume] G i :=
    Eventually.of_forall fun y => mul_nonneg (pos y) (nonneg _ _ _)
  have mono (y) : Monotone (fun i => ENNReal.ofReal (G i y)) := by
    intro i j hij
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (pos y)
    have tji : t j ≤ t i := by unfold t; gcongr
    have ti := ht i
    have tj := ht j
    unfold kernel
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    gcongr
  have conv : ∀ᵐ y ∂volume, Tendsto (fun i => ENNReal.ofReal (G i y)) atTop
      (𝓝 (ENNReal.ofReal (B y))) := by
    have ne : ∀ᵐ y ∂volume, x ≠ y := by
      rw [ae_iff]
      simp
    filter_upwards [ne] with y hy
    apply ENNReal.tendsto_ofReal
    rw [show B y = g y * (dist x y)⁻¹ from div_eq_mul_inv _ _]
    exact ((kernel_limit hy).comp h).const_mul _
  have lim' : Tendsto (fun i => ∫⁻ y, ENNReal.ofReal (G i y)) atTop (𝓝 (ENNReal.ofReal L)) :=
    (ENNReal.tendsto_ofReal (lim.comp h)).congr fun i =>
      ofReal_integral_eq_lintegral_ofReal (hi i) (hn i)
  have eq := tendsto_nhds_unique (lintegral_tendsto_of_tendsto_of_monotone
    (fun i => (hi i).aemeasurable.ennreal_ofReal) (Eventually.of_forall mono) conv) lim'
  have bn : 0 ≤ᵐ[volume] B := Eventually.of_forall fun y => div_nonneg (pos y) dist_nonneg
  have ib : Integrable B :=
    ⟨(ig.aemeasurable.div (measurable_const.dist measurable_id).aemeasurable).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal bn).mpr (eq.trans_lt ENNReal.ofReal_lt_top)⟩
  have lp : 0 ≤ L := ge_of_tendsto' lim fun ε =>
    integral_nonneg fun y => mul_nonneg (pos y) (nonneg _ _ _)
  refine ⟨ib, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae bn) lp).mp ?_⟩
  exact (ofReal_integral_eq_lintegral_ofReal ib bn).trans eq

/-- The represented measure has finite Newton potential at the evaluation point. -/
theorem representation_of_bound (away : ∀ i, x ≠ p i) (ct : ContinuousAt f x)
    (loc : LocallyIntegrable f) {C : ℝ} (b : ∀ᶠ y in cocompact Space, ‖f y‖ ≤ C)
    (ig : Integrable g) (pos : ∀ y, 0 ≤ g y)
    (test : ∀ᶠ ε in 𝓝[>] (0:ℝ), (∫ y, g y * kernel x ε y) =
      (∫ y, f y * (Δ (kernel x ε)) y) + 4 * π * ∑ i, m i * kernel x ε (p i)) :
    Integrable (fun y => g y / dist x y) ∧
      (∫ y, g y / dist x y) = 4 * π * ((∑ i, m i / dist x (p i)) - f x) := by
  have pole (i) : Tendsto (fun ε => m i * kernel x ε (p i)) (𝓝[>] (0:ℝ))
      (𝓝 (m i / dist x (p i))) := by
    rw [div_eq_mul_inv]
    exact (kernel_limit (away i)).const_mul _
  have t := (laplacian_limit_of_bound ct loc b).add
    ((tendsto_finsetSum Finset.univ fun i _ => pole i).const_mul (4 * π))
  rw [show -4 * π * f x + 4 * π * (∑ i, m i / dist x (p i)) =
    4 * π * ((∑ i, m i / dist x (p i)) - f x) by ring] at t
  apply monotone_limit ig pos
  refine t.congr' ?_
  exact test.mono fun _ h => h.symm

/-- Newton representation for a function tending to zero at infinity. -/
theorem representation (away : ∀ i, x ≠ p i) (ct : ContinuousAt f x)
    (loc : LocallyIntegrable f) (lim : Tendsto f (cocompact Space) (𝓝 0))
    (ig : Integrable g) (pos : ∀ y, 0 ≤ g y)
    (test : ∀ ε : ℝ, 0 < ε → (∫ y, g y * kernel x ε y) =
      (∫ y, f y * (Δ (kernel x ε)) y) + 4 * π * ∑ i, m i * kernel x ε (p i)) :
    Integrable (fun y => g y / dist x y) ∧
      (∫ y, g y / dist x y) = 4 * π * ((∑ i, m i / dist x (p i)) - f x) :=
  representation_of_bound away ct loc (bounded_tail lim) ig pos
    ((eventually_mem_nhdsWithin).mono fun ε hε => test ε hε)

end
end Max.Hypotheses.PolyMax.Energy.Newton
