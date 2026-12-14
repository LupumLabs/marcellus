import Mhd.Frontiers.RankOneKypPencilEntries
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FunProp

/-! Strict prices with fixed separation, pencil displacement and margin. -/

namespace Mhd.RankOneKypStrictProfile

open Matrix Filter Topology RankOneKypWitness RankOneKypTraceGap

variable {U : Mat4 ℝ} {a b W ρ t m : ℝ}

private theorem posDef_near {A : ℝ → Mat4 ℝ} (hc : Continuous A)
    (hs : ∀ w, (A w).IsSymm) (h : (A W).PosDef) : ∀ᶠ w in 𝓝 W, (A w).PosDef := by
  have principal {n : ℕ} {f : Fin n → Fin 4} (hf : Function.Injective f) :
      ∀ᶠ w in 𝓝 W, 0 < ((A w).submatrix f f).det := by
    have cont : Continuous (fun w => (A w).submatrix f f) := by
      apply continuous_matrix
      intro i j
      exact (continuous_apply_apply (f i) (f j)).comp hc
    exact continuousAt_const.eventually_lt cont.matrix_det.continuousAt (h.submatrix hf).det_pos
  have h1 : ∀ᶠ w in 𝓝 W, 0 < A w 0 0 :=
    continuousAt_const.eventually_lt ((continuous_apply_apply 0 0).comp hc).continuousAt
      h.diag_pos
  have h4 : ∀ᶠ w in 𝓝 W, 0 < (A w).det :=
    continuousAt_const.eventually_lt hc.matrix_det.continuousAt h.det_pos
  filter_upwards [h1, principal (Fin.castLE_injective (show 2 ≤ 4 by decide)),
    principal (Fin.castLE_injective (show 3 ≤ 4 by decide)), h4] with w h₁ h₂ h₃ h₄
  apply posDef_of_positive_minors (hs w) h₁
  · rw [det_fin_two] at h₂
    change 0 < A w 0 0 * A w 1 1 - A w 0 1 * A w 1 0 at h₂
    rw [(hs w).apply 0 1] at h₂
    exact h₂
  · rw [det_fin_three] at h₃
    have c1 : Fin.castLE (show 3 ≤ 4 by decide) 1 = 1 := rfl
    have c2 : Fin.castLE (show 3 ≤ 4 by decide) 2 = 2 := rfl
    simp only [submatrix_apply, Fin.castLE_zero, c1, c2] at h₃
    rw [(hs w).apply 0 1, (hs w).apply 0 2, (hs w).apply 1 2] at h₃
    unfold leadingMinor3 minor2
    linarith only [h₃]
  · rwa [leadingMinor4_eq_det (hs w)]

theorem feasible_near (h : StrictFeasible U a b W ρ t m) :
    ∀ᶠ V in 𝓝 W, StrictFeasible U a b V ρ t m := by
  have near (r : ℝ) (hr : (pencil U a b (W*r) t - m • 1).PosDef) :
      ∀ᶠ V in 𝓝 W, (pencil U a b (V*r) t - m • 1).PosDef := by
    apply posDef_near (A := fun V => pencil U a b (V*r) t - m • 1) _
      (fun _ => (pencil_isSymm h.symmetric ..).sub (isSymm_one.smul _)) hr
    unfold pencil
    fun_prop
  have hw := near 1 (by simpa using h.pencil_w)
  simp only [mul_one] at hw
  filter_upwards [lt_mem_nhds h.w_pos, hw, near ρ h.pencil_v] with V hv h₁ h₂
  exact { h with w_pos := hv, pencil_w := h₁, pencil_v := h₂ }

/-- The storage family is a restriction on U alone. Both rotations and W remain real. -/
def costs (family : Mat4 ℝ → Prop) (δ η margin : ℝ) : Set ℝ :=
  {J | ∃ U a b W, family U ∧ StrictFeasible U a b W (1 + δ) (4 / 3 - η) margin ∧
    32 * W ^ 2 * (1 + δ) * (7 - 5 * (1 + δ)) = J}

variable {family : Mat4 ℝ → Prop} {δ η J : ℝ}

/-- Even with the entire storage matrix and both rotations frozen, one can lower W. -/
theorem improve (h : StrictFeasible U a b W ρ t m) :
    ∃ V, StrictFeasible U a b V ρ t m ∧
      32 * V ^ 2 * ρ * (7 - 5 * ρ) < 32 * W ^ 2 * ρ * (7 - 5 * ρ) := by
  obtain ⟨V, hf, hv⟩ := ((feasible_near h).filter_mono
    (nhdsWithin_le_nhds : 𝓝[<] W ≤ 𝓝 W) |>.and self_mem_nhdsWithin).exists
  have hs : V ^ 2 < W ^ 2 := pow_lt_pow_left₀ (show V < W from hv) hf.w_pos.le (by decide)
  exact ⟨V, hf, mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hs (by norm_num))
      (zero_lt_one.trans h.rho_lower)) (by linarith only [h.rho_upper])⟩

theorem cheaper (h : J ∈ costs family δ η m) : ∃ K ∈ costs family δ η m, K < J := by
  obtain ⟨U, a, b, W, hu, hf, rfl⟩ := h
  obtain ⟨V, hv, hlt⟩ := improve hf
  exact ⟨_, ⟨U, a, b, V, hu, hv, rfl⟩, hlt⟩

theorem no_minimum : ¬ ∃ J, IsLeast (costs family δ η m) J := by
  rintro ⟨J, hJ, hmin⟩
  obtain ⟨K, hK, hlt⟩ := cheaper hJ
  exact hlt.not_ge (hmin hK)

private theorem relax {A : Mat4 ℝ} {n : ℝ} (h : (A - m • 1).PosDef) (hn : n ≤ m) :
    (A - n • 1).PosDef := by
  have hp := h.add_posSemidef (PosSemidef.one.smul (sub_nonneg.mpr hn))
  rwa [sub_smul, ← add_sub_assoc, sub_add_cancel] at hp

theorem weaken_margin {n : ℝ} (hn : 0 < n) (hle : n ≤ m) :
    costs family δ η m ⊆ costs family δ η n := by
  rintro J ⟨U, a, b, W, hu, h, rfl⟩
  refine ⟨U, a, b, W, hu, ?_, rfl⟩
  exact { h with
    margin_pos := hn
    pencil_w := relax h.pencil_w hle
    pencil_v := relax h.pencil_v hle }

end Mhd.RankOneKypStrictProfile
