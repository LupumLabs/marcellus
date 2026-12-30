import Max.Hypotheses.PolyMax.Discrete.Basic
import Max.Hypotheses.PolyMax.Discrete.Dilation
import Max.Hypotheses.PolyMax.Persistence

/-! # Integer witnesses at every sufficiently fine resolution

Divide the rounded data by the mesh denominator, continue the selected
regular roots, then restore integer units by homogeneity.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics Filter Topology

set_option autoImplicit false
noncomputable section

def roundedSite (m : ℕ) (v : Space) (k : Fin 3) : ℤ := ⌊(m : ℝ) * v k⌋

def roundedCharge (m : ℕ) (w : ℝ) : ℤ := ⌊(m : ℝ) * w⌋

private theorem mesh_limit (w : ℝ) :
    Tendsto (fun m : ℕ => (m : ℝ)⁻¹ * roundedCharge m w) atTop (𝓝 w) := by
  have lb : Tendsto (fun m : ℕ => w - 1 / (m : ℝ)) atTop (𝓝 w) := by
    simpa using (tendsto_const_nhds (x := w)).sub tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lb tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have mp : 0 < (m : ℝ) := by exact_mod_cast hm
    rw [inv_mul_eq_div, sub_div' mp.ne', div_le_div_iff_of_pos_right mp]
    unfold roundedCharge
    linarith [Int.lt_floor_add_one ((m : ℝ) * w)]
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have mp : 0 < (m : ℝ) := by exact_mod_cast hm
    rw [inv_mul_eq_div, div_le_iff₀ mp, mul_comm]
    exact Int.floor_le _

private theorem site_limit (v : Space) :
    Tendsto (fun m : ℕ => (m : ℝ)⁻¹ • latticeSite (roundedSite m v)) atTop (𝓝 v) := by
  have h : Tendsto (fun m : ℕ => fun k => (m : ℝ)⁻¹ * roundedCharge m (v k))
      atTop (𝓝 (fun k => v k)) := tendsto_pi_nhds.mpr fun k => mesh_limit (v k)
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).tendsto _).comp h

variable {ι J : Type*} [Fintype ι] [Finite J]
  {p : ι → Space} {q : ι → ℝ} {z : J → Space}

/-- Rounding every site coordinate and every strength down after a
common dilation retains all selected regular roots in count. -/
theorem eventually_rounded (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (hz : Function.Injective z) (reg : ∀ j, Nondegenerate p q (z j)) :
    ∀ᶠ m : ℕ in atTop, Function.Injective (roundedSite m ∘ p) ∧
      (∀ i, 0 < (roundedCharge m (q i) : ℝ) * q i) ∧
      ∃ y : J → Space, Function.Injective y ∧ ∀ j,
        Nondegenerate (latticeSite ∘ roundedSite m ∘ p)
          (fun i => (roundedCharge m (q i) : ℝ)) (y j) := by
  let u (m : ℕ) := latticeSite ∘ roundedSite m ∘ p
  let v (m : ℕ) (i : ι) : ℝ := roundedCharge m (q i)
  have sites : Tendsto (fun m : ℕ => (m : ℝ)⁻¹ • u m) atTop (𝓝 p) :=
    tendsto_pi_nhds.mpr fun i => site_limit (p i)
  have charges : Tendsto (fun m : ℕ => (m : ℝ)⁻¹ • v m) atTop (𝓝 q) :=
    tendsto_pi_nhds.mpr fun i => mesh_limit (q i)
  have good := (sites.prodMk_nhds charges).eventually (regular_persistence hp hq hz reg)
  filter_upwards [eventually_gt_atTop 0,good] with m hm hm'
  have mp : 0 < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨inj,sign,y,hy,roots⟩ := hm'
  refine ⟨fun i j e => inj (congrArg (fun w => (m : ℝ)⁻¹ • latticeSite w) e),
    fun i => ?_,fun j => (m : ℝ) • y j,(smul_right_injective Space mp.ne').comp hy,fun j => ?_⟩
  · have pos : 0 < (m : ℝ)⁻¹ * v m i * q i := sign i
    rw [mul_assoc] at pos
    exact pos_of_mul_pos_right pos (inv_nonneg.mpr mp.le)
  · have h := regular_dilate (roots j) mp mp.ne'
    rwa [smul_inv_smul₀ mp.ne', smul_inv_smul₀ mp.ne'] at h

end
end Max.Hypotheses.PolyMax
