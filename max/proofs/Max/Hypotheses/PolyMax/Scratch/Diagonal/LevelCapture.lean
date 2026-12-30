import Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelGeneric
import Max.Hypotheses.Electrostatics.ExteriorStability

/-! # A uniform radius for every inverse image

For an array at nonzero bias c, the closed ball with radius
‖p‖ + √(∑|qᵢ|/‖c‖) contains every cleared zero, uniformly over all signings.
This radius depends continuously on all parameters even when the net charge
or dipole vanishes. The cleared map is jointly smooth to order two.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelCapture

open Electrostatics LevelBranch LevelBias Filter Topology Finset
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c x : Space} {r : ℝ}

def radius (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) :=
  ‖p‖ + Real.sqrt ((∑ i, ‖q i‖) / ‖c‖)

theorem field_bound (q : Fin n → ℝ) (hr : 0 < r) (far : ∀ i, r ≤ dist x (p i)) :
    ‖field p q x‖ ≤ (∑ i, ‖q i‖) / r^2 := by
  rw [field,sum_div]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  have pos := hr.trans_le (far i)
  rw [norm_smul,weight,← dist_eq_norm,norm_div,norm_pow,Real.norm_of_nonneg dist_nonneg]
  calc
    _ = ‖q i‖ / dist x (p i)^2 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (pow_le_pow_left₀ hr.le (far i) _)

theorem bound (hc : c ≠ 0) (h : H p q c x = 0) : ‖x‖ ≤ radius p q c := by
  rcases zeros.mp h with ⟨i,rfl⟩ | ⟨_,eq⟩
  · exact (norm_le_pi_norm p i).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  by_contra! large
  unfold radius at large
  have gap := lt_sub_iff_add_lt'.mpr large
  have hr := (Real.sqrt_nonneg _).trans_lt gap
  have far (i) : ‖x‖ - ‖p‖ ≤ dist x (p i) := by
    rw [dist_eq_norm]
    exact (sub_le_sub_left (norm_le_pi_norm p i) _).trans (norm_sub_norm_le _ _)
  have le := field_bound q hr far
  rw [eq,le_div_iff₀ (sq_pos_of_pos hr)] at le
  rw [Real.sqrt_lt' hr,div_lt_iff₀ (norm_pos_iff.mpr hc),mul_comm] at gap
  exact gap.not_ge le

def G (t : Param (Fin n)) := H t.1 t.2.1 t.2.2

theorem smooth (n : ℕ) :
    ContDiff ℝ 2 (Function.uncurry (G (n := n))) := by
  let Z := Param (Fin n) × Space
  have D (i : Fin n) : ContDiff ℝ 2 (fun z : Z => z.2 - z.1.1 i) := by
    unfold Z
    fun_prop
  have A (s : Finset (Fin n)) :
      ContDiff ℝ 2 (fun z : Z => Index.factor z.1.1 s z.2) := by
    unfold Index.factor
    simp only [dist_eq_norm]
    exact contDiff_prod (f := fun i (z : Z) => ‖z.2 - z.1.1 i‖^3)
      fun i _ => Index.contDiff_norm_cube.comp (D i)
  have B : ContDiff ℝ 2 (fun z : Z => Index.cleared z.1.1 z.1.2.1 z.2) := by
    apply ContDiff.sum
    intro i _
    have q : ContDiff ℝ 2 (fun z : Z => z.1.2.1 i) := by unfold Z; fun_prop
    exact ((A (univ.erase i)).mul q).smul (D i)
  exact B.sub ((A univ).smul contDiff_fst.snd.snd)

theorem capture (p : Fin n → Space) (q : Fin n → ℝ) (hc : c ≠ 0) :
    ∃ K : Set Space, IsCompact K ∧ ∀ᶠ t in 𝓝 (p,q,c),
      ∀ x, G t x = 0 → x ∈ interior K := by
  let R (t : Param (Fin n)) := radius t.1 t.2.1 t.2.2
  have ct : ContinuousAt R (p,q,c) := by
    have h : Continuous (fun t : Param (Fin n) => ∑ i, ‖t.2.1 i‖) := by fun_prop
    exact continuousAt_fst.norm.add
      (h.continuousAt.div continuousAt_snd.snd.norm (norm_ne_zero_iff.mpr hc)).sqrt
  have nz : ∀ᶠ t in 𝓝 (p,q,c), t.2.2 ≠ 0 := continuousAt_snd.snd.eventually_ne hc
  refine ⟨Metric.closedBall 0 (R (p,q,c)+1),isCompact_closedBall _ _,?_⟩
  filter_upwards [nz,ct.eventually (gt_mem_nhds (lt_add_one _))] with t live hr x hx
  apply Metric.ball_subset_interior_closedBall
  rw [Metric.mem_ball,dist_zero_right]
  exact (bound live hx).trans_lt hr

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelCapture
