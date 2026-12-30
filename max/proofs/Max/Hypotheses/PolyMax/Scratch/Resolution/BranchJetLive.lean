import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetMeasure
import Max.Hypotheses.PolyMax.JetOrder

/-! # No total cancellation of the first n physical vector coefficients

Vanishing would give zero initial data in the relative tail bound, and
therefore zero field in a ball. The null-direction Vandermonde theorem
rules this out for any nonempty signed support on distinct sites.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetLive

open BranchJetMeasure BranchJetExpansion BranchJetTensor SplitScale
open Electrostatics Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {c : Space} {r : ℝ}

theorem vanish (h : Controls p q c r 0) : field p q =ᶠ[𝓝 c] 0 := by
  have zero (k j) : jet p q c r k j = 0 := by
    by_contra nz
    have le := h.size k j
    rw [mul_zero,mul_zero,mul_zero] at le
    exact (BranchFormMass.positive nz).not_ge le
  filter_upwards [Metric.ball_mem_nhds c h.pos] with x hx
  let u := r⁻¹ • (x-c)
  have hr := h.pos
  have short : ‖u‖ ≤ 6 := by
    rw [show u = r⁻¹ • (x-c) from rfl,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,
      inv_mul_le_iff₀ hr,← dist_eq_norm]
    linarith [Metric.mem_ball.mp hx]
  have eq : c + r • u = x := by
    rw [show u = r⁻¹ • (x-c) from rfl,smul_inv_smul₀ hr.ne',add_sub_cancel]
  ext j
  have hs := series h short j
  simp only [eq,zero,map_zero] at hs
  exact hs.unique hasSum_zero

theorem exists_order (inj : Function.Injective p) (live : ∃ i, q i ≠ 0)
    (off : ∀ i, c ≠ p i) : ∃ k < n, 0 < amp p q c 1 k := by
  by_contra! empty
  have gp := gap_pos off
  have hn : 0 < (n:ℝ) := by exact_mod_cast (NeZero.pos n)
  let t := gap p c / (8*n*192)
  have tp : 0 < t := by unfold t; positivity
  have h : Controls p q c t 0 := by
    refine ⟨off,tp,le_rfl,?_,initial off ?_⟩
    · unfold t
      field_simp
      exact le_rfl
    intro k hk
    have m := BranchJetMeasure.scale p q c 1 (show 0 ≤ 192*t by positivity) k
    rw [mul_one] at m
    rw [m]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (empty k hk)
  obtain ⟨k,_,nz,_⟩ := exists_coulomb_jet_ne_zero inj live off
  exact nz (((vanish h).iteratedFDeriv (𝕜 := ℝ) k).self_of_nhds.trans
    (by rw [iteratedFDeriv_zero]; rfl))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetLive
