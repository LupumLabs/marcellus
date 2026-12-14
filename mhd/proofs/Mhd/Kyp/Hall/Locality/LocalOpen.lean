import Mhd.Kyp.Hall.Locality.Response
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-!
# Stability of strict performance under changes of rate

The unit sphere in the live subspace is compact. Homogeneity transfers
a uniform neighborhood in the rate back to every nonzero live input.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Matrix Mhd.HallCycle Filter Topology

variable {m : ℕ} [NeZero (2*m)] {B : Storage m} {c l : ℝ}

private theorem continuous_performance (B : Storage m) (c : ℝ) :
    Continuous fun z : ℝ × State m => performance c z.1 B z.2 := by
  have hg : Continuous fun z : ℝ × State m => G c z.2 := by
    apply continuous_pi
    rintro ⟨k,i⟩
    fin_cases k <;> simp [G,Matrix.cons_val,H,C] <;> fun_prop
  unfold performance supply
  fun_prop

private theorem scale_performance (c l a : ℝ) (B : Storage m) (x : State m) :
    performance c l B (a • x) = a^2*performance c l B x := by
  have hg : G c (a • x) = a • G c x := by
    funext ⟨k,i⟩
    fin_cases k <;> simp [G,Matrix.cons_val,H,C] <;> ring
  have hs : supply (a • x) = a^2*supply x := by
    rw [supply,supply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp; ring
  rw [performance,performance,hg,hs,mulVec_smul,smul_dotProduct,dotProduct_smul]
  simp only [smul_eq_mul,Pi.smul_apply,mul_left_comm (6/5:ℝ) a,← mul_sub,mul_pow,← mul_add,← Finset.mul_sum]
  ring

theorem Strict.open_rate (h : Strict c l B) : ∀ᶠ L in 𝓝 l, Strict c L B := by
  let K := Metric.sphere (0 : State m) 1 ∩ (liveSpace m : Set (State m))
  have hk : IsCompact K := (isCompact_sphere _ _).inter_right
    (liveSpace m).closed_of_finiteDimensional
  have good : ∀ᶠ L in 𝓝 l, ∀ x ∈ K, 0 < performance c L B x := by
    apply hk.eventually_forall_of_forall_eventually
    intro x hx
    have hn : x ≠ 0 := by
      have := hx.1
      rintro rfl
      simp at this
    exact (continuous_performance B c).continuousAt.eventually
      (lt_mem_nhds (h x hx.2 hn))
  filter_upwards [good] with L hL
  intro x hx hn
  have hy : ‖x‖⁻¹ • x ∈ K := ⟨by simp [norm_smul,hn],(liveSpace m).smul_mem _ hx⟩
  have hp := hL _ hy
  rw [scale_performance] at hp
  exact pos_of_mul_pos_right hp (sq_nonneg _)

end
end Mhd.Kyp.Hall.Model.Cycle
