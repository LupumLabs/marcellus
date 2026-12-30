import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteTips
import Mathlib.Analysis.Normed.Module.Connected

/-! # A touched pole belongs to the closure of just one component

A negative limiting score supplies an entire punctured ball. In
three dimensions this ball is connected. Thus even a component
approaching the pole through a very narrow set must contain that
whole punctured ball.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePuncture

open Electrostatics Filter Set Metric Topology
open JointWeakDeleteEnds

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {c : ℝ} {i : Fin n}
  {x y z : Space} {D : Set Space}

theorem punctured (z : Space) {r : ℝ} (pos : 0 < r) :
    IsConnected (ball z r \ {z}) := by
  let g (u : ℝ × Space) := z + u.1 • u.2
  have ct : Continuous g := continuous_const.add (continuous_fst.smul continuous_snd)
  have eq : g '' (Ioo 0 r ×ˢ sphere (0 : Space) 1) = ball z r \ {z} := by
    ext y
    constructor
    · rintro ⟨⟨t,u⟩,⟨ht,hu⟩,rfl⟩
      have one : ‖u‖ = 1 := by simpa [mem_sphere] using hu
      have d : dist (z + t • u) z = t := by
        simp [dist_eq_norm,norm_smul,one,abs_of_pos ht.1]
      exact ⟨mem_ball.mpr (d.trans_lt ht.2),dist_pos.mp (ht.1.trans_eq d.symm)⟩
    rintro ⟨hy,ne⟩
    have nz := dist_ne_zero.mpr (show y ≠ z from ne)
    refine ⟨⟨dist y z,(dist y z)⁻¹ • (y-z)⟩,
      ⟨⟨dist_pos.mpr ne,mem_ball.mp hy⟩,?_⟩,?_⟩
    · rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,
        abs_of_nonneg dist_nonneg,← dist_eq_norm,inv_mul_cancel₀ nz]
    simp [g,smul_inv_smul₀ nz]
  rw [← eq]
  have dim : 1 < Module.rank ℝ Space :=
    Module.one_lt_rank_of_one_lt_finrank (by simp [Space])
  exact ((isConnected_Ioo pos).prod (isConnected_sphere dim 0 zero_le_one)).image _ ct.continuousOn

theorem cover (near : D ∈ 𝓝[≠] z) (miss : z ∉ D)
    (touch : z ∈ closure (connectedComponentIn D x)) :
    connectedComponentIn D x ∈ 𝓝[≠] z := by
  obtain ⟨r,hr,sub⟩ := mem_nhdsWithin_iff.mp near
  obtain ⟨w,hw,hit⟩ := mem_closure_iff.mp touch (ball z r) isOpen_ball (mem_ball_self hr)
  have ne : w ≠ z := by
    rintro rfl
    exact miss (connectedComponentIn_subset _ _ hit)
  have entry : w ∈ ball z r \ {z} := ⟨hw,ne⟩
  rw [connectedComponentIn_eq hit]
  exact mem_nhdsWithin_iff.mpr
    ⟨r,hr,(punctured z hr).isPreconnected.subset_connectedComponentIn entry sub⟩

theorem same (near : D ∈ 𝓝[≠] z) (miss : z ∉ D)
    (left : z ∈ closure (connectedComponentIn D x))
    (right : z ∈ closure (connectedComponentIn D y)) :
    connectedComponentIn D x = connectedComponentIn D y := by
  obtain ⟨u,l,r⟩ := Filter.nonempty_of_mem
    (inter_mem (cover near miss left) (cover near miss right))
  exact (connectedComponentIn_eq l).trans (connectedComponentIn_eq r).symm

theorem unique (hp : Function.Injective p) (low : tip q Q c i < 0)
    (left : p i ∈ closure (connectedComponentIn (zone p q Q c) x))
    (right : p i ∈ closure (connectedComponentIn (zone p q Q c) y)) :
    connectedComponentIn (zone p q Q c) x = connectedComponentIn (zone p q Q c) y :=
  same (inside hp low) (fun h => h.1 i rfl) left right

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePuncture
