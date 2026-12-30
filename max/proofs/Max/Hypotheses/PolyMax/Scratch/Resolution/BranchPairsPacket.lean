import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsMoments
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsTaylor

/-! # Exact division by the first surviving order

A normalized packet is a fixed signed sum of m+1 inverse cubes.
Its order-j derivative equals j! and all its other derivatives
through m vanish. The division here is by a power of a real
analytic parameter, with a common germ for all packet indices.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsPacket

open BranchPairsMoments BranchPairsTaylor BranchJetShellMoment Filter Topology Finset
open scoped ContDiff

set_option autoImplicit false
noncomputable section

variable {m : ℕ}

def row (j : ℕ) (i : Idx m) := weight j i / factor j

def packet (m j : ℕ) (t : ℝ) :=
  ∑ i : Idx m, row j i * atom (node i) t

theorem analytic (m j : ℕ) : AnalyticAt ℝ (packet m j) 0 := by
  apply ContDiffAt.analyticAt
  apply ContDiffAt.sum
  exact fun _ _ => contDiffAt_const.mul (smooth _)

theorem coefficient (j : ℕ) {k : ℕ} (hk : k ≤ m) :
    iteratedDeriv k (packet m j) 0 = if j = k then (k.factorial:ℝ) else 0 := by
  have cd (i : Idx m) (_ : i ∈ univ) :
      ContDiffAt ℝ k (fun t => row j i * atom (node i) t) 0 :=
    contDiffAt_const.mul ((smooth _).of_le (by simp))
  unfold packet
  rw [iteratedDeriv_fun_sum cd]
  simp_rw [iteratedDeriv_const_mul_field,at_zero]
  calc
    _ = (k.factorial:ℝ)*factor k / factor j * ∑ i : Idx m, weight j i * node i^k := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      unfold row
      ring
    _ = _ := by
      rw [powers j hk]
      split
      · rename_i eq
        rw [eq, mul_one,mul_div_cancel_right₀ _ (live _)]
      rw [mul_zero]

theorem normalized {j : ℕ} (hj : j ≤ m) :
    ∃ g : ℝ → ℝ, ContDiffAt ℝ ω g 0 ∧ g 0 = 1 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), packet m j t = t^j * g t := by
  have an := analytic m j
  have low : BranchBendOrder.Quiet (packet m j) j := by
    intro k hk
    rw [coefficient _ (hk.le.trans hj),if_neg hk.ne']
  obtain ⟨g,c,eq⟩ := (natCast_le_analyticOrderAt an).mp
    ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero an).mpr low)
  have equal : ∀ᶠ t in 𝓝 (0:ℝ), packet m j t = t^j * g t := by
    filter_upwards [eq] with t ht
    simpa only [sub_zero,smul_eq_mul] using ht
  refine ⟨g,c.contDiffAt,?_,equal⟩
  have e := (BranchCircleOrder.leading equal c.contDiffAt).2
  rw [coefficient j hj,if_pos rfl] at e
  exact mul_left_cancel₀ (show (j.factorial:ℝ) ≠ 0 by positivity) (by rw [← e,mul_one])

theorem joint (m : ℕ) :
    ∃ g : Idx m → ℝ → ℝ, (∀ j, ContDiffAt ℝ ω (g j) 0 ∧ g j 0 = 1) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ j : Idx m, packet m j t = t^(j:ℕ) * g j t := by
  choose g cg base eq using fun j : Idx m => normalized (Nat.le_of_lt_succ j.isLt)
  exact ⟨g,fun j => ⟨cg j,base j⟩,eventually_all.mpr eq⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsPacket
