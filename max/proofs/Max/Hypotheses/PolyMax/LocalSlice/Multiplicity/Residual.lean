import Max.Hypotheses.PolyMax.LocalSlice.Multiplicity.Gain
import Max.Hypotheses.PolyMax.LocalSlice.Multiplicity.Isolation

/-! # A small residual from each shrinking grid

At a center of order `m+1`, each field sample contributes a factor
`h^(m+1)`, annihilation of low moments gains `h^m`, and isolation costs
`h^(-2m)`. The remaining factor `h` is uniform over all monomials.
-/

namespace Max.Hypotheses.PolyMax.LocalSlice.Multiple

open Finset Filter Topology

set_option autoImplicit false
noncomputable section

/-- Vanishing of order at least `m+1` on every fixed ray. -/
def Order (g : ℝ × ℝ → ℂ) (x : ℝ × ℝ) (m : ℕ) : Prop :=
  ∀ d : ℝ × ℝ, ∃ K : ℝ, 0 < K ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ),
    ‖g (x + h • d)‖ ≤ K * h ^ (m + 1)

variable {ι : Type*} {z : ι → ℝ × ℝ} {m : ι → ℕ}

/-- The constraints are imposed separately on every cluster. -/
def Constraints (m : ι → ℕ) (z : ι → ℝ × ℝ) (h : ℝ) (g : ℝ × ℝ → ℂ) (c : Grid m → ℂ) : Prop :=
  ∀ i : ι, Low (fun t => node m z h ⟨i, t⟩)
    (fun t => c ⟨i, t⟩ * g (node m z h ⟨i, t⟩)) (m i)

private theorem scale (small : ∀ i, ‖z i‖ < 1) (i : ι) (m : ι → ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ h : ℝ, 0 < h → ∀ t,
      ‖node m z h ⟨i, t⟩ - z i‖ ≤ h * D * (1 - ‖z i‖) := by
  obtain ⟨B, hb⟩ := (Set.finite_range (fun t : Tri (2 * m i + 1) => ‖step t‖)).bddAbove
  have pos := sub_pos.mpr (small i)
  refine ⟨max B 1 / (1 - ‖z i‖), div_pos (lt_max_of_lt_right one_pos) pos, ?_⟩
  intro h hh t
  simp only [node, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh.le, mul_assoc,
    div_mul_cancel₀ _ pos.ne']
  exact mul_le_mul_of_nonneg_left ((hb (Set.mem_range_self t)).trans (le_max_left _ _)) hh.le

variable [Fintype ι]

theorem inside (m : ι → ℕ) (small : ∀ i, ‖z i‖ < 1) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ l, ‖node m z h l‖ ≤ 1 := by
  apply eventually_all.mpr
  intro l
  have h : ‖node m z 0 l‖ < 1 := by simpa using small l.1
  exact eventually_nhdsWithin_of_eventually_nhds
    ((continuous_node m z l).norm.continuousAt.eventually (ge_mem_nhds h))

theorem residual (inj : Function.Injective z) (small : ∀ i, ‖z i‖ < 1)
    {g : ℝ × ℝ → ℂ} (orders : ∀ i, Order g (z i) (m i)) {τ : ℝ} (pos : 0 < τ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ (c : Grid m → ℂ) (M : ℝ), Bound (node m z h) c M →
      Constraints m z h g c → Bound (node m z h) (fun l => c l * g (node m z h l)) (τ * M) := by
  choose K hk field using fun l : Grid m => orders l.1 (step l.2)
  choose L hl weight using weight_bound m inj
  choose D hd near using fun i => scale small i m
  let cost (l : Grid m) := L l * K l * D l.1 ^ m l.1
  have tiny : ∀ᶠ h in 𝓝[>] (0 : ℝ), h * (∑ l, cost l) < τ := by
    have ht := (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).mul_const (∑ l, cost l)
    rw [zero_mul] at ht
    exact ht.eventually (gt_mem_nhds pos)
  filter_upwards [self_mem_nhdsWithin, inside m small, eventually_all.mpr field,
    eventually_all.mpr weight, tiny] with h hh unit f w tiny
  change 0 < h at hh
  intro c M bound constraints a b
  have point (l : Grid m) :
      ‖c l * g (node m z h l)‖ * (h * D l.1) ^ m l.1 ≤ h * cost l * M := by
    have p : ‖g (node m z h l)‖ ≤ K l * h ^ (m l.1 + 1) := f l
    have hd' := hd l.1
    have hk' := hk l
    rw [norm_mul]
    calc
      _ ≤ ‖c l‖ * (K l * h ^ (m l.1 + 1)) * (h * D l.1) ^ m l.1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p (norm_nonneg _)) (by positivity)
      _ = (‖c l‖ * h ^ (2 * m l.1)) * (h * K l * D l.1 ^ m l.1) := by
        rw [two_mul, pow_add, pow_succ, mul_pow]
        ring
      _ ≤ (L l * M) * (h * K l * D l.1 ^ m l.1) :=
        mul_le_mul_of_nonneg_right (w l c M bound) (by positivity)
      _ = _ := by unfold cost; ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_right tiny.le bound.nonneg)
  rw [mul_sum, sum_mul, Fintype.sum_sigma, Fintype.sum_sigma]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  have gain := (constraints i).gain (fun t => unit ⟨i, t⟩) (mul_pos hh (hd i)).le (near i h hh)
  refine (gain a b).trans ?_
  rw [sum_mul]
  exact sum_le_sum fun t _ => point ⟨i, t⟩

end
end Max.Hypotheses.PolyMax.LocalSlice.Multiple
