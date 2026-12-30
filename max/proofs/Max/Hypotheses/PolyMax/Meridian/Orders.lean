import Max.Hypotheses.PolyMax.Meridian.Orders.Constraints

/-! # Uniqueness at the exact meridian budget

The jet and moment constraints are linear in the strengths. If two
configurations attain the same full list, cancel a single charge.
The remaining strengths must vanish by the active-site bound.
-/

namespace Max.Hypotheses.PolyMax.Meridian

open Electrostatics Layers Orders Finset

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {a q : Fin n → ℝ} {ι : Type} {x : ι → ℂ} {k : ι → ℕ}

namespace Constraints

theorem sub_smul {r : Fin n → ℝ} (h : Constraints a q x k d) (g : Constraints a r x k d)
    (c : ℝ) : Constraints a (q - c • r) x k d := by
  have linear : field (axis ∘ a) (q - c • r) = field (axis ∘ a) q - c • field (axis ∘ a) r := by
    funext y
    simp only [field, weight, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_div,
      mul_div_assoc, _root_.sub_smul, mul_smul, sum_sub_distrib, smul_sum]
  refine ⟨h.injective,h.pos,h.away,?_,?_⟩
  · intro i j lt
    have off := embed_away.mpr (h.away i)
    have diff (s : Fin n → ℝ) : ContDiffAt ℝ j (field (axis ∘ a) s) (embed (x i)) :=
      (analyticAt_field off s).contDiffAt
    have dr : ContDiffAt ℝ j (c • field (axis ∘ a) r) (embed (x i)) := (diff r).const_smul c
    rw [linear, iteratedFDeriv_sub_apply (diff q) dr,
      iteratedFDeriv_const_smul_apply (diff r), h.jets i j lt, g.jets i j lt, smul_zero, sub_zero]
  · intro j lt
    have lin : moment a (q - c • r) j = moment a q j - c * moment a r j := by
      simp [moment,sub_mul,mul_assoc,sum_sub_distrib,mul_sum]
    rw [lin,h.moments j lt,g.moments j lt,mul_zero,sub_zero]

variable [Fintype ι]

theorem all_active (h : Constraints a q x k d) (ha : Function.Injective a)
    (act : ∃ i, q i ≠ 0) (full : (∑ i, k i) + d + 1 = n) : ∀ i, q i ≠ 0 := by
  have card := h.active_bound ha act
  have eq : (univ.filter fun i => q i ≠ 0).card = (univ : Finset (Fin n)).card :=
    le_antisymm (card_filter_le _ _) (by rw [card_univ,Fintype.card_fin]; omega)
  exact fun i => card_filter_eq_iff.mp eq i (mem_univ _)

/-- Uniqueness refers to the physical jets themselves, independently
of the linear equations used to realize them. -/
theorem proportional {r : Fin n → ℝ} (h : Constraints a q x k d)
    (ha : Function.Injective a) (act : ∃ i, q i ≠ 0) (full : (∑ i, k i) + d + 1 = n)
    (g : Constraints a r x k d) : ∃ c : ℝ, r = c • q := by
  obtain ⟨i,nz⟩ := act
  let c := r i / q i
  refine ⟨c, sub_eq_zero.mp ?_⟩
  by_contra ne
  have active : ∃ j, (r - c • q) j ≠ 0 := not_forall.mp fun all => ne (funext all)
  exact (g.sub_smul h c).all_active ha active full i (sub_eq_zero.mpr (div_mul_cancel₀ _ nz).symm)

end Constraints

end
end Max.Hypotheses.PolyMax.Meridian
