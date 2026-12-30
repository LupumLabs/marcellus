import Max.Hypotheses.PolyMax.Annulus.Survival.Weight
import Max.Hypotheses.PolyMax.Annulus.Symmetry

/-! # A sign average with a saving of one bit per group -/

namespace Max.Hypotheses.PolyMax.Annulus.Survival.Blocks

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Lift
open scoped Classical

variable {n m k B : ℕ} {X : ℝ} {o : Fin n} {p : Fin n → Space} {g : Blocks n m k}
  {a : Fin n → ℂ} {z : Point n}

/-- Sign flips act on strengths and radii at once. The relative levels
therefore stay fixed while the eligibility tests change. -/
theorem Adapted.average (ok : g.Adapted p B X o) (hx : 2 ≤ X)
    (large : 2 ≤ (k - 1 : ℕ) * fraction B) (hz : system p a z = 0)
    (small : ∀ i, ‖radii z i‖^2 ≤ X^B * ‖radii z o‖^2) :
    ∑ s, g.test B X o (sign s z) ≤ 2^n * ((2*(B:ℝ)+5) / 2^m) := by
  let r := radii z
  let v := relative X o r
  have le : g.largest v ≤ B := by
    apply Finset.sup'_le
    intro i _
    exact sub_le_iff_le_add'.mpr ((level_le_iff hx (nonzero hz) i o B).mpr (small i))
  let enough (s : Fin n → Bool) :=
    fraction B * m ≤ ((univ.filter fun i => Signs.Pass g.width g.index
      (Path.flip s r) i).card : ℝ)
  have card : ((univ.filter enough).card : ℝ) * 2^m ≤ 2^n :=
    Signs.rare g.width g.index r (fraction_pos B) large
  calc
    _ ≤ ∑ s, if enough s then 2*(B:ℝ)+5 else 0 := by
      apply sum_le_sum
      intro s _
      have sol : system p (Path.flip s a) (sign s z) = 0 := by
        rw [system_sign,Function.comp_apply,involutive s z,hz]
      have valid := ok _ _ sol
      rw [test,radii_sign,relative_flip]
      rw [radii_sign,relative_flip] at valid
      split_ifs with h
      · exact g.value_le _ le
      exact le_of_not_gt fun hpos => h (valid.many le hpos)
    _ = ((univ.filter enough).card : ℝ) * (2*B+5) := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      exact (mul_right_comm ..).trans_le
        (mul_le_mul_of_nonneg_right card (by positivity))

end
end Max.Hypotheses.PolyMax.Annulus.Survival.Blocks
