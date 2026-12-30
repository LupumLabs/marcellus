import Max.Hypotheses.PolyMax.Energy.Representation
import Max.Hypotheses.PolyMax.Energy.Residue.Potential

/-! # Finite parts at charge sites

Removing the leading square-root pole leaves zero. The field-to-potential
ratio instead retains the negative background potential divided by the
local charge.
-/

namespace Max.Hypotheses.PolyMax.Energy

open Electrostatics Filter Topology Finset
open scoped Real

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

theorem potential_finite_part (hp : Function.Injective p) (q : Fin n → ℝ) (i : Fin n) :
    Tendsto (fun x => Kelvin.potential p q x - q i / dist x (p i)) (𝓝[≠] (p i))
      (𝓝 (Kelvin.potential p q (p i))) := by
  let u (x : Space) := ∑ j ∈ univ.erase i, q j / dist x (p j)
  have c : ContinuousAt u (p i) := by
    apply tendsto_finsetSum
    intro j hj
    exact continuousAt_const.div (continuousAt_id.dist continuousAt_const)
      (dist_ne_zero.mpr (hp.ne (mem_erase.mp hj).1.symm))
  have eq (x : Space) : Kelvin.potential p q x - q i / dist x (p i) = u x :=
    sub_eq_iff_eq_add.mpr (sum_erase_add univ (fun j => q j / dist x (p j)) (mem_univ i)).symm
  have atSite : Kelvin.potential p q (p i) = u (p i) := by simpa using eq (p i)
  simp_rw [atSite, eq]
  exact c.tendsto.mono_left nhdsWithin_le_nhds

theorem root_finite_part (hp : Function.Injective p) {i : Fin n} (hi : q i ≠ 0) :
    Tendsto (fun x => RootTest.root p q x - √|q i| / dist x (p i)) (𝓝[≠] (p i)) (𝓝 0) := by
  have pos := Real.sqrt_pos.mpr (abs_pos.mpr hi)
  have t := (tendsto_pole_remainder hp q i).div ((RootTest.pole_limit hp q i).add_const √|q i|)
    (add_pos pos pos).ne'
  rw [zero_div] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have d := dist_pos.mpr (show x ≠ p i from hx)
  have den : 0 < dist x (p i) * RootTest.root p q x + √|q i| :=
    add_pos_of_nonneg_of_pos (mul_nonneg d.le (Real.sqrt_nonneg _)) pos
  rw [Pi.div_apply, div_eq_iff den.ne']
  unfold RootTest.root
  field_simp
  ring_nf
  simp only [Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (norm_nonneg _)]

theorem ratio_finite_part (hp : Function.Injective p) {i : Fin n} (hi : 0 < q i) :
    Tendsto (fun x => ratio p q x - 1 / dist x (p i)) (𝓝[≠] (p i))
      (𝓝 (-(Kelvin.potential p q (p i) / q i))) := by
  have t := ((tendsto_pole_remainder hp q i).sub (potential_finite_part hp q i)).div
    (Flux.pole_potential hp q i) hi.ne'
  rw [zero_sub, neg_div] at t
  apply t.congr'
  filter_upwards [(Flux.pole_potential hp q i).eventually_ne hi.ne'] with x nz
  obtain ⟨hd, hv⟩ := mul_ne_zero_iff.mp nz
  rw [Pi.div_apply, abs_of_pos hi, ratio]
  field_simp
  ring

end
end Max.Hypotheses.PolyMax.Energy
