import Max.Hypotheses.PolyMax.Meridian.Coordinates
import Max.Hypotheses.PolyMax.Meridian.Layers
import Max.Hypotheses.PolyMax.Meridian.Orders.OffAxis
import Max.Hypotheses.PolyMax.Winding.Balance

/-! # Local orders of the complex meridian field

A pole contributes +1 regardless of sign. At an equilibrium the
order is minus the spatial field order, including on the axis.
At infinity the first surviving charge moment contributes its
degree plus one.
-/

namespace Max.Hypotheses.PolyMax.Meridian.Orders

open Finset Electrostatics Layers Winding Filter Topology Asymptotics
open scoped RealInnerProductSpace ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {n k : ℕ} {a q : Fin n → ℝ} {z : ℂ} {H : Space → Space}

theorem avoid (a : Fin n → ℝ) (z : ℂ) : ∀ᶠ y in 𝓝[≠] z, ∀ i, y ≠ (a i : ℂ) := by
  apply eventually_all.mpr
  intro i
  by_cases e : z = (a i : ℂ)
  · rw [← e]
    exact self_mem_nhdsWithin
  exact (eventually_ne_nhds e).filter_mono nhdsWithin_le_nhds

theorem embed_away : (∀ i, embed z ≠ (axis ∘ a) i) ↔ ∀ i, z ≠ (a i : ℂ) := by
  simp only [Function.comp_apply, ← embed_real, ne_eq, embed.injective.eq_iff]

theorem field_zero : field (axis ∘ a) q (embed z) = 0 ↔ forceC a q z = 0 := by
  constructor
  · intro h
    rw [forceC_readout, h, map_zero]
  · intro h
    ext i
    fin_cases i
    · exact congrArg Complex.re h
    · exact congrArg Complex.im h
    · exact field_normal a q (z.re,z.im)

theorem root_branch (away : ∀ i, z ≠ (a i : ℂ))
    (h : Principal (field (axis ∘ a) q) (embed z) H k) :
    HasLog (𝓝[≠] z) (fun y => forceC a q y / (y-z)^(-(k:ℤ))) := by
  have slit : ∃ c : ℂ, c ≠ 0 ∧
      ∀ᶠ y in 𝓝[≠] z, forceC a q y * (y-z)^k / c ∈ Complex.slitPlane := by
    by_cases off : z.im = 0
    · have eq : z = (z.re : ℂ) := Complex.ext rfl off
      obtain ⟨x,rfl⟩ : ∃ x : ℝ, z = (x : ℂ) := ⟨_,eq⟩
      have ax (i) : x ≠ a i := fun e => away i (congrArg Complex.ofReal e)
      obtain ⟨low,active⟩ := axialMoment_first h ax
      exact ⟨_,Complex.ofReal_ne_zero.mpr active,axial_slit ax low active⟩
    exact off_axis_slit off h
  obtain ⟨c,ne,hs⟩ := slit
  simp only [zpow_neg,zpow_natCast,div_inv_eq_mul]
  apply HasLog.of_slit ne _ hs
  filter_upwards [avoid a z] with y hy
  exact (continuousAt_forceC q hy).mul ((continuousAt_id.sub continuousAt_const).pow _)

theorem outer_branch (low : ∀ j < k, moment a q j = 0) (active : moment a q k ≠ 0) :
    HasLog (cocompact ℂ) (fun y : ℂ => forceC a q y / y ^ ((k+1:ℕ) : ℤ)) := by
  simp only [zpow_natCast]
  apply HasLog.of_slit (Complex.ofReal_ne_zero.mpr active) _ (exterior_slit low active)
  have away : ∀ᶠ y in cocompact ℂ, ∀ i, y ≠ (a i : ℂ) :=
    eventually_all.mpr fun _ => isCompact_singleton.compl_mem_cocompact
  filter_upwards [away, (isCompact_singleton (x := (0:ℂ))).compl_mem_cocompact] with y hy nz
  exact (continuousAt_forceC q hy).div (continuousAt_id.pow _) (pow_ne_zero _ nz)

private theorem scaled_pole (ha : Function.Injective a) (q : Fin n → ℝ) (i : Fin n) :
    Tendsto (fun y : ℂ => (‖y-a i‖ : ℂ)^3 * (forceC a q y / (y-a i)))
      (𝓝[≠] (a i : ℂ)) (𝓝 (q i : ℂ)) := by
  let t (y : ℂ) := ∑ j ∈ univ.erase i, (q j : ℂ) * kernel (y-a j)
  have c : ContinuousAt t (a i : ℂ) := by
    apply tendsto_finsetSum (f := fun j y => (q j : ℂ) * kernel (y-a j))
    intro j hj
    have nz : (a i : ℂ) - a j ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne (ha.ne (mem_erase.mp hj).1.symm))
    exact continuousAt_const.mul ((continuousAt_kernel nz).comp
      (f := fun y : ℂ => y - a j) (continuousAt_id.sub continuousAt_const))
  let g (y : ℂ) := (q i : ℂ) + (‖y-a i‖ : ℂ) * conj (y-a i) * t y
  have cg : ContinuousAt g (a i : ℂ) := by unfold g; fun_prop
  have lim := cg.tendsto.mono_left (nhdsWithin_le_nhds (s := {(a i : ℂ)}ᶜ))
  rw [show g (a i) = (q i : ℂ) by simp [g]] at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (ne : y ≠ (a i : ℂ))
  have nz := sub_ne_zero.mpr ne
  have hd : (‖y-a i‖ : ℂ) ≠ 0 := by simpa using nz
  rw [forceC_eq, ← add_sum_erase _ _ (mem_univ i)]
  change g y = _ * ((q i * kernel (y-a i) + t y) / _)
  unfold g kernel
  field_simp
  linear_combination (‖y-a i‖ : ℂ) * t y * Complex.conj_mul' (y-a i)

theorem pole_branch (ha : Function.Injective a) (nz : ∀ i, q i ≠ 0) (i : Fin n) :
    HasLog (𝓝[≠] (a i : ℂ)) (fun y => forceC a q y / (y-a i) ^ (1:ℤ)) := by
  have hc : (q i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (nz i)
  simp only [zpow_one]
  refine HasLog.of_slit hc ?_ ?_
  · filter_upwards [avoid a (a i), self_mem_nhdsWithin] with y h (ne : y ≠ (a i:ℂ))
    exact (continuousAt_forceC q h).div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr ne)
  · have lim := (scaled_pole ha q i).div_const (q i : ℂ)
    rw [div_self hc] at lim
    filter_upwards [lim.eventually (Complex.isOpen_slitPlane.eventually_mem
      Complex.one_mem_slitPlane), self_mem_nhdsWithin] with y h (ne : y ≠ (a i:ℂ))
    have hp := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne)) 3
    have s := scale_slit h (inv_pos.mpr hp)
    rw [Complex.ofReal_inv, Complex.ofReal_pow, ← mul_div_assoc, ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_pow _ _ ▸ Complex.ofReal_ne_zero.mpr hp.ne'), one_mul] at s
    exact s

end
end Max.Hypotheses.PolyMax.Meridian.Orders
