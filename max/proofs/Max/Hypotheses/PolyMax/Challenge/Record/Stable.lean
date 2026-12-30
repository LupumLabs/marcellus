import Max.Hypotheses.PolyMax.Challenge.Record.Pair

/-! # Stability at a cancelling pair

Continuity only needs the observation point to miss every site. Two
sites may coincide and any number of the charges may vanish.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Record

open Electrostatics Set Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
    {i j : Fin n} {δ : ℝ}

variable {D : Type*} {l : Filter D} {a : D → Fin n → Space} {r : D → Fin n → ℝ}
    {y : D → Space}

private theorem jacobian_limit (off : ∀ k, x ≠ p k) (ha : Tendsto a l (𝓝 p))
    (hr : Tendsto r l (𝓝 q)) (hy : Tendsto y l (𝓝 x)) :
    Tendsto (fun t => jacobian (a t) (r t) (y t)) l (𝓝 (jacobian p q x)) := by
  unfold jacobian
  refine tendsto_finsetSum Finset.univ fun k _ => ?_
  have hk := tendsto_pi_nhds.mp ha k
  have hv := hy.sub hk
  have hq := tendsto_pi_nhds.mp hr k
  have hd := hy.dist hk
  have nz := dist_ne_zero.mpr (off k)
  have g : Continuous (fun z : Space =>
      ContinuousLinearMap.smulRightL ℝ Space Space (innerSL ℝ z) z) :=
    ((ContinuousLinearMap.smulRightL ℝ Space Space).continuous.comp
      (innerSL ℝ).continuous).clm_apply continuous_id
  exact ((hq.div (hd.pow 3) (pow_ne_zero _ nz)).smul tendsto_const_nhds).sub
    (((tendsto_const_nhds.mul hq).div (hd.pow 5) (pow_ne_zero _ nz)).smul
      ((g.tendsto _).comp hv))

private theorem Link.stable (h : Link δ p q x i j) (off : ∀ k, x ≠ p k)
    (ha : Tendsto a l (𝓝 p)) (hr : Tendsto r l (𝓝 q)) (hy : Tendsto y l (𝓝 x)) :
    ∀ᶠ t in l, Link δ (a t) (r t) (y t) i j := by
  have hv (k) := hy.sub (tendsto_pi_nhds.mp ha k)
  have nz (k) := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (off k))
  have hm (k) : Tendsto (fun t => mass (a t) (r t) (y t) k) l (𝓝 (mass p q x k)) :=
    (tendsto_pi_nhds.mp hr k).abs.div ((hv k).norm.pow 3) (pow_ne_zero _ (nz k))
  have he : Tendsto (fun t => axis (a t) (y t) i) l (𝓝 (axis p x i)) :=
    ((hv i).norm.inv₀ (nz i)).smul (hv i)
  have small : ∀ᶠ t in l, ∀ k, k ≠ i → k ≠ j →
      (n : ℝ) * mass (a t) (r t) (y t) k < δ * mass (a t) (r t) (y t) i := by
    refine eventually_all.mpr fun k => eventually_all.mpr fun ki => eventually_all.mpr fun kj => ?_
    exact (tendsto_const_nhds.mul (hm k)).eventually_lt
      (tendsto_const_nhds.mul (hm i)) (h.small _ ki kj)
  filter_upwards [small, (tendsto_const_nhds.mul (hm i)).eventually_lt (hm j) h.close,
    (tendsto_const_nhds.mul (hv j).norm).eventually_lt (he.inner (𝕜 := ℝ) (hv j)).abs h.aligned,
    (jacobian_limit off ha hr hy).norm.eventually_lt (tendsto_const_nhds.mul (hm i)) h.weak]
    with t s c b w using ⟨c,b,s,w⟩

theorem Pair.stable (h : Pair δ p q x i j) (off : ∀ k, x ≠ p k)
    (ha : Tendsto a l (𝓝 p)) (hr : Tendsto r l (𝓝 q)) (hy : Tendsto y l (𝓝 x)) :
    ∀ᶠ t in l, Pair δ (a t) (r t) (y t) i j := by
  have sign := ((tendsto_pi_nhds.mp hr i).mul (tendsto_pi_nhds.mp hr j)).eventually
    (gt_mem_nhds h.opposite)
  filter_upwards [sign,h.left.stable off ha hr hy,h.right.stable off ha hr hy]
    with t s b c using ⟨s,b,c⟩

end
end Max.Hypotheses.PolyMax.Challenge.Record
