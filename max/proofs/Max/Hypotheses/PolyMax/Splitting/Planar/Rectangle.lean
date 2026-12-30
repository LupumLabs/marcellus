import Max.Hypotheses.PolyMax.Splitting.Planar.Rectangle.Robust
import Max.Hypotheses.PolyMax.Splitting.Planar.Rectangle.Count

/-! # From the three local limits to strict rectangle tests

The two horizontal faces can use different positive normalizations.
Joint convergence gives uniform signs on each compact face. The strict
tests feed `Opposite.robust` and then the simultaneous count in `count`.
-/

namespace Max.Hypotheses.PolyMax.Rectangle

open Set Filter Topology Germ Stencil

set_option autoImplicit false
noncomputable section

private theorem graph {E : Type} [TopologicalSpace E] (f : ℝ → E)
    (hf : Continuous f) (x : ℝ) :
    Tendsto (fun z : ℝ × ℝ => (z.1,f z.2)) (𝓝[>] 0 ×ˢ 𝓝 x) (𝓝[>] 0 ×ˢ 𝓝 (f x)) :=
  tendsto_fst.prodMk (hf.continuousAt.tendsto.comp tendsto_snd)

private theorem negative {x y d e : ℝ} (hd : 0 < d) (he : 0 < e)
    (opposite : x / d * (y / e) < 0) : x * y < 0 := by
  rw [div_mul_div_comm,div_lt_iff₀ (mul_pos hd he),zero_mul] at opposite
  exact opposite

private theorem positive (x : ℝ) : ∀ᶠ z : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝 x, 0 < z.1 :=
  tendsto_fst.eventually self_mem_nhdsWithin

/-- Strict opposite signs of the limiting products ensure the same
face tests for all sufficiently small positive scales. -/
theorem limit_signs {F B C D : ℝ × ℝ → ℝ} {k K : ℕ} {P : Profile k K}
    (lim : Limits F B P) (w : Fin (K+1) → ℝ) (m : ℝ)
    (c : ContinuousAt C 0) (d : ContinuousAt D 0) (ε η : Bool) {a b : ℝ}
    (first : P.a * moment w k (side ε * a) * (P.a * moment w k (side ε * b)) < 0)
    (second : ∀ x ∈ Icc a b, (P.c * moment w P.L (side ε * x) +
      if P.L = K+1 then m * D 0 else 0) *
      (P.b * moment w P.r (side ε * x) * side η ^ P.s) < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Opposite a b (fun z =>
      (perturbed F C w m t (zoom P t (turn ε η z)),
       perturbed B D w m t (zoom P t (turn ε η z)))) := by
  apply opposite_eventually
  · intro y _
    have face (x : ℝ) := (lim.first w m C c (side ε * x) (side η * y)).comp
      (graph (fun v => (side ε * x,side η * v)) (by fun_prop) y)
    filter_upwards [positive y,((face a).mul (face b)).eventually (gt_mem_nhds first)]
      with z ht op
    exact negative (pow_pos ht k) (pow_pos ht k) op
  · intro x hx
    have center := (lim.center w m D d (side ε * x)).comp
      (graph (fun v => side ε * v) (by fun_prop) x)
    have outer := (lim.second w m D d (side ε * x) (side η)).comp
      (graph (fun v => (side ε * v,side η)) (by fun_prop) x)
    filter_upwards [positive x,(center.mul outer).eventually (gt_mem_nhds (second x hx))]
      with z ht op
    simp only [turn,zoom,mul_zero,mul_one]
    exact negative (pow_pos ht P.L) (P.height_pos _ ht) op

end
end Max.Hypotheses.PolyMax.Rectangle
