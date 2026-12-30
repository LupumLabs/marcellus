import Max.Hypotheses.PolyMax.Witness.Cast
import Max.Hypotheses.PolyMax.Witness.Physical

/-! # Persistence of certificate tests under approximation -/

namespace Max.Hypotheses.PolyMax.Witness

open Lift Filter Topology

set_option autoImplicit false
noncomputable section

variable {σ ι T : Type*} {l : Filter T}

private theorem tendsto_probe [Fintype σ] [DecidableEq σ]
    {x : T → σ → ℝ} {r : T → ℝ} {a : σ → ℝ} {s : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hr : Tendsto r l (𝓝 s)) (k : σ × Bool) :
    Tendsto (fun t => probe (x t) (r t) k) l (𝓝 (probe a s k)) := by
  unfold probe
  apply hx.add
  apply ((continuous_single k.1).tendsto _).comp
  split_ifs
  · exact tendsto_const_nhds.mul hr
  · exact (tendsto_const_nhds.mul hr).neg

private theorem continuous_rows [Fintype σ] :
    Continuous (fun z : (σ → σ → ℝ) × (σ → ℝ) => applyRows z.1 z.2) := by
  unfold applyRows
  fun_prop

variable [Fintype ι] {p : ι → Fin 3 → ℝ} {q : ι → ℝ}

private theorem continuous_polar (p : ι → Fin 3 → ℝ) (q : ι → ℝ) (d : Coord ι → ℝ) :
    Continuous (fun z : (Coord ι → ℝ) × (Coord ι → ℝ) × (Coord ι → ℝ) =>
      polar p q z.1 z.2.1 z.2.2 d) := by
  apply continuous_pi
  rintro (j | i) <;> simp only [polar, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

variable [DecidableEq ι]

/-- The derivative test is meaningful at radius zero, even though a
passing box must have strictly positive radius. -/
theorem eventually_defect {x : T → Coord ι → ℝ} {r : T → ℝ} {L : T → Coord ι → Coord ι → ℝ}
    {z : Coord ι → ℝ} {s : ℝ} {A : Coord ι → Coord ι → ℝ}
    (hx : Tendsto x l (𝓝 z)) (hr : Tendsto r l (𝓝 s)) (hL : Tendsto L l (𝓝 A))
    (small : ∀ a b c d i, 2 * |defect p q A
      (probe z s a) (probe z s b) (probe z s c) (probe 0 1 d) i| < 1) :
    ∀ᶠ t in l, ∀ a b c d i, 2 * |defect p q (L t)
      (probe (x t) (r t) a) (probe (x t) (r t) b) (probe (x t) (r t) c) (probe 0 1 d) i| < 1 := by
  refine eventually_all.mpr fun a => eventually_all.mpr fun b => eventually_all.mpr fun c =>
    eventually_all.mpr fun d => eventually_all.mpr fun i => ?_
  have h := tendsto_probe hx hr
  have mom := ((continuous_polar p q (probe 0 1 d)).tendsto _).comp
    ((h a).prodMk_nhds ((h b).prodMk_nhds (h c)))
  have rows := (continuous_rows.tendsto _).comp (hL.prodMk_nhds mom)
  have sub := (tendsto_const_nhds (x := probe (0 : Coord ι → ℝ) 1 d)).sub rows
  exact (tendsto_const_nhds.mul (tendsto_pi_nhds.mp sub i).abs).eventually
    (gt_mem_nhds (small a b c d i))

theorem Passes.eventually {B : Box (Coord ι) ℝ} (h : Passes p q B)
    {C : T → Box (Coord ι) ℝ}
    (hx : Tendsto (fun t => (C t).center) l (𝓝 B.center))
    (hr : Tendsto (fun t => (C t).radius) l (𝓝 B.radius))
    (hL : Tendsto (fun t => (C t).left) l (𝓝 B.left)) :
    ∀ᶠ t in l, Passes p q (C t) := by
  refine (hr.eventually (lt_mem_nhds h.1)).and (Eventually.and ?_ (Eventually.and ?_
    (eventually_defect hx hr hL h.2.2.2)))
  · exact eventually_all.mpr fun i =>
      hr.eventually_lt (tendsto_pi_nhds.mp hx (.inr i)) (h.2.1 i)
  refine eventually_all.mpr fun i => ?_
  have eqn := ((contDiff_system p q).continuous.tendsto _).comp hx
  have rows := (continuous_rows.tendsto _).comp (hL.prodMk_nhds eqn)
  exact (tendsto_const_nhds.mul (tendsto_pi_nhds.mp rows i).abs).eventually_lt hr (h.2.2.1 i)

theorem Apart.eventually {A B : Box σ ℝ} (h : Apart A B) {U V : T → Box σ ℝ}
    (ha : Tendsto (fun t => (U t).center) l (𝓝 A.center))
    (hb : Tendsto (fun t => (V t).center) l (𝓝 B.center))
    (ra : Tendsto (fun t => (U t).radius) l (𝓝 A.radius))
    (rb : Tendsto (fun t => (V t).radius) l (𝓝 B.radius)) :
    ∀ᶠ t in l, Apart (U t) (V t) := by
  obtain ⟨i,hi⟩ := h
  have sep := (ra.add rb).eventually_lt
    ((tendsto_pi_nhds.mp ha i).sub (tendsto_pi_nhds.mp hb i)).abs hi
  exact sep.mono fun _ ht => ⟨i,ht⟩

end
end Max.Hypotheses.PolyMax.Witness
