import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainSeed

/-! # Simple spectrum is accessible with a fixed physical root

Only a sufficiently short first portion of the interpolation is used.
All active weights stay nonzero there, so every retained parameter
gives an actual array with the prescribed equilibrium.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainCyclic

open Electrostatics GainData GainPencil Limit Set Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

theorem dense {n : ℕ} (hn : 3 ≤ n) {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
    (live : ∀ i, q i ≠ 0) (hx : Equilibrium p q x) :
    ∃ᶠ C in 𝓝 (p,q), Equilibrium C.1 C.2 x ∧ test (linear C.1 C.2 x) ≠ 0 := by
  obtain ⟨a,v,good,bal,pos,str⟩ := represent hx.1 live hx.2
  obtain ⟨b,w,zero,nz⟩ := GainSeed.seed hn
  let A (t : ℝ) := (1-t) • a + t • b
  let V (t : ℝ) := (1-t) • v + t • w
  have all (t) : ∑ i, V t i = 0 := by
    simp only [V,Pi.add_apply,Pi.smul_apply,Finset.sum_add_distrib,← Finset.smul_sum]
    simp [bal,zero]
  have wt0 (i) : wt (A 0) (V 0) i ≠ 0 := by simpa [A,V] using good i
  have cont (i) : ContinuousAt (fun t => wt (A t) (V t) i) 0 := by
    unfold wt A V
    fun_prop
  have ok : ∀ᶠ t in 𝓝 0, ∀ i, wt (A t) (V t) i ≠ 0 :=
    eventually_all.mpr fun i => (cont i).eventually_ne (wt0 i)
  let C (t : ℝ) := (sites x (A t) (V t),load x (A t) (V t))
  have loc (i) : ContinuousAt (fun t => sites x (A t) (V t) i) 0 :=
    continuousAt_const.sub (((cont i).inv₀ (wt0 i)).smul (by unfold V; fun_prop))
  have cm : ContinuousAt C 0 := by
    refine (continuousAt_pi.mpr loc).prodMk (continuousAt_pi.mpr fun i => ?_)
    exact (cont i).mul ((continuousAt_const.dist (loc i)).pow 3)
  have near : Tendsto C (𝓝 0) (𝓝 (p,q)) := by
    simpa [C,A,V,pos,str] using cm.tendsto
  apply near.frequently
  have hit : ∃ᶠ t in 𝓝 0, test (action (A t) (V t)) ≠ 0 := GainPencil.dense nz
  exact (hit.and_eventually ok).mono fun t h =>
    ⟨root h.2 (all t) x,by simpa only [C,jac h.2] using h.1⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainCyclic
