import Max.Hypotheses.PolyMax.Scratch.SignSpread.Residual

/-! # Perturb the selected signing without changing any count

First keep the entire signed spectrum constant in an open chamber.
Within the chamber choose general position and simultaneous nonzero
boundary data. These are open conditions and a further arbitrary
dense test can be imposed on the selected signing. The new array
is real and has no asserted integer height.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ChamberShift

open Filter Topology Electrostatics Challenge Chamber Height Cube Physical Residual

set_option autoImplicit false
noncomputable section


variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

theorem twice (q : Fin n → ℝ) (s : Vertex n) : change (change q s) s = q := by
  ext i
  simp only [charge]
  split <;> simp

theorem preserved (good : AllGood (parameters p q)) (s : Vertex n) :
    ∀ᶠ a : Path.P n in 𝓝 (p,change q s),
      AllGood (parameters a.1 (change a.2 s)) ∧ count a.1 (change a.2 s) = count p q := by
  let f (a : Path.P n) := parameters a.1 (change a.2 s)
  have c : Continuous f := by
    refine continuous_pi fun ⟨i,k⟩ => ?_
    cases k with
    | none => exact continuous_const.mul ((continuous_apply i).comp continuous_snd)
    | some j =>
      exact (EuclideanSpace.proj j).continuous.comp ((continuous_apply i).comp continuous_fst)
  have near : Tendsto f (𝓝 (p,change q s)) (𝓝 (parameters p q)) := by
    simpa only [f,twice] using c.tendsto (p,change q s)
  filter_upwards [near.eventually good.near] with a h
  refine ⟨h.1,?_⟩
  funext t
  have g₁ : Good (parameters a.1 (change (change a.2 s) t)) := h.1 (mask t)
  have g₂ : Good (parameters p (change q t)) := good (mask t)
  rw [count,count,isolated_eq g₁,isolated_eq g₂,Set.ncard_def,Set.ncard_def]
  exact congrArg ENat.toNat (congrFun h.2.1 (mask t))

theorem stable (g : GeneralPosition p) :
    ∀ᶠ r : Fin n → Space in 𝓝 p, GeneralPosition r := by
  refine eventually_all.mpr fun e => ?_
  have ct : Continuous (fun r => (edges r e).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    simp only [edges,Matrix.of_apply]
    fun_prop
  exact ct.continuousAt.eventually_ne (g e)

theorem arrange (hn : 2 ≤ n) (good : AllGood (parameters p q)) (s : Vertex n)
    {U : Set (Path.P n)} (rich : Dense U) :
    ∃ (r : Fin n → Space) (w : Fin n → ℝ), AllGood (parameters r w) ∧
      count r w = count p q ∧ GeneralPosition r ∧ Clear r (change w s) ∧ (r,change w s) ∈ U := by
  obtain ⟨A,ha,B,hb,sub⟩ := mem_nhds_prod_iff.mp (preserved good s)
  replace ha := eventually_mem_nhds_iff.mpr ha
  replace hb := eventually_mem_nhds_iff.mpr hb
  obtain ⟨a,⟨gp,_⟩,aa⟩ := ((GeneralPosition.frequently_rational p).and_eventually
    ha).exists
  have inj : Function.Injective a :=
    (sub (show (a,change q s) ∈ A ×ˢ B from
      ⟨mem_of_mem_nhds aa,mem_of_mem_nhds hb.self_of_nhds⟩)).1.good.injective
  have often := mem_closure_iff_frequently.mp (Residual.dense hn inj (change q s))
  obtain ⟨b,ok,bb⟩ := (often.and_eventually hb).exists
  have openA : ∀ᶠ z in 𝓝 (a,b), z ∈ A ×ˢ B :=
    prod_mem_nhds aa bb
  have all := ((Residual.stable inj ok).and (continuousAt_fst.eventually (stable gp))).and openA
  have hit := mem_closure_iff_frequently.mp (rich (a,b))
  obtain ⟨z,hz,⟨cl,pos⟩,mem⟩ := (hit.and_eventually all).exists
  refine ⟨z.1,change z.2 s,(sub mem).1,(sub mem).2,pos,?_,?_⟩
  · rwa [twice]
  rwa [twice,Prod.mk.eta]

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ChamberShift
