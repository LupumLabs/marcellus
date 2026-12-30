import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistDense
import Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelBranch
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRate

/-! # Keeping a physical zero sample under genericization

Every finite selected sample of a nonneutral active array persists with
the same labels and determinant signs on arbitrarily close arrays with
both the ordinary-ray and reversal tests. The closeness controls the
sites, the charges and each selected observation simultaneously.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistSample

open Electrostatics Challenge Record Level RayTwistDense Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}

structure Keeps (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin m → Space)
    (a : Path.P n) (y : Fin m → Space) : Prop where
  ready : Ready a
  signs : ∀ i, 0 < q i * a.2 i
  net : (∑ i, a.2 i) ≠ 0
  sample : Sample a.1 a.2 0 y
  orient : ∀ j, 0 < (fderiv ℝ (field p q) (z j)).det * (fderiv ℝ (field a.1 a.2) (y j)).det

theorem preserve (hn : 4 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (net : (∑ i, q i) ≠ 0) (s : Sample p q 0 z) :
    ∃ᶠ u in 𝓝 ((p,q),z), Keeps p q z u.1 u.2 := by
  obtain ⟨g,base,cont,good⟩ := LevelBranch.persist hp hq s
  let M (a : Path.P n) : LevelBranch.Param (Fin n) := (a.1,a.2,0)
  have hm : ContinuousAt M (p,q) := by unfold M; fun_prop
  have move : Tendsto (fun a => (a,g (M a))) (𝓝 (p,q)) (𝓝 ((p,q),z)) := by
    conv_rhs => rw [← base]
    exact tendsto_id.prodMk_nhds (cont.tendsto.comp hm.tendsto)
  have sum : Continuous (fun a : Path.P n => ∑ i, a.2 i) := by fun_prop
  have nn : ∀ᶠ a in 𝓝 (p,q), (∑ i, a.2 i) ≠ 0 := sum.continuousAt.eventually_ne net
  apply move.frequently
  refine ((nearby hn (p,q)).and_eventually (nn.and (hm.eventually good))).mono ?_
  rintro a ⟨rd,nz,_,sg,sm,sgn⟩
  exact ⟨rd,sg,nz,sm,sgn⟩

theorem maximum (hn : 4 ≤ n) :
    ∃ (a : Path.P n) (y : Fin (maxCount n) → Space), Ready a ∧
      (∑ i, a.2 i) ≠ 0 ∧ Sample a.1 a.2 0 y := by
  obtain ⟨C,pass,pos,_,net,_⟩ := maxCount_certified 0 (by omega : 0 < n)
  obtain ⟨z,inj,roots⟩ := pass.roots
  obtain ⟨u,h⟩ := (preserve hn pos.injective pos.active net
    (z := z) ⟨inj,fun j => Level.zero_iff.mpr (roots j)⟩).exists
  exact ⟨u.1,u.2,h.ready,h.net,h.sample⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistSample
