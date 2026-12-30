import Max.Hypotheses.PolyMax.Scratch.SignSpread.Prepared
import Max.Hypotheses.PolyMax.Challenge.Folds.Fiber

/-! # A local capacity of two at a simple singular equilibrium

Use the fold chart on the actual charge line and pull its neighborhood
back to the closed reversal interval. Compactness of a small sphere
around the singular root gives a barrier for all nearby times.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldWindow

open Set Filter Topology Metric Electrostatics Challenge Prepared Transport Folds

set_option autoImplicit false
noncomputable section


variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {t : unitInterval} {x : Space}

def Event (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (t : unitInterval) (x : Space) :=
  Equilibrium p (move q i t) x ∧ ¬ Nondegenerate p (move q i t) x

theorem critical (h : Event p q i t x) :
    ∃ v, Critical (line p q i (Prepared.time q i t)) x v := by
  rw [Prepared.path]
  exact not_regular h.1 h.2

theorem single (data : Prepared.Data p q) (h : Event p q i t x) {y : Space}
    (h' : Event p q i t y) : x = y := by
  obtain ⟨v,hv⟩ := critical h
  obtain ⟨w,hw⟩ := critical h'
  exact (data.simple i _).unique x v y w hv hw

theorem fiber (data : Prepared.Data p q) (h : Event p q i t x) :
    ∃ U ∈ 𝓝 x, (∀ y ∈ U, Equilibrium p (move q i t) y → y = x) ∧
      ∀ᶠ s in 𝓝 t, {y ∈ U | Nondegenerate p (move q i s) y}.encard ≤ 2 := by
  obtain ⟨v,hv⟩ := critical h
  have sm : ContDiff ℝ 1 (line p q i) := contDiff_const.add (Generic.smooth i)
  obtain ⟨U,hu,only,near⟩ := (data.simple i _).fiber sm hv
  rw [Prepared.path] at only
  refine ⟨U,hu,only,?_⟩
  have c : Continuous (Prepared.time q i) := by unfold Prepared.time; fun_prop
  rw [eventually_nhdsWithin_iff] at near
  filter_upwards [c.continuousAt.eventually near] with s hs
  by_cases eq : Prepared.time q i s = Prepared.time q i t
  · have same : move q i s = move q i t := by
      exact congrArg Prod.snd (show (p,move q i s) = (p,move q i t) by
        rw [← Prepared.path,eq,Prepared.path])
    rw [same]
    have sub : {y ∈ U | Nondegenerate p (move q i t) y} ⊆ {x} :=
      fun y hy => only y hy.1 hy.2.1
    exact (encard_mono sub).trans (by simp)
  have le := (hs eq).2
  rw [Prepared.path] at le
  refine le_trans (encard_mono ?_) le
  exact fun _ hy => ⟨hy.1,hy.2.1⟩

theorem barrier {r : ℝ} (ex : ∀ y ∈ sphere x r, ∀ j, y ≠ p j)
    (avoid : ∀ y ∈ sphere x r, ¬ Equilibrium p (move q i t) y) :
    ∀ᶠ s in 𝓝 t, ∀ y ∈ sphere x r, ¬ Equilibrium p (move q i s) y := by
  let A := {z : unitInterval × Space | ¬ Equilibrium p (move q i z.1) z.2}
  have sub : ({t} : Set _) ×ˢ sphere x r ⊆ interior A := by
    rintro ⟨s,y⟩ ⟨hs : s = t,hy⟩
    subst s
    rw [mem_interior_iff_mem_nhds]
    have off := ex y hy
    have nz : field p (move q i t) y ≠ 0 := fun e => avoid y hy ⟨off,e⟩
    have c : Continuous (fun a : unitInterval × Space => (move q i a.1,a.2)) :=
      ((continuous q i).comp continuous_fst).prodMk continuous_snd
    have reg := (Transport.smooth (move q i t) off).continuousAt.eventually_ne nz
    filter_upwards [(c.continuousAt (x := (t,y))).eventually reg] with z hz root
    exact hz root.2
  obtain ⟨V,W,op,_,base,all,inside⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere _ _) isOpen_interior sub
  filter_upwards [op.mem_nhds (base rfl)] with s hs y hy
  exact interior_subset (inside (show (s,y) ∈ V ×ˢ W from ⟨hs,all hy⟩))

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldWindow
