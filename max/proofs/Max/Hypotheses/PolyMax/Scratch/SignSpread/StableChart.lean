import Max.Hypotheses.PolyMax.Scratch.SignSpread.Component
import Max.Hypotheses.PolyMax.Scratch.SignSpread.TraceReversal

/-! # Moving the entire array along a regular reversal

The parameter includes every site and every strength. At a regular
point the implicit branch is continuous throughout a neighborhood and
is the only physical solution sufficiently nearby. In particular a short
regular segment can be moved without choosing its endpoints afresh.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.StableChart

open Challenge.Path (P)
open Electrostatics Challenge Folds Set Filter Topology Transport

set_option autoImplicit false
noncomputable section

abbrev Node := unitInterval × Space

variable {n : ℕ} {A : P n} {i : Fin n} {x : Space} {u : Node}

def slice (i : Fin n) (A : P n) (t : unitInterval) : P n :=
  (A.1,move A.2 i t)

def regular (i : Fin n) (A : P n) := Graph.solutions A.1 (move A.2 i)

theorem parameter (i : Fin n) : Continuous (Function.uncurry (slice i)) := by
  apply Continuous.prodMk continuous_fst.fst
  apply continuous_pi
  intro j
  by_cases h : j = i
  · subst j
    simp only [move,Function.update_self]
    fun_prop
  simp only [move,Function.update_of_ne h]
  fun_prop

theorem chart (h : Nondegenerate A.1 A.2 x) :
    ∃ g : P n → Space, g A = x ∧
      (∀ᶠ a in 𝓝 A, ContinuousAt g a ∧ Nondegenerate a.1 a.2 (g a)) ∧
      ∀ᶠ w : P n × Space in 𝓝 (A,x), Equilibrium w.1.1 w.1.2 w.2 → g w.1 = w.2 := by
  obtain ⟨g,e,c,good,unique⟩ := JetPersistence.persistence_unique_at
    (F := fun a : P n => field a.1 a.2)
    (smooth_field contDiffAt_fst contDiffAt_snd h.1.1) h.1.2 h.2
  have off : ∀ᶠ a in 𝓝 A, ∀ j, g a ≠ a.1 j := by
    refine eventually_all.mpr fun j => ?_
    exact (c.ne_iff_eventually_ne ((continuous_apply j).comp continuous_fst).continuousAt).mp
      (by simpa [e] using h.1.1 j)
  refine ⟨g,e,?_,unique.mono fun _ h' hy => h'.mp hy.2⟩
  have pair : Tendsto (fun a => (a,g a)) (𝓝 A) (𝓝 (A,x)) := by
    rw [← e]
    exact continuousAt_id.prodMk_nhds c
  filter_upwards [off,good,pair.eventually (eventually_eventually_nhds.mpr unique)]
    with a ha reg un
  have h' : Nondegenerate a.1 a.2 (g a) := ⟨⟨ha,reg.1⟩,reg.2⟩
  refine ⟨?_,h'⟩
  obtain ⟨f,ef,cf,ok⟩ := regular_branch h'
  have p : Tendsto (fun b => (b,f b)) (𝓝 a) (𝓝 (a,g a)) := by
    rw [← ef]
    exact continuousAt_id.prodMk_nhds cf
  apply cf.congr
  filter_upwards [p.eventually un,ok] with b hb r using (hb.mp r.1.2).symm

theorem follow (h : u ∈ regular i A) :
    ∃ f : P n → Node, f A = u ∧ ContinuousAt f A ∧ ∀ᶠ a in 𝓝 A, f a ∈ regular i a := by
  obtain ⟨g,e,hc,_⟩ := chart (A := slice i A u.1) (x := u.2) h
  have c : Continuous (fun a => slice i a u.1) :=
    (parameter i).comp (continuous_id.prodMk continuous_const)
  exact ⟨fun a => (u.1,g (slice i a u.1)),Prod.ext rfl e,
    continuousAt_const.prodMk_nhds (hc.self_of_nhds.1.comp
      (f := fun a => slice i a u.1) c.continuousAt),
    (c.continuousAt.eventually hc).mono fun _ h' => h'.2⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.StableChart
