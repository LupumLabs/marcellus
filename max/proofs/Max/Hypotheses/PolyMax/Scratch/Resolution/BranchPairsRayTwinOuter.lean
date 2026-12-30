import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinZoom
import Max.Hypotheses.PolyMax.Challenge.Stability
import Max.Hypotheses.PolyMax.Cascade.Retain

/-! # Exact outer root count near an inactive insertion

The inactive site is accounted for in a prescribed neighborhood.
A single regular old survivor exhausts its complement. In particular,
activity at the old labels and nonzero total charge give uniform
control during simultaneous changes of data.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinOuter

open Electrostatics Electrostatics.ExteriorStability Cascade Cascade.Scale
open BranchPairsRayTwinSmooth Filter Topology Metric Set SignSpread.StableCompact Challenge

set_option autoImplicit false
noncomputable section


variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {s a y : Space} {c : ℝ}

abbrev Data (n : ℕ) := (Fin n → Space) × (Fin n → ℝ)

theorem outer [NeZero n] (hp : Function.Injective p) (mass : (∑ i, q i) ≠ 0)
    (W : Set Space) (active : ∀ i, q i = 0 → p i ∈ interior W)
    (reg : Nondegenerate p q y) (far : Wᶜ ∈ 𝓝 y)
    (only : ∀ x, Equilibrium p q x → x ∈ interior W ∨ x = y) :
    ∀ᶠ d : Data n in 𝓝 (p,q), ∃ z ∉ W, Nondegenerate d.1 d.2 z ∧
      ∀ x, Equilibrium d.1 d.2 x → x ∈ W ∨ x = z := by
  let F : Data n → Space → Space := fun d => field d.1 d.2
  obtain ⟨g,gy,cg,keep,unique⟩ :=
    JetPersistence.persistence_unique_at (F := F) (p := (p,q))
      (joint_smooth q reg.1.1) reg.1.2 reg.2
  have off : ∀ᶠ d : Data n in 𝓝 (p,q), ∀ i, g d ≠ d.1 i :=
    eventually_all.mpr fun i => (cg.ne_iff_eventually_ne
      ((continuous_apply i).comp continuous_fst).continuousAt).mp
        (by rw [gy]; exact reg.1.1 i)
  have stay : ∀ᶠ d : Data n in 𝓝 (p,q), g d ∉ W :=
    cg.tendsto (by rw [gy]; exact far)
  obtain ⟨R,_,bound⟩ := exterior_exclusion p mass
  have complete : ∀ᶠ d : Data n in 𝓝 (p,q), ∀ x ∈ closedBall (0:Space) R,
      Equilibrium d.1 d.2 x → x ∈ W ∨ x = g d := by
    apply uniform (test := fun z : Data n × Space =>
      Equilibrium z.1.1 z.1.2 z.2 → z.2 ∈ W ∨ z.2 = g z.1) (isCompact_closedBall ..)
    intro x _
    by_cases inner : x ∈ interior W
    · filter_upwards [continuousAt_snd.eventually
        (isOpen_interior.eventually_mem inner)] with z hz _
      exact Or.inl (interior_subset hz)
    by_cases xy : x = y
    · subst x
      filter_upwards [unique] with z hz h using Or.inr ((hz.mp h.2).symm)
    by_cases site : x ∈ range p
    · obtain ⟨i,rfl⟩ := site
      filter_upwards [joint_pole hp i (show q i ≠ 0 from fun eq => inner (active i eq))]
        with z hz h using (hz h).elim
    have old : ∀ i, x ≠ p i := fun i e => site ⟨i,e.symm⟩
    have nz : field p q x ≠ 0 := fun eq => xy ((only x ⟨old,eq⟩).resolve_left inner)
    filter_upwards [(joint_smooth q old).continuousAt.eventually_ne nz]
      with z hz h using (hz h.2).elim
  filter_upwards [bound,stay,off,keep,complete] with d b out near good all
  exact ⟨g d,out,⟨⟨near,good.1⟩,good.2⟩,fun x h =>
    all x (by simpa [mem_closedBall] using b x h) h⟩

theorem dropped (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (mass : (∑ i, q i) ≠ 0) (old : Equilibrium p q s) (reg : Nondegenerate p q y)
    (only : ∀ x, Equilibrium p q x → x = s ∨ x = y) (W : Set Space) (near : W ∈ 𝓝 s)
    (far : Wᶜ ∈ 𝓝 y) (a : Space) (c : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), let d := Retain.path p q s a c t
      ∃ z ∉ W, Nondegenerate d.1 d.2 z ∧ ∀ x, Equilibrium d.1 d.2 x → x ∈ W ∨ x = z := by
  let A := Scale.insert p s a 0
  let Q := load q c 0
  have sep : A 0 = s := by simp [A,Scale.insert,point]
  have inj : Function.Injective A := Fin.cons_injective_of_injective
    (by rintro ⟨i,hi⟩; exact old.1 i (sep.symm.trans hi.symm)) hp
  have sum : (∑ i, Q i) ≠ 0 := by simpa [Q,load,Fin.sum_univ_succ] using mass
  have active : ∀ i, Q i = 0 → A i ∈ interior W := by
    intro i hi
    cases i using Fin.cases with
    | zero => exact sep ▸ mem_interior_iff_mem_nhds.mpr near
    | succ i => exact (hq i hi).elim
  have good : Nondegenerate A Q y := by
    refine ⟨⟨?_,by rw [show field A Q = _ from field_zero ..,reg.1.2]⟩,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        rw [sep]
        intro e
        exact mem_of_mem_nhds far (e.symm ▸ mem_of_mem_nhds near)
      | succ i => exact reg.1.1 i
    rw [show field A Q = _ from field_zero ..]
    exact reg.2
  have target (x : Space) (hx : Equilibrium A Q x) : x ∈ interior W ∨ x = y := by
    have f : field p q x = 0 := by rw [← field_zero p q s a c]; exact hx.2
    refine (only x ⟨fun i => hx.1 i.succ,f⟩).imp_left ?_
    rintro rfl
    exact mem_interior_iff_mem_nhds.mpr near
  exact ((Retain.continuity p q s a c).continuousAt (x := 0)).tendsto.eventually
    (outer inj sum W active good far target)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinOuter
