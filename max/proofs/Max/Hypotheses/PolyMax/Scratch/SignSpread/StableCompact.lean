import Max.Hypotheses.PolyMax.Scratch.SignSpread.StableChart

/-! # Uniform avoidance on compact physical boundaries

The compact set can be a wall or an entire last time slice. Sites,
strengths and reversal time vary together. The only input about the
field on the set is that it is defined and does not vanish there.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.StableCompact

open Electrostatics Challenge Folds StableChart Set Filter Topology Transport

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)

theorem uniform {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {K : Set Y} (hk : IsCompact K) {test : X × Y → Prop}
    (pass : ∀ y ∈ K, ∀ᶠ w in 𝓝 (x,y), test w) :
    ∀ᶠ a in 𝓝 x, ∀ y ∈ K, test (a,y) := by
  have sub : ({x} : Set X) ×ˢ K ⊆ interior {w | test w} := by
    rintro ⟨b,y⟩ ⟨hb : b = x,hy⟩
    subst b
    exact mem_interior_iff_mem_nhds.mpr (pass y hy)
  obtain ⟨U,V,op,_,hu,hv,s⟩ :=
    generalized_tube_lemma isCompact_singleton hk isOpen_interior sub
  filter_upwards [op.mem_nhds (hu rfl)] with a h y hy
  exact interior_subset (s (show (a,y) ∈ U ×ˢ V from ⟨h,hv hy⟩))

variable {n : ℕ} {A : P n} {i : Fin n} {t : unitInterval} {K : Set Space}

theorem away (hk : IsCompact K) (off : ∀ y ∈ K, ∀ j, y ≠ A.1 j) :
    ∀ᶠ a in 𝓝 A, ∀ y ∈ K, ∀ j, y ≠ a.1 j := by
  apply uniform (test := fun w : P n × Space => ∀ j, w.2 ≠ w.1.1 j) hk
  intro y hy
  apply eventually_all.mpr
  intro j
  exact (continuousAt_snd.ne_iff_eventually_ne
    ((continuous_apply j).comp continuous_fst.fst).continuousAt).mp (off y hy j)

theorem avoid (hk : IsCompact K) (off : ∀ y ∈ K, ∀ j, y ≠ A.1 j)
    (free : ∀ y ∈ K, ¬ Equilibrium A.1 (move A.2 i t) y) :
    ∀ᶠ w : P n × unitInterval in 𝓝 (A,t),
      ∀ y ∈ K, ¬ Equilibrium w.1.1 (move w.1.2 i w.2) y := by
  apply uniform (test := fun w : (P n × unitInterval) × Space =>
    ¬ Equilibrium w.1.1.1 (move w.1.1.2 i w.1.2) w.2) hk
  intro y hy
  have c : Continuous (fun w : (P n × unitInterval) × Space =>
      (slice i w.1.1 w.1.2,w.2)) :=
    ((parameter i).comp continuous_fst).prodMk continuous_snd
  have h : ContinuousAt (fun a : P n × Space => field a.1.1 a.1.2 a.2) (slice i A t,y) :=
    (smooth_field contDiffAt_fst contDiffAt_snd (off y hy)).continuousAt
  have nz : field A.1 (move A.2 i t) y ≠ 0 := fun e => free y hy ⟨off y hy,e⟩
  filter_upwards [(c.continuousAt (x := ((A,t),y))).eventually (h.eventually_ne nz)]
    with w hw eq using hw eq.2

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.StableCompact
