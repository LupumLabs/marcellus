import Max.Hypotheses.PolyMax.Regular
import Max.Hypotheses.PolyMax.SignedBranch

/-! # Persistence with variable sites and strengths

Only the selected regular roots have to persist. Additional roots may
come from other parts of space, including infinity.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics Filter Topology

set_option autoImplicit false

variable {ι J : Type*} [Fintype ι] [Finite J]
  {p : ι → Space} {q : ι → ℝ} {x : Space}

private theorem smooth_joint (away : ∀ i, x ≠ p i) :
    ContDiffAt ℝ 1 (fun z : ((ι → Space) × (ι → ℝ)) × Space =>
      field z.1.1 z.1.2 z.2) ((p,q),x) := by
  apply ContDiffAt.sum
  intro i _
  have pos : ContDiffAt ℝ 1 (fun z : ((ι → Space) × (ι → ℝ)) × Space => z.1.1 i) ((p,q),x) :=
    (contDiff_apply ℝ Space i).contDiffAt.comp _ contDiffAt_id.fst.fst
  have str : ContDiffAt ℝ 1 (fun z : ((ι → Space) × (ι → ℝ)) × Space => z.1.2 i) ((p,q),x) :=
    (contDiff_apply ℝ ℝ i).contDiffAt.comp _ contDiffAt_id.fst.snd
  exact (str.div ((contDiffAt_id.snd.dist ℝ pos (away i)).pow 3)
    (pow_ne_zero _ (dist_ne_zero.mpr (away i)))).smul (contDiffAt_id.snd.sub pos)

/-- A regular physical branch retains its Jacobian sign. -/
theorem signed_regular_branch (h : Nondegenerate p q x) :
    ∃ g : (ι → Space) × (ι → ℝ) → Space, g (p,q) = x ∧ ContinuousAt g (p,q) ∧
      ∀ᶠ t in 𝓝 (p,q), Nondegenerate t.1 t.2 (g t) ∧
        0 < (fderiv ℝ (field p q) x).det * (fderiv ℝ (field t.1 t.2) (g t)).det := by
  obtain ⟨g,hg,hc,reg⟩ := signed_branch
    (F := fun t : (ι → Space) × (ι → ℝ) => field t.1 t.2) (smooth_joint h.1.1) h.1.2 h.2
  have away : ∀ᶠ t in 𝓝 (p,q), ∀ i, g t ≠ t.1 i := by
    refine eventually_all.mpr fun i => ?_
    exact (hc.ne_iff_eventually_ne ((continuous_apply i).comp continuous_fst).continuousAt).mp
      (by simpa [hg] using h.1.1 i)
  refine ⟨g,hg,hc,?_⟩
  filter_upwards [reg,away] with t ht ha using ⟨⟨⟨ha,ht.1⟩,ht.2.1⟩,ht.2.2⟩

/-- A continuous local branch for a physical regular equilibrium. -/
theorem regular_branch (h : Nondegenerate p q x) :
    ∃ g : (ι → Space) × (ι → ℝ) → Space, g (p,q) = x ∧ ContinuousAt g (p,q) ∧
      ∀ᶠ t in 𝓝 (p,q), Nondegenerate t.1 t.2 (g t) := by
  obtain ⟨g,base,cont,reg⟩ := signed_regular_branch h
  exact ⟨g,base,cont,reg.mono fun _ ht => ht.1⟩

theorem eventually_injective_family {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {a : X} {g : J → X → Y} (hc : ∀ j, ContinuousAt (g j) a)
    (inj : Function.Injective (fun j => g j a)) :
    ∀ᶠ t in 𝓝 a, Function.Injective (fun j => g j t) := by
  have all : ∀ᶠ t in 𝓝 a, ∀ i j, i ≠ j → g i t ≠ g j t := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : i = j
    · exact Eventually.of_forall fun _ ne => (ne e).elim
    exact ((hc i).ne_iff_eventually_ne (hc j)).mp (inj.ne e) |>.mono fun _ h _ => h
  exact all.mono fun _ ht i j eq => by_contra fun ne => ht i j ne eq

/-- A finite count of regular roots is a lower bound throughout an open
neighborhood in the full parameter space, even when other roots are singular. -/
theorem regular_persistence {z : J → Space} (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (hz : Function.Injective z) (reg : ∀ j, Nondegenerate p q (z j)) :
    ∀ᶠ t in 𝓝 (p,q), Function.Injective t.1 ∧ (∀ i, 0 < t.2 i * q i) ∧
      ∃ y : J → Space, Function.Injective y ∧ ∀ j, Nondegenerate t.1 t.2 (y j) := by
  choose g base cont good using fun j => regular_branch (reg j)
  have sites : ∀ᶠ t in 𝓝 (p,q), Function.Injective t.1 :=
    eventually_injective_family (g := fun i (t : (ι → Space) × (ι → ℝ)) => t.1 i)
      (fun i => ((continuous_apply i).comp continuous_fst).continuousAt) hp
  have signs : ∀ᶠ t in 𝓝 (p,q), ∀ i, 0 < t.2 i * q i := by
    refine eventually_all.mpr fun i => ?_
    exact (((continuous_apply i).comp continuous_snd).mul continuous_const).continuousAt.eventually
      (lt_mem_nhds (mul_self_pos.mpr (hq i)))
  have inj := eventually_injective_family cont (by simpa only [base] using hz)
  filter_upwards [sites,signs,inj,eventually_all.mpr good] with t ht st hi hg
  exact ⟨ht,st,fun j => g j t,hi,hg⟩

end Max.Hypotheses.PolyMax
