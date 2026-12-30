import Max.Hypotheses.PolyMax.Scratch.Diagonal.Level

/-! # Persistence of a selected common fiber

All sites, all charges and the target may move independently in one neighborhood.
The chosen labeled inverse images remain distinct, off the sites and regular,
with their determinant signs unchanged. No condition on other inverse images.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelBranch

open Electrostatics Level Filter Topology
set_option autoImplicit false
noncomputable section

abbrev Param (I : Type*) := (I → Space) × (I → ℝ) × Space

variable {I J : Type*} [Fintype I] {p : I → Space} {q : I → ℝ} {c x : Space}

private def F (t : Param I) (x : Space) := field t.1 t.2.1 x - t.2.2

private theorem smooth (away : ∀ i, x ≠ p i) :
    ContDiffAt ℝ 1 (Function.uncurry (F (I := I))) ((p,q,c),x) := by
  refine ContDiffAt.sub (f := fun z : Param I × Space => field z.1.1 z.1.2.1 z.2)
    ?_ contDiffAt_id.fst.snd.snd
  apply ContDiffAt.sum
  intro i _
  have a : ContDiffAt ℝ 1 (fun z : Param I × Space => z.1.1 i) ((p,q,c),x) :=
    (contDiff_apply ℝ Space i).contDiffAt.comp _ contDiffAt_id.fst.fst
  have b : ContDiffAt ℝ 1 (fun z : Param I × Space => z.1.2.1 i) ((p,q,c),x) :=
    (contDiff_apply ℝ ℝ i).contDiffAt.comp _ contDiffAt_id.fst.snd.fst
  exact (b.div ((contDiffAt_id.snd.dist ℝ a (away i)).pow 3)
    (pow_ne_zero _ (dist_ne_zero.mpr (away i)))).smul (contDiffAt_id.snd.sub a)

theorem branch (h : Regular p q c x) :
    ∃ g : Param I → Space, g (p,q,c) = x ∧ ContinuousAt g (p,q,c) ∧
      ∀ᶠ t in 𝓝 (p,q,c), Regular t.1 t.2.1 t.2.2 (g t) ∧
        0 < (fderiv ℝ (field p q) x).det * (fderiv ℝ (field t.1 t.2.1) (g t)).det := by
  have der (t : Param I) (y : Space) :
      fderiv ℝ (F t) y = fderiv ℝ (field t.1 t.2.1) y := fderiv_sub_const _
  obtain ⟨g,hg,hc,reg⟩ := signed_branch (F := F) (smooth (c := c) h.off)
    (sub_eq_zero.mpr h.value) (by rw [der]; exact h.bij)
  have away : ∀ᶠ t in 𝓝 (p,q,c), ∀ i, g t ≠ t.1 i := by
    refine eventually_all.mpr fun i => ?_
    exact (hc.ne_iff_eventually_ne ((continuous_apply i).comp continuous_fst).continuousAt).mp
      (by simpa [hg] using h.off i)
  refine ⟨g,hg,hc,?_⟩
  filter_upwards [reg,away] with t ht ha
  simp only [der] at ht
  exact ⟨⟨ha,sub_eq_zero.mp ht.1,ht.2.1⟩,ht.2.2⟩

theorem persist [Finite J] {z : J → Space} (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (s : Sample p q c z) :
    ∃ g : Param I → J → Space, g (p,q,c) = z ∧ ContinuousAt g (p,q,c) ∧
      ∀ᶠ t in 𝓝 (p,q,c), Function.Injective t.1 ∧ (∀ i, 0 < q i * t.2.1 i) ∧
        Sample t.1 t.2.1 t.2.2 (g t) ∧
        ∀ j, 0 < (fderiv ℝ (field p q) (z j)).det *
          (fderiv ℝ (field t.1 t.2.1) (g t j)).det := by
  choose g base cont good using fun j => branch (s.reg j)
  have sites : ∀ᶠ t in 𝓝 (p,q,c), Function.Injective t.1 :=
    eventually_injective_family (g := fun i (t : Param I) => t.1 i)
      (fun i => ((continuous_apply i).comp continuous_fst).continuousAt) hp
  have signs : ∀ᶠ t in 𝓝 (p,q,c), ∀ i, 0 < q i * t.2.1 i := by
    refine eventually_all.mpr fun i => ?_
    exact (continuous_const.mul
      ((continuous_apply i).comp continuous_snd.fst)).continuousAt.eventually
        (lt_mem_nhds (mul_self_pos.mpr (hq i)))
  have inj := eventually_injective_family cont (by simpa only [base] using s.inj)
  refine ⟨fun t j => g j t,funext base,continuousAt_pi.mpr cont,?_⟩
  filter_upwards [sites,signs,inj,eventually_all.mpr good] with t ht st hi hg
  exact ⟨ht,st,⟨hi,fun j => (hg j).1⟩,fun j => (hg j).2⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelBranch
