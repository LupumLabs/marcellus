import Max.Hypotheses.PolyMax.Challenge.Record.Birth.Model
import Max.Hypotheses.Electrostatics.JetPersistence

/-! # An implicit branch accounting for every bounded rescaled zero

The original spatial scale and the signed square of that scale are
independent parameters here. This keeps the profile smooth at zero.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Record.Birth

open Electrostatics Filter Topology
open Conditioned.WeakSite

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {e : Space}
    {i : Fin n} {t c : ℝ}

def rest (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) :=
  ∑ j ∈ Finset.univ.erase i, source (q j) (x - p j)

def profile (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n)
    (e : Space) (t c : ℝ) (h : ℝ × ℝ) (z : Space) :=
  model t c e z + h.2 • rest p q i (p i + h.1 • z)

private theorem smooth_rest (hp : Function.Injective p) (q : Fin n → ℝ) (i : Fin n) :
    ContDiffAt ℝ 1 (rest p q i) (p i) := by
  refine ContDiffAt.sum (s := Finset.univ.erase i)
    (f := fun j x => source (q j) (x - p j)) fun j hj => ?_
  have h := sub_ne_zero.mpr (hp.ne (Finset.mem_erase.mp hj).1.symm)
  exact (source_smooth (q j) h).comp (p i) (f := fun x => x - p j) (by fun_prop)

private theorem profile_smooth (hp : Function.Injective p) (q : Fin n → ℝ) (i : Fin n)
    (t : ℝ) (hc : c ≠ 0) (he : e ≠ 0) :
    ContDiffAt ℝ 1 (Function.uncurry (profile p q i e t c)) (0,e) := by
  let x (w : (ℝ × ℝ) × Space) := p i + w.1.1 • w.2
  have h : ContDiffAt ℝ 1 (rest p q i) (x (0,e)) := by
    simpa [x] using smooth_rest hp q i
  have h₁ := (model_smooth t hc he).comp (0,e) (f := Prod.snd (α := ℝ × ℝ)) contDiffAt_snd
  have h₂ := h.comp (0,e) (f := x) (by unfold x; fun_prop)
  have h₃ : ContDiffAt ℝ 1 (fun w : (ℝ × ℝ) × Space => w.1.2) (0,e) := by fun_prop
  exact h₁.add (h₃.smul h₂)

private theorem limit_zero (hp : Function.Injective p)
    (ht : t ≠ 0) (hc : c ≠ 0) (hne : 1-c ≠ 0) (he : e ≠ 0)
    (z : Space) (freq : ∃ᶠ w : (ℝ × ℝ) × Space in 𝓝 (0,z),
      profile p q i e t c w.1 w.2 = 0) :
    z = e := by
  let S := {w : (ℝ × ℝ) × Space | profile p q i e t c w.1 w.2 = 0}
  let f := 𝓝[S] ((0 : ℝ × ℝ),z)
  haveI : f.NeBot := frequently_mem_iff_neBot.mp freq
  have h : Tendsto id f (𝓝 (0,z)) := nhdsWithin_le_nhds
  have hx : Tendsto (fun w => p i + w.1.1 • w.2) f (𝓝 (p i)) := by
    simpa using! ((tendsto_const_nhds (x := p i)).add (h.fst_nhds.fst_nhds.smul h.snd_nhds))
  apply model_limit ht hc hne he (show Tendsto Prod.snd f (𝓝 z) from h.snd_nhds)
  have hrest := (smooth_rest hp q i).continuousAt.tendsto.comp hx
  have hs : Tendsto (fun w => -(w.1.2 • rest p q i (p i + w.1.1 • w.2))) f (𝓝 0) := by
    simpa using! (h.fst_nhds.snd_nhds.smul hrest).neg
  apply hs.congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (eq_neg_of_add_eq_zero_left hw).symm

/-- The compactness argument includes both poles. A sequence of
zeros there would have to converge to the regular model zero. -/
theorem branch (hp : Function.Injective p) (q : Fin n → ℝ) (i : Fin n)
    (ht : t ≠ 0) (hc : c ≠ 0) (hne : 1-c ≠ 0) (he : e ≠ 0) :
    ∃ g : ℝ × ℝ → Space, Tendsto g (𝓝 0) (𝓝 e) ∧
      (∀ᶠ h in 𝓝 0, profile p q i e t c h (g h) = 0 ∧
        Function.Bijective (fderiv ℝ (profile p q i e t c h) (g h))) ∧
      ∀ R : ℝ, ∀ᶠ h in 𝓝 0, ∀ z : Space, ‖z‖ ≤ R →
        profile p q i e t c h z = 0 → z = g h := by
  have base : profile p q i e t c 0 = model t c e := by
    funext z
    simp [profile]
  obtain ⟨g, hg, cont, reg, unique⟩ := JetPersistence.persistence_unique_at
    (profile_smooth hp q i t hc he) (by rw [base, model, diff, sub_self])
    (by rw [base]; exact model_bijective ht hc hne he)
  refine ⟨g, by simpa only [hg] using cont.tendsto, reg, fun R => ?_⟩
  suffices ∀ᶠ h in 𝓝 (0 : ℝ × ℝ), ∀ z ∈ Metric.closedBall (0 : Space) R,
      profile p q i e t c h z = 0 → z = g h by simpa using this
  apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
  intro z _
  by_cases a : z = e
  · subst z
    filter_upwards [unique] with w hw hz using (hw.mp hz).symm
  have no : ¬ ∃ᶠ w : (ℝ × ℝ) × Space in 𝓝 (0,z), profile p q i e t c w.1 w.2 = 0 :=
    fun h => a (limit_zero hp ht hc hne he z h)
  filter_upwards [not_frequently.mp no] with w hw hz using (hw hz).elim

end
end Max.Hypotheses.PolyMax.Challenge.Record.Birth
