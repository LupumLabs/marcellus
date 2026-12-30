import Max.Hypotheses.PolyMax.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Cutoffs exhausting the complement of finitely many sites

A bump of radius scale 1/t surrounds the sites. We subtract bumps of
scale t around each one. Compactness of the original support gives the
needed separation uniformly over the rescaled supports.
-/

namespace Max.Hypotheses.PolyMax.Energy.Flux

open Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {ψ : Space → ℝ} {p : Fin n → Space}

def bump (ψ : Space → ℝ) (c : Space) (r : ℝ) (x : Space) : ℝ :=
  ψ (r⁻¹ • (x - c))

def cutoff (ψ : Space → ℝ) (p : Fin n → Space) (t : ℝ) (x : Space) : ℝ :=
  bump ψ 0 t⁻¹ x - ∑ i, bump ψ (p i) t x

theorem bump_smooth (h : ContDiff ℝ 2 ψ) (c : Space) (r : ℝ) :
    ContDiff ℝ 2 (bump ψ c r) :=
  h.comp (by fun_prop)

theorem bump_compact (comp : HasCompactSupport ψ) (c : Space) {r : ℝ} (hr : r ≠ 0) :
    HasCompactSupport (bump ψ c r) :=
  comp.comp_homeomorph
    ((Homeomorph.subRight c).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr)))

theorem cutoff_le (nonneg : ∀ x, 0 ≤ ψ x) (le : ∀ x, ψ x ≤ 1)
    (p : Fin n → Space) (t : ℝ) (x : Space) : cutoff ψ p t x ≤ 1 :=
  (sub_le_self _ (Finset.sum_nonneg fun _ _ => nonneg _)).trans (le _)

theorem cutoff_smooth (h : ContDiff ℝ 2 ψ) (p : Fin n → Space) (t : ℝ) :
    ContDiff ℝ 2 (cutoff ψ p t) :=
  (bump_smooth h 0 t⁻¹).sub (ContDiff.sum fun i _ => bump_smooth h (p i) t)

theorem cutoff_compact (comp : HasCompactSupport ψ) (p : Fin n → Space) {t : ℝ} (ht : t ≠ 0) :
    HasCompactSupport (cutoff ψ p t) := by
  have h := (bump_compact comp 0 (inv_ne_zero ht)).sub
    (HasCompactSupport.finset_sum (s := Finset.univ) (fun i _ => bump_compact comp (p i) ht))
  simpa only [Pi.sub_def, Finset.sum_apply] using! h

private theorem rescale {t : ℝ} (ht : t ≠ 0) {c x : Space} (hx : bump ψ c t x ≠ 0) :
    ∃ y ∈ tsupport ψ, x = c + t • y :=
  ⟨_, subset_tsupport ψ hx, by rw [smul_inv_smul₀ ht, add_sub_cancel]⟩

private theorem outer (one : ∀ᶠ x in 𝓝 (0 : Space), ψ x = 1) (c : Space) :
    ∀ᶠ z : ℝ × Space in 𝓝 (0, c), bump ψ 0 z.1⁻¹ z.2 = 1 := by
  simp only [bump, inv_inv, sub_zero]
  have h : Continuous (fun z : ℝ × Space => z.1 • z.2) := by fun_prop
  have ht := h.tendsto (0, c)
  simp only [zero_smul] at ht
  exact ht.eventually one

private theorem avoid (comp : HasCompactSupport ψ) {c x : Space} (away : x ≠ c) :
    ∀ᶠ z : ℝ × Space in 𝓝 (0, x), z.1 ≠ 0 → bump ψ c z.1 z.2 = 0 := by
  have h : ∀ᶠ z : ℝ × Space in 𝓝 (0, x), ∀ y ∈ tsupport ψ, z.2 ≠ c + z.1 • y := by
    apply IsCompact.eventually_forall_of_forall_eventually comp
    intro y _
    have f : Continuous (fun w : (ℝ × Space) × Space => w.1.2 - (c + w.1.1 • w.2)) := by
      fun_prop
    simpa only [sub_ne_zero] using f.continuousAt.eventually_ne
      (x := ((0, x), y)) (y := 0) (by simpa using sub_ne_zero.mpr away)
  filter_upwards [h] with z hz ht
  by_contra ne
  obtain ⟨y, hy, eq⟩ := rescale ht ne
  exact hz y hy eq

private theorem shrink (comp : HasCompactSupport ψ) {c : Space} {P : ℝ → Space → Prop}
    (near : ∀ᶠ z : ℝ × Space in 𝓝 (0, c), z.1 ≠ 0 → P z.1 z.2) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, bump ψ c t x ≠ 0 → P t x := by
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ tsupport ψ, t ≠ 0 → P t (c + t • y) := by
    apply IsCompact.eventually_forall_of_forall_eventually comp
    intro y _
    have f : Continuous (fun z : ℝ × Space => (z.1, c + z.1 • z.2)) := by fun_prop
    have ht := f.tendsto (0, y)
    simp only [zero_smul, add_zero] at ht
    exact ht.eventually near
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht pos x hx
  obtain ⟨y, hy, rfl⟩ := rescale (ne_of_gt pos) hx
  exact ht y hy (ne_of_gt pos)

theorem cutoff_good (h : ContDiff ℝ 2 ψ) (comp : HasCompactSupport ψ)
    (nonneg : ∀ x, 0 ≤ ψ x) (le : ∀ x, ψ x ≤ 1)
    (one : ∀ᶠ x in 𝓝 (0 : Space), ψ x = 1) (hp : Function.Injective p) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ContDiff ℝ 2 (cutoff ψ p t) ∧ HasCompactSupport (cutoff ψ p t) ∧
      (∀ x, 0 ≤ cutoff ψ p t x) ∧ (∀ x ∈ tsupport (cutoff ψ p t), ∀ i, x ≠ p i) := by
  have single : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i x, bump ψ (p i) t x ≠ 0 →
      cutoff ψ p t x = 1 - bump ψ (p i) t x := by
    apply eventually_all.mpr
    intro i
    apply shrink comp
    have a : ∀ᶠ z : ℝ × Space in 𝓝 (0, p i),
        ∀ j, j ≠ i → z.1 ≠ 0 → bump ψ (p j) z.1 z.2 = 0 := by
      refine eventually_all.mpr fun j => ?_
      by_cases e : j = i
      · simp [e]
      exact (avoid comp (hp.ne (Ne.symm e))).mono fun _ hz _ => hz
    filter_upwards [outer one (p i), a] with z out disj ht
    rw [cutoff, out, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun j _ hj => disj j hj ht)]
  filter_upwards [single, self_mem_nhdsWithin] with t hs pos
  refine ⟨cutoff_smooth h p t, cutoff_compact comp p (ne_of_gt pos), ?_, ?_⟩
  · intro x
    by_cases e : ∀ i, bump ψ (p i) t x = 0
    · simp only [cutoff, e, Finset.sum_const_zero, sub_zero]
      exact nonneg _
    push Not at e
    obtain ⟨i, hi⟩ := e
    rw [hs i x hi]
    exact sub_nonneg.mpr (le _)
  · rintro x hx i rfl
    apply notMem_tsupport_iff_eventuallyEq.mpr _ hx
    have f : Continuous (fun y : Space => t⁻¹ • (y - p i)) := by fun_prop
    have near : ∀ᶠ y in 𝓝 (p i), bump ψ (p i) t y = 1 := by
      have ht := f.tendsto (p i)
      simp only [sub_self, smul_zero] at ht
      exact ht.eventually one
    filter_upwards [near] with y hy
    rw [hs i y (by rw [hy]; exact one_ne_zero), hy, sub_self]
    rfl

theorem cutoff_one (comp : HasCompactSupport ψ) (one : ∀ᶠ x in 𝓝 (0 : Space), ψ x = 1)
    (p : Fin n → Space) (x : Space) (away : ∀ i, x ≠ p i) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), cutoff ψ p t x = 1 := by
  have h : Tendsto (fun t : ℝ => (t, x)) (𝓝[>] 0) (𝓝 (0, x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.prodMk continuous_const).continuousAt
  have a := eventually_all.mpr (fun i => h.eventually (avoid comp (away i)))
  filter_upwards [h.eventually (outer one x), a, self_mem_nhdsWithin] with t out disj pos
  rw [cutoff, out, Finset.sum_eq_zero (fun i _ => disj i (ne_of_gt pos)), sub_zero]

end
end Max.Hypotheses.PolyMax.Energy.Flux
