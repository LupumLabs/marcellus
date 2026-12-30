import Max.Hypotheses.PolyMax.Projective.Split
import Max.Hypotheses.PolyMax.Projective.Allocation.Basic
import Max.Hypotheses.PolyMax.Projective.Distinct.Merge

/-! # Comparison of all local collision patterns after perturbation -/

namespace Max.Hypotheses.PolyMax.Projective.Perturb

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Metric
open scoped Classical

variable {n b : ℕ} {d w c : Fin n → ℝ} {r : Fin b → ℝ}
  {y z a : Fin b → ℂ} {l : Fin b → ℕ} {ε δ : ℝ}
  {S : Finset (Fin b → ℂ)} {k : ℕ} {e : Fin b → Fin k}
  {v : Fin k → ℂ} {c' : Fin n → ℝ}

private theorem card_words (z : Fin b → ℂ) (L : ℂ → ℕ) :
    (words z L).card = ∏ i, L (z i) := by
  rw [words,Fintype.card_piFinset]
  refine prod_congr rfl fun i _ => ?_
  rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),card_range]

private theorem words_comp_iff (sur : Function.Surjective e) (L : ℂ → ℕ)
    (y : Fin k → ℂ × ℕ) :
    y ∈ words v L ↔ y ∘ e ∈ words (v ∘ e) L := by
  rw [mem_words,mem_words]
  exact ⟨fun h i => h (e i), fun h j => by obtain ⟨i,rfl⟩ := sur j; exact h i⟩

private theorem window_comp_iff {T : Finset (Fin k → ℂ)}
    (sur : Function.Surjective e) (h : Fiber d c r S) (g : Fiber d c (merge e r) T)
    (pos : 0 < δ) (y : Fin k → ℂ) :
    y ∈ window T v δ ↔ y ∘ e ∈ window S (v ∘ e) δ := by
  simp only [window,mem_filter,h.comp_iff g sur,mem_ball,dist_pi_lt_iff pos]
  refine and_congr_right fun _ => ?_
  exact ⟨fun h i => h (e i), fun h j => by obtain ⟨i,rfl⟩ := sur j; exact h i⟩

private theorem compatible (sur : Function.Surjective e) (hd : Function.Injective d)
    (nc : ∃ j, c j ≠ 0) (hr : ∀ i, 0 ≤ r i) (hn : NoPole d (v ∘ e))
    (eq : system d c r (v ∘ e) = 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ c' in 𝓝 c, RegularMerges d c' r →
      ∀ S, Fiber d c' r S →
        ((window S (v ∘ e) δ).filter fun y => Setoid.ker e ≤ Setoid.ker y).card =
        ((words (v ∘ e) (rowOrder d (weights d c r (v ∘ e)))).filter
          fun y => Setoid.ker e ≤ Setoid.ker y).card := by
  have hv := (noPole_comp sur).mp hn
  have h := local_card hd nc (merge_nonneg hr e) hv ((system_comp sur hv).mp eq)
  filter_upwards [h,self_mem_nhdsWithin] with δ hδ pos
  filter_upwards [hδ] with c' near all S fiber
  obtain ⟨T,g⟩ := all k e sur
  rw [Pattern.pull_card sur (window_comp_iff (v := v) sur fiber g pos),
    Pattern.pull_card sur (words_comp_iff (v := v) sur _),
    weights_comp hv,near T g,card_words]

/-- Nearby tuples can lose coincidences but cannot acquire new ones. -/
theorem refine_kernel (z : Fin b → ℂ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y ∈ ball z δ, Setoid.ker y ≤ Setoid.ker z := by
  have near : ∀ᶠ y in 𝓝 z, ∀ i j, y i = y j → z i = z j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases eq : z i = z j
    · exact Eventually.of_forall fun _ _ => eq
    filter_upwards [((continuous_apply i).continuousAt.ne_iff_eventually_ne
      (continuous_apply j).continuousAt).mp eq] with y h
    exact fun e => (h e).elim
  obtain ⟨R,hR,sub⟩ := Metric.mem_nhds_iff.mp near
  filter_upwards [Ioo_mem_nhdsGT hR] with δ lt y hy
  exact fun {i j} => sub (ball_subset_ball lt.2.le hy) i j

theorem pattern (sur : Function.Surjective e) (hd : Function.Injective d)
    (nc : ∃ j, c j ≠ 0) (hr : ∀ i, 0 ≤ r i) (hn : NoPole d z)
    (eq : system d c r z = 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ c' in 𝓝 c, RegularMerges d c' r →
      ∀ S, Fiber d c' r S →
        ((window S z δ).filter fun y => Setoid.ker e ≤ Setoid.ker y).card =
        ((words z (rowOrder d (weights d c r z))).filter
          fun y => Setoid.ker e ≤ Setoid.ker y).card := by
  by_cases h : Setoid.ker e ≤ Setoid.ker z
  · obtain ⟨s,hs⟩ := sur.hasRightInverse
    have rewrite : z = (z ∘ s) ∘ e := funext fun i => (h (hs (e i))).symm
    rw [rewrite]
    exact compatible sur hd nc hr (rewrite ▸ hn) (rewrite ▸ eq)
  filter_upwards [refine_kernel z] with δ small
  refine Eventually.of_forall fun c' _ S _ => ?_
  have left : ((window S z δ).filter fun y => Setoid.ker e ≤ Setoid.ker y) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
    obtain ⟨mem,le⟩ := mem_filter.mp hy
    exact h (le.trans (small y (mem_filter.mp mem).2))
  have right : ((words z (rowOrder d (weights d c r z))).filter
      fun y => Setoid.ker e ≤ Setoid.ker y) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
    obtain ⟨mem,le⟩ := mem_filter.mp hy
    apply h
    intro i j he
    have a := mem_words.mp mem
    exact (a i).1.symm.trans ((congrArg Prod.fst (le he)).trans (a j).1)
  simp only [left,right,Finset.card_empty]

end
end Max.Hypotheses.PolyMax.Projective.Perturb
