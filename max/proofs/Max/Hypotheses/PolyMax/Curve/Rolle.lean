import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Set.Card

/-! # Counting isolated zeros across a finite set of cuts

The derivative may vanish identically on some pole-free intervals.
Rolle between isolated zeros gives an isolated derivative zero on the
same interval, so intervals of identity require no separate estimate.
-/

namespace Max.Hypotheses.PolyMax.Curve

open Filter Topology Set Finset

set_option autoImplicit false

/-- Isolation tests a predicate on the entire punctured neighborhood. -/
def Single (P : ℝ → Prop) (x : ℝ) : Prop :=
  P x ∧ ∀ᶠ y in 𝓝[≠] x, ¬P y

theorem Single.congr {P Q : ℝ → Prop} {x : ℝ}
    (h : Single P x) (e : ∀ᶠ y in 𝓝 x, P y ↔ Q y) : Single Q x := by
  refine ⟨e.self_of_nhds.mp h.1, ?_⟩
  filter_upwards [h.2, e.filter_mono nhdsWithin_le_nhds] with y hy ey
  exact mt ey.mpr hy

private theorem isolated_rolle {x y : ℝ} {f : ℝ → ℝ} (lt : x < y)
    (an : AnalyticOnNhd ℝ f (Set.Icc x y))
    (hx : Single (fun t => f t = 0) x) (hy : f y = 0) :
    ∃ z ∈ Set.Ioo x y, Single (fun t => deriv f t = 0) z := by
  obtain ⟨z, hz, dz⟩ := exists_deriv_eq_zero lt
    (fun t ht => (an t ht).continuousAt.continuousWithinAt) (hx.1.trans hy.symm)
  refine ⟨z, hz, dz, ?_⟩
  have da : AnalyticOnNhd ℝ (deriv f) (Set.Icc x y) := fun t h => (an t h).deriv
  refine (da z (Ioo_subset_Icc_self hz)).eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
  intro flat
  have eq := da.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := (0 : ℝ)))
    isPreconnected_Icc (Ioo_subset_Icc_self hz) flat
  have hc (t) (ht : t ∈ Set.Ioo x y) : f t = f z :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu => (an u (Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => eq (Ioo_subset_Icc_self hu)) ht hz
  have he : f =ᶠ[𝓝 z] fun _ => f z := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht using hc t ht
  have same := an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_Icc (Ioo_subset_Icc_self hz) he
  have near := hx.2.filter_mono (nhdsGT_le_nhdsNE x)
  obtain ⟨t, ht, hne⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT lt)).and near).exists
  exact hne ((same (Ioo_subset_Icc_self ht)).trans
    ((same (Set.right_mem_Icc.mpr lt.le)).symm.trans hy))

/-- There are at most as many isolated zeros as derivative witnesses
plus the number of gaps caused by cuts. Endpoints can be included. -/
theorem count_rolle {D : Set ℝ} {P s : Finset ℝ} {f : ℝ → ℝ}
    {Q : ℝ → Prop} {N : ℕ}
    (connected : ∀ x ∈ D, ∀ y ∈ D, x < y → (∀ t ∈ Set.Ioo x y, t ∉ P) →
      Set.Icc x y ⊆ D)
    (an : ∀ x ∈ D, x ∉ P → AnalyticAt ℝ f x)
    (next : ∀ x ∈ D, x ∉ P → Single (fun t => deriv f t = 0) x → Q x)
    (bound : ∀ t : Finset ℝ, (∀ x ∈ t, Q x) → t.card ≤ N)
    (zero : ∀ x ∈ s, x ∈ D ∧ x ∉ P ∧ Single (fun t => f t = 0) x) :
    s.card ≤ N + P.card + 1 := by
  have fin : {x | Q x}.Finite := by
    by_contra inf
    obtain ⟨t, sub, size⟩ := Set.Infinite.exists_subset_card_eq inf (N + 1)
    exact Nat.not_succ_le_self N (size.symm.le.trans (bound t fun _ hx => sub hx))
  refine (card_le_of_interleaved (s := s) (t := fin.toFinset ∪ P) ?_).trans
    (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (bound _ fun _ hx => fin.mem_toFinset.mp hx) _)) 1)
  intro x hx y hy lt _
  obtain ⟨dx, px, sx⟩ := zero x hx
  obtain ⟨dy, py, sy⟩ := zero y hy
  by_cases hit : ∃ t ∈ Set.Ioo x y, t ∈ P
  · obtain ⟨t, ht, hp⟩ := hit
    exact ⟨t, mem_union_right _ hp, ht⟩
  push Not at hit
  have avoid (t) (ht : t ∈ Set.Icc x y) : t ∉ P := by
    rcases ht.1.eq_or_lt with rfl | l
    · exact px
    rcases ht.2.eq_or_lt with rfl | r
    · exact py
    exact hit _ ⟨l, r⟩
  have sub := connected x dx y dy lt hit
  obtain ⟨z, hz, dz⟩ := isolated_rolle lt (fun t ht => an _ (sub ht) (avoid t ht)) sx sy.1
  have iz := Ioo_subset_Icc_self hz
  exact ⟨z, mem_union_left _ (fin.mem_toFinset.mpr (next z (sub iz) (avoid z iz) dz)), hz⟩

end Max.Hypotheses.PolyMax.Curve
