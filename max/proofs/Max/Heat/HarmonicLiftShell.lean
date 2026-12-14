import Max.Heat.HarmonicLiftFragment
import Max.Heat.HarmonicLiftLocalization
import Max.Heat.HarmonicLiftPeel

/-!
# Geometry of the full fragmented state

The shell and island witness opposite children of the heavy ancestor.
With at least two shell siblings, the two outermost siblings give the
consecutive heavy blocks for the first-probe exchange.
-/

namespace Max.HarmonicLiftFragment

open AdaptiveProbes HarmonicLiftAdaptive HarmonicLiftBatches
open HarmonicLiftLocalization HarmonicLiftPeel
open scoped Classical

set_option autoImplicit false

variable {Q : Type*} {ask : Q → Word → Prop} {q : Q} {m r s a h : ℕ}

noncomputable def weight (m r s a : ℕ) (x : Word) : ℕ :=
  if x.length = m then (if x ∈ Heavy m r s a then 2 else 1) else 0

theorem cap (m r s a : ℕ) : ∀ x, weight m r s a x ≤ 2 := by
  intro x
  unfold weight
  split_ifs <;> decide

theorem full (m r s a : ℕ) : ∀ x : Word, 0 < weight m r s a x ↔ x.length = m := by
  intro x
  unfold weight
  split_ifs <;> simp_all

theorem heavy (valid : s < a) (shell : a < r) (within : r ≤ m) (x : Word) :
    1 < weight m r s a x ↔ x ∈ Heavy m r s a := by
  by_cases mem : x ∈ Heavy m r s a
  · obtain ⟨v, hv, eq⟩ := inside valid shell within mem
    have lx : x.length = m := by rw [eq, List.length_append, hv, size within]
    simp [weight, lx, mem]
  simp [weight, mem]
  split <;> decide

private theorem right (pos : 0 < r) :
    extensions (spine m r ++ [true]) (r-1) ⊆ block m r := by
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨true :: v, by simp [hv]; omega, by simp⟩

private theorem separate (pos : 0 < r) (within : r ≤ m) :
    Disjoint (extensions (spine m r ++ [true]) (r-1)) (block m (r-1)) := by
  have eq : spine m (r-1) = spine m r ++ [false] := by
    rw [spine, spine, show m-(r-1) = m-r+1 by omega, List.replicate_succ']
  rw [block, eq]
  apply Set.disjoint_left.mpr
  rintro _ ⟨v, _, rfl⟩ ⟨u, _, same⟩
  simp at same

theorem top_fresh (valid : s < a) (shell : a < r) (within : r ≤ m) :
    ∀ x ∈ extensions (spine m r ++ [true]) (r-1), 1 < weight m r s a x := by
  intro x hx
  apply (heavy valid shell within x).mpr
  refine .inl ⟨right (by omega) hx, ?_⟩
  intro ha
  exact Set.disjoint_left.mp (separate (by omega) within) hx (nested (by omega) (by omega) ha)

theorem island_fresh (valid : s < a) (shell : a < r) (within : r ≤ m) :
    ∀ x ∈ block m s, 1 < weight m r s a x :=
  fun x hx => (heavy valid shell within x).mpr (.inr hx)

theorem apart (valid : s < a) (shell : a < r) (within : r ≤ m) :
    Disjoint (extensions (spine m r ++ [true]) (r-1)) (block m s) :=
  (separate (by omega) within).mono_right (nested (by omega) (by omega))

/-- The top sibling and island witness different children of the ancestor. -/
theorem lca (valid : s < a) (shell : a < r) (within : r ≤ m) :
    HeavyLCA (spine m r) (weight m r s a) := by
  let t := spine m r ++ [true]
  let x := t ++ List.replicate (r-1) false
  let y := spine m s ++ List.replicate s false
  have hx : x ∈ extensions t (r-1) := ⟨_, List.length_replicate, rfl⟩
  have hy : y ∈ block m s := ⟨_, List.length_replicate, rfl⟩
  have fresh := top_fresh valid shell within x hx
  have island := island_fresh valid shell within y hy
  have common (z) (hz : 1 < weight m r s a z) : spine m r <+: z := by
    obtain ⟨v, _, eq⟩ := inside valid shell within ((heavy valid shell within z).mp hz)
    exact ⟨v, eq.symm⟩
  refine ⟨⟨x, fresh⟩, common, ?_⟩
  intro c all
  apply List.prefix_of_prefix_length_le (all x fresh) (common x fresh)
  by_contra! longer
  have sub : t <+: c :=
    List.prefix_of_prefix_length_le (List.prefix_append ..) (all x fresh) (by simp [t]; omega)
  have ly := (full m r s a y).mp (lt_trans Nat.zero_lt_one island)
  have len : t.length + (r-1) = m := child within (by omega) true
  exact Set.disjoint_left.mp (apart valid shell within)
    ((prefix_iff (ly.trans len.symm)).mp
      (List.prefix_iff_eq_take.mp (sub.trans (all y island))).symm) hy

/-- Two consecutive shell siblings satisfy the exchange hypotheses. -/
theorem shell_state (valid : s < a) (wide : a < h+1) (within : h+2 ≤ m) :
    Shell m h (spine m (h+2)) true (weight m (h+2) s a) := by
  have shell : a < h+2 := by omega
  refine ⟨size within, cap m (h+2) s a, fun x => (full m (h+2) s a x).mp,
    fun x hx => inside valid shell within ((heavy valid shell within x).mp hx),
    fun x lx _ => (full m (h+2) s a x).mpr lx, top_fresh valid shell within, ?_⟩
  have next : h+1 ≤ m := by omega
  refine ⟨spine m (h+1) ++ [true], child next (by omega) true,
    (separate (by omega) within).mono_right (right (by omega)), ?_⟩
  intro x hx
  apply (heavy valid shell within x).mpr
  have old := (heavy valid wide next x).mp (top_fresh valid wide next x hx)
  rcases old with left | island
  · exact .inl ⟨nested (by omega) within left.1, left.2⟩
  exact .inr island

/-- Rejection spends one unit on precisely the outermost sibling.
At the last sibling the remaining shell is empty. -/
theorem reject (valid : s < a) (shell : a < r) (within : r ≤ m)
    (test : ∀ x : Word, x.length = m →
      (ask q x ↔ x.take (spine m r ++ [true]).length = spine m r ++ [true])) :
    update ask (weight m r s a) q False = weight m (r-1) s a := by
  funext x
  by_cases lx : x.length = m
  case neg => simp [weight, update, lx]
  have probe := (test x lx).trans (prefix_iff (lx.trans (child within (by omega) true).symm))
  by_cases hit : ask q x
  · have mem := probe.mp hit
    have old := (heavy valid shell within x).mp (top_fresh valid shell within x mem)
    have outside : x ∉ Heavy m (r-1) s a := by
      rintro (left | island)
      · exact Set.disjoint_left.mp (separate (by omega) within) mem left.1
      exact Set.disjoint_left.mp (apart valid shell within) mem island
    simp [update, hit, weight, lx, old, outside]
  have same : x ∈ Heavy m r s a ↔ x ∈ Heavy m (r-1) s a := by
    constructor
    · rintro (left | island)
      · refine .inl ⟨?_, left.2⟩
        by_contra miss
        exact hit (probe.mpr (split within (by omega) left.1 miss))
      exact .inr island
    rintro (left | island)
    · exact .inl ⟨nested (by omega) within left.1, left.2⟩
    exact .inr island
  simp [weight, update, lx, hit, same]

end Max.HarmonicLiftFragment
