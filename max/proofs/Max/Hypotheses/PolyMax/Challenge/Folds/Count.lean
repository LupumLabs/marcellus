import Max.Hypotheses.PolyMax.Challenge.Differential
import Max.Hypotheses.PolyMax.Challenge.Stability
import Max.Hypotheses.PolyMax.Challenge.Folds.Fiber

/-! # A simple singular time costs at most two equilibria -/

namespace Max.Hypotheses.PolyMax.Challenge.Folds

open Electrostatics Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open Path Set Metric ExteriorStability

variable {n : ℕ} {path : ℝ → P n} {t : ℝ}

/-- A fixed compact region contains all roots throughout a neighborhood
of this time, and stays clear of the moving sites. -/
def Captured (path : ℝ → P n) (t : ℝ) : Prop :=
  ∃ K : Set Space, IsCompact K ∧ ∀ᶠ s in 𝓝 t,
    (∀ x ∈ K, ∀ i, x ≠ (path s).1 i) ∧
    ∀ x, Equilibrium (path s).1 (path s).2 x → x ∈ interior K

private theorem Captured.outside (stay : Captured path t) (sm : ContDiff ℝ 1 path)
    {U : Set Space} (op : IsOpen U)
    (clean : ∀ y ∈ closure U, Equilibrium (path t).1 (path t).2 y → y ∈ U)
    (outside : ∀ y ∉ U, Equilibrium (path t).1 (path t).2 y →
      Nondegenerate (path t).1 (path t).2 y) :
    ∃ k : ℕ, ∀ᶠ s in 𝓝 t,
      (equilibria (path s).2 (path s).1 \ U).encard = k ∧
      ∀ y ∉ U, Equilibrium (path s).1 (path s).2 y →
        Nondegenerate (path s).1 (path s).2 y := by
  obtain ⟨K,compact,capture⟩ := stay
  let L := K \ U
  let F (s : ℝ) := field (path s).1 (path s).2
  have away := capture.self_of_nhds.1
  have root (y : Space) (hy : y ∈ zeros L (F t)) : Equilibrium (path t).1 (path t).2 y :=
    ⟨away y hy.1.1,hy.2⟩
  have inside (y : Space) (hy : y ∈ zeros L (F t)) : y ∈ interior L := by
    have out : y ∈ (closure U)ᶜ := fun h => hy.1.2 (clean y h (root y hy))
    refine mem_interior.mpr ⟨interior K ∩ (closure U)ᶜ,
      fun z hz => ⟨interior_subset hz.1,fun h => hz.2 (subset_closure h)⟩,
      isOpen_interior.inter isClosed_closure.isOpen_compl,?_,out⟩
    exact capture.self_of_nhds.2 y (root y hy)
  have smooth (y : Space) (hy : y ∈ L) : ContDiffAt ℝ 1 (Function.uncurry F) (t,y) :=
    smooth_force sm (away y hy.1)
  have count := (exact_count (compact.diff op) (fun y hy => (smooth y hy).continuousAt)
    inside (fun y h => smooth y h.1) (fun y h => (outside y h.1.2 (root y h)).2)).2
  refine ⟨(zeros L (F t)).ncard,?_⟩
  filter_upwards [count,capture] with s hs cap
  have eq : equilibria (path s).2 (path s).1 \ U = zeros L (F s) := by
    ext y
    refine ⟨fun h => ?_,fun h => ⟨mem_iff.mpr ⟨cap.1 y h.1.1,h.2⟩,h.1.2⟩⟩
    have ey := mem_iff.mp h.1
    exact ⟨⟨interior_subset (cap.2 y ey),h.2⟩,ey.2⟩
  rw [eq,← hs.1.cast_ncard_eq,hs.2.1]
  refine ⟨rfl,fun y out ey => ⟨ey,(hs.2.2 y ?_).2⟩⟩
  rw [← eq]
  exact ⟨mem_iff.mpr ey,out⟩

private theorem count_both {S B : Set Space} {k : ℕ}
    (outside : (S \ B).encard = k) (inside : (S ∩ B).encard ≤ 2) :
    ∃ l : ℕ, S.encard = l ∧ k ≤ l ∧ l ≤ k + 2 := by
  have lower : (k : ℕ∞) ≤ S.encard := outside ▸ encard_mono sdiff_subset
  have upper : S.encard ≤ ((k + 2 : ℕ) : ℕ∞) := by
    have cover : S ⊆ (S \ B) ∪ (S ∩ B) := by
      intro y hy
      by_cases h : y ∈ B
      · exact Or.inr ⟨hy,h⟩
      exact Or.inl ⟨hy,h⟩
    refine (encard_mono cover).trans ((encard_union_le _ _).trans ?_)
    rw [outside,Nat.cast_add,Nat.cast_ofNat]
    exact add_le_add le_rfl inside
  obtain ⟨_,l,eq,le⟩ := encard_le_coe_iff.mp upper
  rw [eq] at lower
  exact ⟨l,eq,by exact_mod_cast lower,le⟩

/-- At a simple event, the count away from a single ball is constant
and the ball contains at most two roots. The same bound holds at every
regular time, where ordinary stability gives a constant count. -/
theorem Simple.local_count_of_capture (h : Simple path t) (sm : ContDiff ℝ 1 path)
    (stay : Captured path t) :
    ∃ k : ℕ, ∀ᶠ s in 𝓝[≠] t,
      (∀ x, Equilibrium (path s).1 (path s).2 x → Nondegenerate (path s).1 (path s).2 x) ∧
      ∃ l : ℕ, (equilibria (path s).2 (path s).1).encard = l ∧ k ≤ l ∧ l ≤ k+2 := by
  by_cases reg : ∀ x, Equilibrium (path t).1 (path t).2 x → Nondegenerate (path t).1 (path t).2 x
  · obtain ⟨k,near⟩ := stay.outside sm (U := ∅) isOpen_empty (by simp) (fun y _ => reg y)
    refine ⟨k,?_⟩
    filter_upwards [near.filter_mono nhdsWithin_le_nhds] with s hs
    exact ⟨fun y => hs.2 y (notMem_empty _),k,by simpa using hs.1,le_rfl,Nat.le_add_right _ _⟩
  push Not at reg
  obtain ⟨x,root,bad⟩ := reg
  obtain ⟨v,crit⟩ := not_regular (data := path t) root bad
  obtain ⟨U,hU,only,few⟩ := h.fiber sm crit
  obtain ⟨r,pos,sub⟩ := nhds_basis_closedBall.mem_iff.mp hU
  have center : x ∈ ball x r := mem_ball_self pos
  obtain ⟨k,outside⟩ := stay.outside sm (U := ball x r) isOpen_ball
    (fun y hy ey => (only y (sub (closure_ball_subset_closedBall hy)) ey).symm ▸ center)
    (fun y hy ey => by
      by_contra wrong
      obtain ⟨w,hw⟩ := not_regular (data := path t) ey wrong
      exact hy ((h.unique y w x v hw crit).symm ▸ center))
  refine ⟨k,?_⟩
  filter_upwards [few,outside.filter_mono nhdsWithin_le_nhds] with s inside out
  refine ⟨fun y ey => ?_,count_both out.1 ((encard_mono ?_).trans inside.2)⟩
  · by_cases hy : y ∈ ball x r
    · exact inside.1 y (sub (ball_subset_closedBall hy)) ey
    exact out.2 y hy ey
  exact fun _ h => ⟨sub (ball_subset_closedBall h.2),mem_iff.mp h.1⟩

theorem Simple.local_count_one (h : Simple path t) (sm : ContDiff ℝ 1 path)
    (good : Good (path t)) :
    ∃ k : ℕ, ∀ᶠ s in 𝓝[≠] t,
      (∀ x, Equilibrium (path s).1 (path s).2 x → Nondegenerate (path s).1 (path s).2 x) ∧
      ∃ l : ℕ, (equilibria (path s).2 (path s).1).encard = l ∧ k ≤ l ∧ l ≤ k+2 := by
  obtain ⟨K,compact,_,capture⟩ := compact_capture good.injective good.active good.mass
    isOpen_univ (subset_univ _)
  exact h.local_count_of_capture sm ⟨K,compact,(sm.continuous.tendsto t).eventually capture⟩

theorem Simple.local_count (h : Simple path t) (smooth : ContDiff ℝ 2 path)
    (good : Good (path t)) :
    ∃ k : ℕ, ∀ᶠ s in 𝓝[≠] t,
      (∀ x, Equilibrium (path s).1 (path s).2 x → Nondegenerate (path s).1 (path s).2 x) ∧
      ∃ l : ℕ, (equilibria (path s).2 (path s).1).encard = l ∧ k ≤ l ∧ l ≤ k+2 :=
  h.local_count_one (smooth.of_le (by norm_num)) good

end
end Max.Hypotheses.PolyMax.Challenge.Folds
