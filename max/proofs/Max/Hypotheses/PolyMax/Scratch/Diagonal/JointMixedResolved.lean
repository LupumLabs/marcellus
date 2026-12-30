import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedIsolation
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedNetworkTarget

/-! # Mixed components with a quantitatively regular fold

A single such fold, anywhere on the component, suffices. There are
O(n (L+1)^3) such components per donor, even with many folds on one
component. At the original depth D this gives O(n^4) per donor and
excludes them from both K231 remainders.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedResolved

open Electrostatics JointWeakDeleteGeneric JointWeakDeleteTips JointWeakDeleteMerge
open JointMixedRegions JointMixedIsolation JointMixedComponent JointMixedMinority
open JointMixedCrowded JointPolynomialPrice
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {i j : Fin n} {C U : Block} {T : Finset Space} {w : ℝ × Space}

def RegularAt (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (L : ℕ) (w : ℝ × Space) :=
  w ∈ singular p q (merge q i j) ∧ ∃ m, 2*m+54 ≤ L ∧ Controlled p q (merge q i j) w m

def resolved (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (L : ℕ) (T : Finset Space) :=
  (mixed p q i j T).filter fun C => ∃ w ∈ C, RegularAt p q i j L w

theorem alone (nz : q i ≠ 0) (d : Directed q i j) (hw : RegularAt p q i j L w)
    (h : Visits p q i j L C (zone p q i j L w)) : w ∈ C := by
  obtain ⟨s,m,depth,gain⟩ := hw
  obtain ⟨z,hz,other,same⟩ := h
  have move : ∃ a, (merge q i j - q) a ≠ 0 := by
    exact ⟨i,by rw [Pi.sub_apply,JointWeakDeleteMerge.zero _ d.ne,zero_sub]; exact neg_ne_zero.mpr nz⟩
  have in_zone : z ∈ zone p q i j L w := by
    rw [← same]
    exact mem_connectedComponentIn (inside (active nz d.ne) other (by positivity))
  exact (unique (active nz d.ne) move s gain depth other in_zone) ▸ hz

theorem count :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n},
      q i ≠ 0 → Directed q i j → ∀ L : ℕ, ∀ T : Finset Space,
      (resolved p q i j L T).card ≤ K*n*(L+1)^3 := by
  obtain ⟨K,boxes⟩ := inventory
  refine ⟨K,?_⟩
  intro n _ p q i j nz d L T
  obtain ⟨A,size,mem⟩ := boxes (p := p) nz d L
  let F := resolved p q i j L T
  choose w in_C ok using fun C : F => (Finset.mem_filter.mp C.property).2
  let f (C : F) : A := ⟨zone p q i j L (w C),(mem _).mpr ⟨_,(ok C).1,rfl⟩⟩
  have inj : Function.Injective f := by
    intro C D eq
    have a := (Finset.mem_filter.mp (Finset.mem_filter.mp C.property).1).1
    have b := (Finset.mem_filter.mp (Finset.mem_filter.mp D.property).1).1
    exact Subtype.ext (shared a b (in_C C) (alone nz d (ok C)
      ⟨_,in_C D,(ok D).1,congrArg Subtype.val eq.symm⟩))
  have le := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_coe] at le
  exact le.trans size

theorem linear_count :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n},
      Ready p q → Directed q i j → ∀ T : Finset Space,
      (resolved p q i j (linear n) T).card ≤ K*n^4 := by
  obtain ⟨K,h⟩ := count
  refine ⟨K*2^3,?_⟩
  intro n _ p q i j r d T
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have le := (JointPolynomialPrice.range n).1
  calc
    _ ≤ K*n*(linear n+1)^3 := h (r.prepared.active i) d _ _
    _ ≤ K*n*(2*n)^3 := by gcongr; omega
    _ = _ := by ring

theorem paid (r : Ready p q) (d : Directed q i j) :
    resolved p q i j (linear n) T ⊆ removed p q i j T := by
  intro C hc
  obtain ⟨h,w,hw,ok⟩ := Finset.mem_filter.mp hc
  refine sparse h (U := zone p q i j (linear n) w) ⟨w,hw,ok.1,rfl⟩
    (le_trans (Finset.card_le_one.mpr ?_) (Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (NeZero.ne n))))
  intro A ha B hb
  obtain ⟨a,av⟩ := Finset.mem_filter.mp ha
  obtain ⟨b,bv⟩ := Finset.mem_filter.mp hb
  exact shared (Finset.mem_filter.mp a).1 (Finset.mem_filter.mp b).1
    (alone (r.prepared.active i) d ok av) (alone (r.prepared.active i) d ok bv)

theorem flat (r : Ready p q) (d : Directed q i j) (hc : C ∈ crowded p q i j T)
    (hw : w ∈ C) (s : w ∈ singular p q (merge q i j)) {m : ℕ} (h : 2*m+54 ≤ linear n) :
    ¬ Controlled p q (merge q i j) w m := by
  intro g
  exact (Finset.mem_sdiff.mp (paid r d (Finset.mem_filter.mpr
    ⟨JointMixedCrowded.sub hc,w,hw,s,m,h,g⟩))).2 hc

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedResolved
