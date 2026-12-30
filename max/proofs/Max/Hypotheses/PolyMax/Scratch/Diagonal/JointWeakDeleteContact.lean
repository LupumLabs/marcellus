import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSpine

/-! # The exact moving contact capacity

Each of the disjoint opposite pairs belongs to one actual connected
zero set for the same merge. The closed test retains terminal
vanishing poles. It never silently connects two disjoint pole
neighborhoods. The maximum is taken using only the original field
and the specified edge, before choosing any shortening or perturbation.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteContact

open Electrostatics Challenge Filter Set Topology
open JointWeakDeleteMerge JointWeakDeleteTips JointWeakDeletePairs
open JointWeakDeleteIndex JointWeakDeletePartition JointWeakDeleteQuota JointWeakDeleteNest
open JointWeakDeleteHull JointWeakDeleteChord JointWeakDeleteSpine
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n k : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n} {a u : ℝ}

theorem fine (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (T : Finset Space) :
    ∃ u > 0, ∀ x ∈ T, ∀ y ∈ T,
      y ∈ connectedComponentIn (sweep p q (merge q i j) u) x →
      y ∈ hull p q (merge q i j) x := by
  have fine : ∀ᶠ u in 𝓝 (0:ℝ), ∀ x ∈ T, ∀ y ∈ T,
      y ∈ connectedComponentIn (sweep p q (merge q i j) u) x →
      y ∈ hull p q (merge q i j) x := by
    refine T.eventually_all.mpr fun x _ => T.eventually_all.mpr fun y _ => ?_
    by_cases h : y ∈ hull p q (merge q i j) x
    · exact Eventually.of_forall fun _ _ => h
    rw [JointWeakDeleteHull.mem] at h
    push Not at h
    obtain ⟨v,big,out⟩ := h
    filter_upwards [gt_mem_nhds big] with u hu hit
    exact (out (nested p q _ x (show u < v from hu).le (subset_closure hit))).elim
  exact Filter.nonempty_of_mem (inter_mem
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ)) (mem_nhdsWithin_of_mem_nhds fine))

structure Contact (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (k : ℕ) where
  f : Fin k → Space
  g : Fin k → Space
  left : Function.Injective f
  right : Function.Injective g
  apart : ∀ a b, f a ≠ g b
  roots : ∀ a, Equilibrium p q (f a) ∧ Equilibrium p q (g a)
  signs : ∀ a, 0 < jac p q (f a) ∧ jac p q (g a) < 0
  join : ∀ a, g a ∈ hull p q (merge q i j) (f a)

theorem Contact.physical (C : Contact p q i j k) (hp : Function.Injective p)
    (active : ∀ k, q k ≠ 0) (mass : (∑ k, q k) ≠ 0) (dir : Directed q i j) (l : Fin k) :
    ∃ K ⊆ surface p q (merge q i j), IsCompact K ∧ IsConnected K ∧
      ((0:ℝ),C.f l) ∈ K ∧ ((0:ℝ),C.g l) ∈ K := by
  obtain ⟨a,b⟩ := C.roots l
  exact ⟨_,JointWeakDeleteSpine.subset hp active dir (C.f l),
    JointWeakDeleteSpine.compact hp active mass dir _,
    JointWeakDeleteSpine.connected hp active mass dir a,
    seated a (at_start hp dir.ne (active i) a),seated b (C.join l)⟩

def capacity (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) :=
  Nat.findGreatest (fun k => Nonempty (Contact p q i j k)) (JointWeakDeleteIndex.all p q).card

theorem attained (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) :
    Nonempty (Contact p q i j (capacity p q i j)) := by
  have empty : Nonempty (Contact p q i j 0) :=
    ⟨⟨Fin.elim0,Fin.elim0,fun {l} => Fin.elim0 l,fun {l} => Fin.elim0 l,
      fun l => Fin.elim0 l,fun l => Fin.elim0 l,fun l => Fin.elim0 l,fun l => Fin.elim0 l⟩⟩
  exact Nat.findGreatest_spec (P := fun k => Nonempty (Contact p q i j k))
    (Nat.zero_le _) empty

theorem below (r : Regular p q) (C : Contact p q i j k) : k ≤ capacity p q i j := by
  apply Nat.le_findGreatest _ (show Nonempty (Contact p q i j k) from ⟨C⟩)
  let g : Fin k → JointWeakDeleteIndex.all p q := fun l =>
    ⟨_,(member r).mpr (C.roots l).1⟩
  have inj : Function.Injective g := fun _ _ eq => C.left (congrArg Subtype.val eq)
  simpa using Fintype.card_le_of_injective g inj

theorem toll (hp : Function.Injective p) (active : ∀ k, q k ≠ 0)
    (r : Regular p q) (dir : Directed q i j) (fit : Fits p q i j u a)
    (keep : ∀ x ∈ JointWeakDeleteIndex.all p q, ∀ y ∈ JointWeakDeleteIndex.all p q,
      y ∈ connectedComponentIn (sweep p q (merge q i j) u) x →
      y ∈ hull p q (merge q i j) x) :
    cost p q (family p q i j a) ≤ capacity p q i j := by
  obtain ⟨f,g,hf,hg,ne,loc⟩ := JointWeakDeleteLedger.pack p q (separate p q i j a)
  refine below r ⟨f,g,hf,hg,ne,?_,fun k => ⟨(loc k).1,(loc k).2.1⟩,?_⟩
  · intro k
    obtain ⟨l,h,w⟩ := (loc k).2.2
    exact ⟨((JointWeakDeleteIndex.mem r).mp h).2,((JointWeakDeleteIndex.mem r).mp w).2⟩
  intro k
  obtain ⟨l,h,w⟩ := (loc k).2.2
  exact keep _ (Finset.mem_filter.mp h).1 _ (Finset.mem_filter.mp w).1
    (same_cell hp active dir fit r l h w)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteContact
