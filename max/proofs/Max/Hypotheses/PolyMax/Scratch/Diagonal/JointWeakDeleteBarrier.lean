import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteTrace

/-! # Exact field barrier for a merge

The strict triangle inequality on the boundary is equivalent to
excluding every zero of the affine field there. No gain or direction
test is imposed inside, even at the intervening singular levels.
One shortened perturbation preserves any finite family of such barriers.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteBarrier

open Electrostatics Challenge SignSpread Height Set Filter Topology
open JointWeakDeleteRegion JointWeakDeleteIndex JointWeakDeleteFamily

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {P : Fin m → Space} {Q : Fin m → ℝ} {U : Set Space}

def Strict (p : Fin n → Space) (q : Fin n → ℝ) (P : Fin m → Space)
    (Q : Fin m → ℝ) (U : Set Space) :=
  ∀ y ∈ frontier U, ‖field P Q y - field p q y‖ < ‖field p q y‖ + ‖field P Q y‖

structure Barrier (p : Fin n → Space) (q : Fin n → ℝ) (P : Fin m → Space)
    (Q : Fin m → ℝ) (U : Set Space) : Prop where
  op : IsOpen U
  compact : IsCompact (closure U)
  before : Away p U
  after : Away P U
  edge : Strict p q P Q U

theorem smooth (h : Barrier p q P Q U) (t : ℝ) {x : Space} (hx : x ∈ closure U) :
    ContDiffAt ℝ 2 (line p q P Q) (t,x) := by
  have a : ContDiffAt ℝ 2 (field p q) x := (analyticAt_field (h.before _ hx) q).contDiffAt
  have b : ContDiffAt ℝ 2 (field P Q) x := (analyticAt_field (h.after _ hx) Q).contDiffAt
  have s := a.comp (t,x) (contDiffAt_snd (𝕜 := ℝ))
  have z := b.comp (t,x) (contDiffAt_snd (𝕜 := ℝ))
  exact s.add (contDiffAt_fst.smul (z.sub s))

theorem avoid (h : Barrier p q P Q U) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {x : Space} (hx : x ∈ frontier U) : line p q P Q (t,x) ≠ 0 := by
  intro bad
  exact (h.edge _ hx).ne (JointWeakDeleteTrace.equality ht bad)

theorem degree (h : Barrier p q P Q U) {s t : Finset Space}
    (old : ∀ x, x ∈ s ↔ x ∈ U ∧ field p q x = 0)
    (new : ∀ x, x ∈ t ↔ x ∈ U ∧ field P Q x = 0)
    (a : ∀ x ∈ s, Nondegenerate p q x) (b : ∀ x ∈ t, Nondegenerate P Q x) :
    signed p q s = signed P Q t := by
  let F := line p q P Q
  let D := Icc (0:ℝ) 1 ×ˢ closure U
  have compact : IsCompact D := isCompact_Icc.prod h.compact
  have cont : ContinuousOn F D := fun z hz =>
    (smooth h z.1 hz.2).continuousAt.continuousWithinAt
  have cK := (compact.of_isClosed_subset
    (cont.preimage_isClosed_of_isClosed compact.isClosed (isClosed_singleton (x := 0)))
    inter_subset_left).image continuous_snd
  have sub : Prod.snd '' (D ∩ F ⁻¹' {0}) ⊆ U := by
    rintro _ ⟨⟨u,y⟩,⟨⟨hu,hy⟩,zero⟩,rfl⟩
    by_contra out
    exact avoid h hu (show y ∈ frontier U from ⟨hy,fun k => out (interior_subset k)⟩) zero
  have first : (fun y => F (0,y)) = field p q := by ext; simp [F,line]
  have last : (fun y => F (1,y)) = field P Q := by ext; simp [F,line]
  unfold signed
  rw [← first,← last]
  apply LocalDegree.invariant h.op
    (fun u _ _ hy => smooth h u (subset_closure hy)) cK sub
    (fun u hu y hy zero => ⟨(u,y),⟨⟨hu,subset_closure hy⟩,zero⟩,rfl⟩)
  · simpa only [F,line,zero_smul,add_zero] using old
  · simpa only [F,line,one_smul,add_sub_cancel] using new
  · rw [first]
    exact fun _ hy => (a _ hy).2
  · rw [last]
    exact fun _ hy => (b _ hy).2

theorem preserve (a : Regular p q) (b : Regular P Q) (h : Barrier p q P Q U) :
    signed p q (part p q U) = signed P Q (part P Q U) :=
  degree h (zeros a h.before) (zeros b h.after) (regular a U) (regular b U)

variable {A : Path.P m} {ι : Type*} [Finite ι] {V : ι → Set Space}

theorem near (h : Barrier p q A.1 A.2 U) :
    ∀ᶠ B in 𝓝 A, Barrier p q B.1 B.2 U := by
  have hold : ∀ᶠ B in 𝓝 A, Strict p q B.1 B.2 U := by
    have compact := h.compact.of_isClosed_subset isClosed_frontier frontier_subset_closure
    apply StableCompact.uniform (test := fun w : Path.P m × Space =>
      ‖field w.1.1 w.1.2 w.2 - field p q w.2‖ <
        ‖field p q w.2‖ + ‖field w.1.1 w.1.2 w.2‖) compact
    intro x hx
    have mem := frontier_subset_closure (s := U) hx
    have f : ContinuousAt (fun w : Path.P m × Space => field p q w.2) (A,x) :=
      (Folds.smooth_field (f := fun _ => (p,q)) contDiffAt_const contDiffAt_snd
        (h.before x mem)).continuousAt
    have g : ContinuousAt (fun w : Path.P m × Space => field w.1.1 w.1.2 w.2) (A,x) :=
      (Folds.smooth_field contDiffAt_fst contDiffAt_snd (h.after x mem)).continuousAt
    exact (g.sub f).norm.eventually_lt (f.norm.add g.norm) (h.edge x hx)
  filter_upwards [StableCompact.away (A := A) h.compact h.after,hold] with B off edge
  exact ⟨h.op,h.compact,h.before,off,edge⟩

theorem joint (hm : 0 < m) (h : ∀ i, Barrier p q A.1 A.2 (V i)) :
    ∃ᶠ B in 𝓝 A, Chamber.AllGood (parameters B.1 B.2) ∧
      ∀ i, Barrier p q B.1 B.2 (V i) :=
  (GenericDense.fresh hm A).and_eventually (eventually_all.mpr fun i => near (A := A) (h i))

theorem shrink {p : Fin (m+1) → Space} {q Q : Fin (m+1) → ℝ} {i : Fin (m+1)}
    (zero : Q i = 0) (h : Barrier p q p Q U) :
    Barrier p q (drop p Q i).1 (drop p Q i).2 U := by
  have e : field (drop p Q i).1 (drop p Q i).2 = field p Q := by
    funext y
    rw [field,field,Fin.sum_univ_succAbove (n := m) _ i]
    simp only [Electrostatics.weight,zero,zero_div,zero_smul,zero_add,drop,Function.comp_apply]
  refine ⟨h.op,h.compact,h.before,fun _ hy _ => h.after _ hy _,?_⟩
  unfold Strict
  rw [e]
  exact h.edge

theorem simultaneous {p : Fin (m+1) → Space} {q Q : Fin (m+1) → ℝ} {i : Fin (m+1)}
    (hm : 0 < m) (zero : Q i = 0) (r : Regular p q)
    (regions : ∀ j, Barrier p q p Q (V j)) :
    ∃ᶠ B in 𝓝 (drop p Q i), Chamber.AllGood (Height.parameters B.1 B.2) ∧
      ∀ j, Barrier p q B.1 B.2 (V j) ∧
        signed p q (part p q (V j)) = signed B.1 B.2 (part B.1 B.2 (V j)) := by
  refine (joint (A := drop p Q i) hm
    (fun j => shrink zero (regions j))).mono ?_
  exact fun _ h => ⟨h.1,fun j => ⟨h.2 j,preserve r h.1.good.regular (h.2 j)⟩⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteBarrier
