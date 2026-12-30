import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleDegree

/-! # A perfect pairing of signed tips on the actual compact zero set

There is no prescribed break at a turning point. Include the donor
pole exactly once and keep every shortened root.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCyclePairing

open Electrostatics Index Set JointWeakDeleteGeneric JointWeakDeleteTips JointWeakDeleteIndex
open JointCycleEnds JointCycleDegree JointMixedCageBalance
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {m : ℕ} {p : Fin (m+1) → Space} {q : Fin (m+1) → ℝ} {i j : Fin (m+1)}
  {U : Set (track p q i j)}

theorem restrict (T : Finset Space) (P : ↥T → Prop) (V : Set Space) (v : Space → ℝ)
    (eq : ∀ a, P a ↔ a.val ∈ V) :
    (∑ a : ↥T, if P a then v a else 0) = ∑ x ∈ T.filter (· ∈ V), v x := by
  rw [Finset.sum_filter,← Finset.sum_coe_sort T]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [eq a]

theorem away (r : Ready p q) (d : Directed q i j) (h : IsClopen U)
    (miss : point r d (.inr (.inr ())) ∉ U) :
    (∑ e : Ends p q i j, if point r d e ∈ U then orientation (sign e) else 0) = 0 := by
  let B := reduced p q i j
  have a := restrict (JointWeakDeleteIndex.all p q) (fun x => point r d (.inl x) ∈ U)
    (zone U) (fun x => orientation (fderiv ℝ (field p q) x).det)
    (fun x => (accept r d U (point r d (.inl x)) (((before r).zeros _).mp x.property).1).symm)
  have b := restrict (JointWeakDeleteIndex.all B.1 B.2) (fun x => point r d (.inr (.inl x)) ∈ U)
    (zone U) (fun x => orientation (fderiv ℝ (field B.1 B.2) x).det)
    (fun x => (accept r d U (point r d (.inr (.inl x)))
      ((finish r d).mp (((after r d).zeros _).mp x.property)).1).symm)
  have eq := (a.trans (degree r d h miss)).trans b.symm
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_unique (ι := Unit)]
  have pol : point r d (.inr (.inr (default : Unit))) ∉ U := miss
  rw [if_neg pol,add_zero]
  refine add_eq_zero_iff_eq_neg.mpr (eq.trans ?_)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  split
  · rw [sign,reversed,neg_neg]
  exact (neg_zero).symm

theorem balanced (r : Ready p q) (d : Directed q i j) :
    Balanced (point r d) sign := by
  intro U h
  rw [Finset.sum_filter]
  by_cases mem : point r d (.inr (.inr ())) ∈ U
  · have eq := away r d h.compl (fun bad => bad mem)
    have tot := total r d
    apply add_left_cancel (a := ∑ e : Ends p q i j,
      @ite ℝ (point r d e ∈ Uᶜ) (Classical.propDecidable _) (orientation (sign e)) 0)
    rw [add_zero,← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl ?_).trans (tot.trans eq.symm)
    intro e _
    by_cases h : point r d e ∈ U <;> simp [h]
  exact away r d h mem

abbrev Plus (p : Fin (m+1) → Space) (q : Fin (m+1) → ℝ) (i j : Fin (m+1)) :=
  {a : Ends p q i j // 0 < sign a}

abbrev Minus (p : Fin (m+1) → Space) (q : Fin (m+1) → ℝ) (i j : Fin (m+1)) :=
  {a : Ends p q i j // sign a < 0}

structure Matching (r : Ready p q) (d : Directed q i j) where
  partner : Plus p q i j ≃ Minus p q i j
  along : ∀ a, point r d (partner a).val ∈ connectedComponent (point r d a.val)

theorem exists_matching (r : Ready p q) (d : Directed q i j) : Nonempty (Matching r d) := by
  haveI := isCompact_iff_compactSpace.mp (JointMixedLocus.compact r d)
  let f := fun a : Plus p q i j => connectedComponent (point r d a.val)
  let g := fun a : Minus p q i j => connectedComponent (point r d a.val)
  let e (C) : {a // f a = C} ≃ {b // g b = C} :=
    Fintype.equivOfCardEq (equal (balanced r d) C)
  exact ⟨⟨Equiv.ofFiberEquiv e,fun a =>
    connectedComponent_eq_iff_mem.mp (Equiv.ofFiberEquiv_map e a)⟩⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCyclePairing
