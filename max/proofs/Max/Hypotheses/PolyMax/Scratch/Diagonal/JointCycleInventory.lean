import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleCover

/-! # Count the two endpoint inventories by physical pairs

In the complete pairing an edge either uses two starts, two final
tips, or one of each. A final tip may be the pole. In a closed
subfamily all final tips are actual shortened roots.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleInventory

open Electrostatics JointWeakDeleteGeneric JointWeakDeleteTips JointMixedMinority
open JointCycleEnds JointCyclePairing JointCycleComponent JointCycleCover Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {m L : ℕ} {p : Fin (m+1) → Space} {q : Fin (m+1) → ℝ}
  {i j : Fin (m+1)} {r : Ready p q} {d : Directed q i j} {M : Matching r d}
  {G : Finset (Plus p q i j)}

def initial : Ends p q i j → Prop
  | .inl _ => True
  | .inr _ => False

def debit (M : Matching r d) (G : Finset (Plus p q i j)) :=
  G.filter fun a => initial a.val ∧ initial (M.partner a).val

def credit (M : Matching r d) (G : Finset (Plus p q i j)) :=
  G.filter fun a => ¬initial a.val ∧ ¬initial (M.partner a).val

theorem final_pair [NeZero m] (h : Closed M L G) {a} (ha : a ∈ credit M G) :
    ∃ b c : finalRoots p q i j, b ≠ c ∧ a.val = .inr (.inl b) ∧
      (M.partner a).val = .inr (.inl c) := by
  obtain ⟨mem,u,v⟩ := mem_filter.mp ha
  obtain ⟨x,y⟩ := no_pole h mem
  have from_end (e : Ends p q i j) (notOld : ¬ initial e) (notPole : e ≠ .inr (.inr ())) :
      ∃ b, e = .inr (.inl b) := by
    rcases e with a|b|z
    · exact (notOld trivial).elim
    · exact ⟨b,rfl⟩
    exact (notPole rfl).elim
  obtain ⟨b,hb⟩ := from_end _ u x
  obtain ⟨c,hc⟩ := from_end _ v y
  refine ⟨b,c,?_,hb,hc⟩
  rintro rfl
  have eq := hb.trans hc.symm
  exact (M.partner a).property.not_ge (eq ▸ a.property.le)

theorem sum (M : Matching r d) (f : Ends p q i j → ℕ) :
    (∑ a : Plus p q i j, (f a.val + f (M.partner a).val)) = ∑ x, f x := by
  let P := fun e : Ends p q i j => 0 < sign e
  have yes : ∀ e, e ∈ univ.filter P ↔ 0 < sign e := by simp [P]
  have no : ∀ e, e ∈ univ.filter (fun a => ¬P a) ↔ sign e < 0 := by
    intro e
    simp only [mem_filter,mem_univ,true_and,P,not_lt]
    exact ⟨fun h => h.lt_of_ne (JointCycleEnds.nonzero r d e),le_of_lt⟩
  have total := sum_filter_add_sum_filter_not univ P f
  rw [sum_subtype _ yes,sum_subtype _ no] at total
  rw [sum_add_distrib,Fintype.sum_equiv M.partner (fun a => f (M.partner a).val) (fun a => f a.val)
    (fun _ => rfl)]
  exact total

theorem account (M : Matching r d) :
    (JointWeakDeleteIndex.all p q).card + 2*(credit M univ).card =
      (JointWeakDeleteIndex.all (reduced p q i j).1 (reduced p q i j).2).card + 1 +
        2*(debit M univ).card := by
  have total := sum M (fun _ => 1)
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at total
  simp only [sum_const,card_univ,smul_eq_mul,Fintype.card_unit,mul_one] at total
  let f (e : Ends p q i j) : ℕ := if initial e then 1 else 0
  have all : ∑ x, f x = (JointWeakDeleteIndex.all p q).card := by
    rw [Fintype.sum_sum_type]
    simp [f,initial,old]
  have eq (a : Plus p q i j) :
      f a.val + f (M.partner a).val +
        (if ¬initial a.val ∧ ¬initial (M.partner a).val then 1 else 0) =
      1 + (if initial a.val ∧ initial (M.partner a).val then 1 else 0) := by
    unfold f
    split_ifs <;> first | rfl | omega | tauto
  have rel := sum_congr (s₁ := univ) rfl (fun a _ => eq a)
  rw [sum_add_distrib,sum M,all,sum_boole,sum_add_distrib,sum_boole,sum_const,card_univ,
    smul_eq_mul,mul_one] at rel
  simp only [Nat.cast_id] at rel
  unfold credit debit
  unfold old finalRoots at total
  rw [Fintype.card_coe,Fintype.card_coe,show (1:ℕ)+1 = 2 by decide] at total
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleInventory
