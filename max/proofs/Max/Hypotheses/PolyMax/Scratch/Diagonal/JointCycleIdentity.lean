import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleCircuit

/-! # The signed cut before forgetting the two roots at a join

Allow a separate real test value on each root. On the returned part
of the physical pairing the answer is the sum of differences across
the concrete joins. A test constant on each cell loses exactly this
term. Keep omitted starts distinct from edges omitted by packing.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleJoin.Book

open Electrostatics Index JointWeakDeleteGeneric JointWeakDeleteTips
open JointCycleEnds JointCyclePairing JointCycleFlux JointCycleComponent JointCycleCover Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {m L : ℕ} [NeZero m] {p : Fin (m+1) → Space} {q : Fin (m+1) → ℝ}
  {i j : Fin (m+1)} {r : Ready p q} {d : Directed q i j}
  (B : Book r d L)

def discarded := (univ : Finset (Plus p q i j)) \ B.edges

def losses (w : Ends p q i j → ℝ) :=
  ∑ a ∈ B.discarded, (w a.val - w (B.pairing.partner a).val)

def jumps (w : Ends p q i j → ℝ) := ∑ a : B.Slot, (w (B.outgoing a) - w (B.incoming a))

theorem reindex (w : Ends p q i j → ℝ) :
    ∑ e, w e * orientation (sign e) = B.losses w + B.jumps w := by
  rw [JointCycleFlux.split B.pairing,← sum_sdiff (subset_univ B.edges)]
  congr 1
  rw [← sum_coe_sort B.edges, jumps, sum_sub_distrib, sum_sub_distrib]
  exact congrArg (fun z => z - ∑ a : B.Slot, w (B.incoming a))
    (Fintype.sum_equiv B.succ (fun x => w (B.outgoing x))
      (fun x => w (B.origin x)) (fun _ => rfl)).symm

theorem cut (T : Finset Space) (w : Ends p q i j → ℝ) :
    (∑ x : old p q with x.val ∈ T, w (.inl x) * orientation (fderiv ℝ (field p q) x.val).det) +
    (∑ x : old p q with x.val ∉ T, w (.inl x) * orientation (fderiv ℝ (field p q) x.val).det) -
    (∑ y : finalRoots p q i j, w (.inr (.inl y)) *
      orientation (fderiv ℝ (field (reduced p q i j).1 (reduced p q i j).2) y.val).det) +
    w (.inr (.inr ())) * orientation (q i) = B.losses w + B.jumps w := by
  rw [← B.reindex,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_unique (ι := Unit)]
  rw [sum_filter_add_sum_filter_not]
  simp only [sign,reversed,mul_neg,sum_neg_distrib,sub_eq_add_neg,add_assoc]

theorem cell_test (w : Vertex → ℝ) : B.jumps (w ∘ label L) = 0 := by
  apply sum_eq_zero
  intro a _
  simp only [Function.comp_apply,(B.meet a).2.2,sub_self]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleJoin.Book
