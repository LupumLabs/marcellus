import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceCost

/-! # Simultaneous spatial populations from constant to fifth-power precision

At precision M n^a use a threshold of four times n^(52−9a).
The budget per transfer is O_M(n^55) for the six tests together.
The input family can itself be the survivors of any earlier tests.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceTests

open JointWeakDeleteGeneric JointWeakDeleteTips JointMixedMinority JointMixedRegions
  JointSlicePhysical JointSliceCost
open scoped Classical
set_option autoImplicit false
noncomputable section

def bits (M n a : ℕ) := M*n^a
def quota (n a : ℕ) := 4*n^(52-9*a)

variable {n M : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {T : Finset Space} {F : Finset Block}

def Pass (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (M : ℕ)
    (F : Finset Block) (C : Block) :=
  ∀ a ≤ 5, Dense p q i j (bits M n a) (quota n a) F C

def remove (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (M : ℕ)
    (F : Finset Block) :=
  F.filter fun C => ¬ Pass p q i j M F C

theorem quota_pos (n a : ℕ) [NeZero n] : 0 < quota n a :=
  Nat.mul_pos (by decide) (pow_pos (NeZero.pos n) _)

theorem scale (K M : ℕ) {a : ℕ} (ha : a ≤ 5) :
    K*n^3*(bits M n a + 1)^9*quota n a ≤ 4*K*(M+1)^9*n^55 := by
  have le : bits M n a + 1 ≤ (M+1)*n^a := by
    rw [bits,add_mul,one_mul]
    exact Nat.add_le_add_left (pow_pos (NeZero.pos n) _) _
  calc
    _ ≤ K*n^3*((M+1)*n^a)^9*quota n a := by gcongr
    _ = 4*K*(M+1)^9*(n^3*(n^a)^9*n^(52-9*a)) := by unfold quota; ring
    _ = _ := by rw [← pow_mul,← pow_add,← pow_add,show 3+a*9+(52-9*a)=55 by omega]

theorem cost (M : ℕ) :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
      {T : Finset Space} {F : Finset Block},
      Ready p q → Directed q i j → F ⊆ mixed p q i j T →
      (remove p q i j M F).card ≤ K*n^55 := by
  obtain ⟨K,h⟩ := JointSliceCost.cost
  refine ⟨6*(4*K*(M+1)^9),?_⟩
  intro n _ p q i j T F r d sub
  let U a := failing p q i j (bits M n a) (quota n a) F
  have cover : remove p q i j M F ⊆ (Finset.range 6).biUnion U := by
    intro C hc
    obtain ⟨inF,bad⟩ := Finset.mem_filter.mp hc
    unfold Pass at bad
    push Not at bad
    obtain ⟨a,ha,no⟩ := bad
    exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_range.mpr (by omega),Finset.mem_filter.mpr ⟨inF,no⟩⟩
  refine (Finset.card_le_card cover).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum (g := fun _ => 4*K*(M+1)^9*n^55) ?_).trans ?_
  · intro a ha
    exact (h r d sub _ _ (quota_pos n a)).trans
      (scale K M (Nat.le_of_lt_succ (Finset.mem_range.mp ha)))
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul,mul_assoc 6]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceTests
