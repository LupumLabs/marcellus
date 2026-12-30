import Max.Hypotheses.PolyMax.Height.Dependence.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-! # A small integer relation between more columns than rows

Send a finite box of nonnegative vectors through the integer matrix.
All images lie in a smaller box by cardinality. Subtract two preimages
of the same point. The bounds use the sum of absolute coefficients, so
the constants here are deliberately loose.
-/

namespace Max.Hypotheses.PolyMax.Height

open Finset

set_option autoImplicit false

private theorem capacity {u v R B : ℕ} (pos : 0 < R)
    (cols : u ≤ 2*R) (rows : v ≤ R) (more : v < u) :
    let h := (B+5)*R^2
    let L := 2^h
    (2 * (u * (L * 2^(B*R))) + 1)^v < L^u := by
  intro h L
  have cap : 2 * (u * (L * 2^(B*R))) + 1 ≤ 2^(h+(B+4)*R) := by
    have one : 1 ≤ L * 2^(B*R) :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    calc
      _ ≤ (2*u+1) * (L * 2^(B*R)) := by rw [add_mul,one_mul,mul_assoc]; omega
      _ ≤ 2^(4*R) * (L * 2^(B*R)) := by
        apply Nat.mul_le_mul_right
        have : 4*R < 2^(4*R) := Nat.lt_two_pow_self
        omega
      _ = _ := by
        rw [add_mul,pow_add,pow_add 2 (B*R)]
        exact (mul_comm _ _).trans (mul_assoc _ _ _)
  have cost : (B+4)*R*v < h := by
    calc
      _ ≤ (B+4)*R*R := Nat.mul_le_mul_left _ rows
      _ = (B+4)*R^2 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos pos)
  refine (Nat.pow_le_pow_left cap v).trans_lt ?_
  unfold L
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  rw [add_mul]
  exact (Nat.add_lt_add_left cost _).trans_le ((Nat.mul_succ h v).symm.le.trans
    (Nat.mul_le_mul_left _ more))

/-- A pigeonhole form of the integer kernel estimate, uniform in the
shape of the matrix. The indices `ι` are the columns. -/
theorem bounded_kernel {ι κ : Type*} [Fintype ι] [Fintype κ] {R B : ℕ}
    (A : ι → κ → ℤ) (pos : 0 < R) (cols : Fintype.card ι ≤ 2*R)
    (rows : Fintype.card κ ≤ R) (more : Fintype.card κ < Fintype.card ι)
    (bound : ∀ i j, (A i j).natAbs ≤ 2^(B*R)) :
    ∃ c : ι → ℤ, (∃ i, c i ≠ 0) ∧ (∀ i, (c i).natAbs ≤ 2^((B+5)*R^2)) ∧
      ∀ j, ∑ i, c i * A i j = 0 := by
  classical
  let L := 2^((B+5)*R^2)
  let M := Fintype.card ι * (L * 2^(B*R))
  let row (x : ι → Fin L) (j : κ) := ∑ i, ((x i).val : ℤ) * A i j
  have size (x j) : (row x j).natAbs ≤ M := by
    refine (Int.natAbs_sum_le _ _).trans ?_
    have h (i : ι) : (((x i).val : ℤ) * A i j).natAbs ≤ L * 2^(B*R) := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (x i).isLt.le (bound i j)
    simpa only [M,card_univ,smul_eq_mul] using
      sum_le_card_nsmul univ _ _ (fun i _ => h i)
  let enc (x : ι → Fin L) (j : κ) : Fin (2*M+1) :=
    ⟨(row x j + M).toNat,by have := size x j; omega⟩
  have not_inj : ¬Function.Injective enc := by
    intro inj
    have le := Fintype.card_le_of_injective enc inj
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at le
    exact (capacity (B := B) pos cols rows more).not_ge le
  obtain ⟨x,y,eq,ne⟩ := Function.not_injective_iff.mp not_inj
  refine ⟨fun i => ((x i).val : ℤ) - (y i).val,?_,?_,?_⟩
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    exact ⟨i,sub_ne_zero.mpr (fun h => hi (Fin.ext (Int.ofNat_inj.mp h)))⟩
  · intro i
    change (((x i).val : ℤ) - (y i).val).natAbs ≤ L
    have := (x i).isLt
    have := (y i).isLt
    omega
  · intro j
    simp only [sub_mul,sum_sub_distrib]
    have same : (row x j + M).toNat = (row y j + M).toNat :=
      congrArg Fin.val (congrFun eq j)
    have := size x j
    have := size y j
    change row x j - row y j = 0
    omega

end Max.Hypotheses.PolyMax.Height
