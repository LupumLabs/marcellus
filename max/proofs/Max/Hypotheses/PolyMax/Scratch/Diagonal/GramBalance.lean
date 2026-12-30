import Max.Hypotheses.PolyMax.Scratch.Diagonal.GramLimit

/-! # Exact sign balance in the collision limit

Flipping any nonpivot label reverses the nonzero diagonal of the
limiting Gram matrix. It pairs the signs irrespective of all other
charges, including zero charges. There must be at least two sites.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.GramBalance

open Finset Signs Collision PairBlocks GramLimit
set_option autoImplicit false
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {p : I → Space} {q : I → ℝ}
  {j k : I}

theorem live (inj : Function.Injective p) (active : q j ≠ 0) (s : Finset I) :
    diag p q j s ≠ 0 := by
  have h : rest p j s s ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun i hi => ?_
    rw [← two_mul]
    exact mul_ne_zero (by norm_num) (side_live inj (mem_erase.mp hi).1 s)
  exact mul_ne_zero (mul_ne_zero h (pow_ne_zero _ active)) (by norm_num)

omit [Fintype I] in
theorem twice (k : I) (s : Finset I) : PairBlocks.flip k (PairBlocks.flip k s) = s := by
  by_cases h : k ∈ s
  · simp [PairBlocks.flip,h,insert_erase h]
  simp [PairBlocks.flip,h,erase_insert h]

omit [Fintype I] in
def swap (k : I) : Finset I ≃ Finset I :=
  ⟨PairBlocks.flip k,PairBlocks.flip k,twice k,twice k⟩

theorem reverse (p : I → Space) (q : I → ℝ) (ne : k ≠ j) (s : Finset I) :
    diag p q j (swap k s) = -diag p q j s := by
  have hk : k ∈ univ.erase j := mem_erase.mpr ⟨ne,mem_univ k⟩
  have neg : sign (swap k s) k = -sign s k := by
    change sign (PairBlocks.flip k s) k = _
    by_cases e : k ∈ s <;> simp [sign,PairBlocks.flip,e]
  have same' : ∏ i ∈ (univ.erase j).erase k, (side p j i (swap k s) + side p j i (swap k s)) =
      ∏ i ∈ (univ.erase j).erase k, (side p j i s + side p j i s) := by
    refine prod_congr rfl fun i hi => ?_
    have e : sign (swap k s) i = sign s i := (sign_eq _ _ _).mpr (same s (mem_erase.mp hi).1)
    rw [side,side,e]
  unfold GramLimit.diag rest
  rw [← mul_prod_erase _ _ hk,← mul_prod_erase _ (fun i => side p j i s + side p j i s) hk,
    same']
  have e : side p j k (swap k s) = -side p j k s := by rw [side,side,neg,neg_mul]
  rw [e]
  ring

abbrev Face (p : I → Space) (q : I → ℝ) (j : I) (w : ℝ) :=
  {s : Finset I // 0 < w * diag p q j s}

theorem half (inj : Function.Injective p) (active : q j ≠ 0)
    (many : 1 < Fintype.card I) {w : ℝ} (hw : w ≠ 0) :
    Fintype.card (Face p q j w) = 2^(Fintype.card I - 1) := by
  obtain ⟨k,ne⟩ := Fintype.exists_ne_of_one_lt_card many j
  let P (s : Finset I) := 0 < w * diag p q j s
  have eq : ∀ s, P s ↔ ¬P (swap k s) := by
    intro s
    have nz := mul_ne_zero hw (live inj active s)
    unfold P
    rw [reverse p q ne,mul_neg]
    constructor <;> intro h <;> rcases lt_or_gt_of_ne nz with a|a <;> linarith
  have balance := Fintype.card_congr (Equiv.subtypeEquiv (p := P) (q := fun s => ¬P s)
    (swap k) eq)
  rw [Fintype.card_subtype_compl,Fintype.card_finset] at balance
  have h : 2^Fintype.card I = 2^(Fintype.card I - 1)*2 := by
    rw [← pow_succ,Nat.sub_add_cancel many.le]
  change Fintype.card {s // P s} = _
  rw [h] at balance
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.GramBalance
