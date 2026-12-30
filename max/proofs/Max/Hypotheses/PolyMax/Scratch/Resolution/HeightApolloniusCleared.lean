import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusAtom

/-! # One multiplier for the entire sample

Each physical label uses the same chosen representatives at all rows.
The product of their bilateral denominators clears the original signed
secant matrix. The resulting entry cost is four per representative,
regardless of the number of physical labels in each group.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCleared

open Diagonal.Secant HeightApolloniusSpace HeightApolloniusCost
open HeightApolloniusFactor HeightApolloniusAtom Finset

set_option autoImplicit false
noncomputable section

variable {I J T : Type*} {r : I → Space} {x : J → Space} {p : T → Space}

structure Covers (r : I → Space) (x : J → Space) (p : T → Space) : Prop where
  positive : ∀ i z, 0 < dist (x z) (r i)
  group : ∀ a, ∃ i : I, ∃ c : ℝ, 0 < c ∧ ∀ z, dist (x z) (p a) = c*dist (x z) (r i)

variable [Fintype I]

def denom (r : I → Space) (x : J → Space) (z w : J) :=
  ∏ i, factor (dist (x z) (r i)) (dist (x w) (r i))

theorem safe (h : Covers r x p) (z w : J) : 0 < denom r x z w :=
  prod_pos fun i _ => positive (h.positive i z) (h.positive i w)

theorem pay (i : I) (w : J) {f : J → ℝ}
    (h : Cost r x 4 (fun z => factor (dist (x z) (r i)) (dist (x w) (r i)) * f z)) :
    Cost r x (Fintype.card I * 4) (fun z => denom r x z w * f z) := by
  classical
  let S := univ.erase i
  have rest := product (p := r) (x := x) (d := 4)
    (F := fun j z => factor (dist (x z) (r j)) (dist (x w) (r j))) S
    (fun j _ => base j _)
  have card : S.card+1 = Fintype.card I :=
    (card_erase_add_one (mem_univ i)).trans card_univ
  have v := times rest h
  rw [← Nat.succ_mul,Nat.succ_eq_add_one,card] at v
  refine change v fun z => ?_
  rw [denom,← prod_erase_mul _ _ (mem_univ i),mul_assoc]

variable [Fintype T]

theorem column (h : Covers r x p) (q : T → ℝ) (w : J) (v : Space) (j : Fin 3) :
    Cost r x (Fintype.card I * 4) (fun z => denom r x z w * B p q (x z) (x w) v j) := by
  let F (a : T) (z : J) :=
    q a * (denom r x z w * atom (x z-p a) (x w-p a) v j)
  have u (a : T) : Cost r x (Fintype.card I * 4) (F a) := by
    obtain ⟨i,c,pos,same⟩ := h.group a
    exact scale _ (pay i w (f := fun z => atom (x z-p a) (x w-p a) v j)
      (clear (h.positive i) pos same w v j))
  refine change (total univ (F := F) fun a _ => u a) fun z => ?_
  rw [B,_root_.sum_apply,WithLp.ofLp_sum,Finset.sum_apply,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [smul_apply,PiLp.smul_apply,smul_eq_mul]
  exact mul_left_comm ..

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCleared
