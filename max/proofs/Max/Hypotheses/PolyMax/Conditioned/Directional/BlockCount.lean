import Max.Hypotheses.PolyMax.Conditioned.Directional.Test

/-! # A single block with root-dependent losses

A root deep inside a gap can tolerate a much larger precision loss.
The Taylor order depends on the site count and on the combined loss
per octave, rounded up.
-/

namespace Max.Hypotheses.PolyMax.Conditioned.Directional

open Electrostatics
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n g a k L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {s : Block n}
  {r : ℝ} {x y : Space}

/-- Common order after cancellation of the octave count. -/
def order (n L : ℕ) := 4*L + 132*n*257*15 + 48

/-- Number of roots allowed for one block, without any spread factor. -/
def budget (n L : ℕ) := (2*(3*order n L + 4+4))^3

private theorem bits (n : ℕ) (hk : cost n a k ≤ L*(g+1)) (hr : 0 < r) :
    (2:ℝ)^(k+132*n*a + 132*n*257*(g+14+1)+3) * r / 2^((g+1)*order n L) ≤
      size r k / 8 := by
  let z := k+132*n*a + 132*n*257*(g+14+1)+3
  have le : z + (3*k+42) + 3 ≤ (g+1)*order n L := by
    unfold cost at hk
    unfold z order
    nlinarith only [hk,Nat.zero_le (n*a),Nat.zero_le g,Nat.zero_le (n*g)]
  have cmp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) le
  rw [pow_add _ _ 3,pow_add _ _ (3*k+42)] at cmp
  unfold size
  change (2:ℝ)^z*r/2^((g+1)*order n L) ≤ _
  field_simp
  linarith only [cmp]

private theorem positive_inner {w z : Space} (small : ‖w-z‖ < ‖z‖) : 0 < ⟪z,w⟫ := by
  have a := (abs_real_inner_le_norm z (w-z)).trans_lt
    (mul_lt_mul_of_pos_left small ((norm_nonneg _).trans_lt small))
  rw [inner_sub_right,real_inner_self_eq_norm_sq,← sq] at a
  linarith [(abs_lt.mp a).1]

private theorem projection_error (h : Test p q x r a k) (gap : s.Gap p r (g+14))
    (rad : dist x s.center = r) (hk : cost n a k ≤ L*(g+1))
    (a₁ : r/2 ≤ ‖y-s.center‖) (b : ‖y-s.center‖ ≤ 2*r) :
    ‖h.inverse (field p q y) -
      h.inverse (((s.series p q).trunc (order n L)).value (y-s.center))‖ ≤ size r k/8 := by
  have hr := h.pos
  let v := ((s.series p q).trunc (order n L)).value (y-s.center)
  obtain ⟨l,hl,e⟩ := exists_dual_vector'' ℝ (h.inverse (field p q y) - h.inverse v)
  have start := h.grow l hl
  have lift : s.center + (x-s.center) = x := add_sub_cancel ..
  have approx := gap.approximate (u := x-s.center) (e := k+132*n*a)
    (b := l.comp h.inverse.toContinuousLinearMap) (q := q) (W := r)
    ((dist_eq_norm _ _).symm.trans rad) (by rw [lift]; exact start) hr.le
    (show 0 < order n L by unfold order; omega) a₁ b
  rw [add_sub_cancel] at approx
  have z := approx.trans (bits n hk hr)
  change |l (h.inverse (field p q y - v))| ≤ _ at z
  rw [map_sub,e] at z
  exact (le_abs_self _).trans z

theorem Test.outward (h : Test p q x r a k) (gap : s.Gap p r (g+14))
    (rad : dist x s.center = r) (hk : cost n a k ≤ L*(g+1))
    (lo : size r k/2 ≤ dist x y) (hi : dist x y ≤ size r k) :
    0 < ⟪y-x,h.inverse (((s.series p q).model (order n L)).value (y-s.center))⟫ := by
  have hr := h.pos
  have sm := size_small hr k
  have ydist : ‖y - s.center‖ = dist y s.center := (dist_eq_norm _ _).symm
  have a : r/2 ≤ ‖y-s.center‖ := by rw [ydist]; linarith [dist_triangle x y s.center]
  have b : ‖y-s.center‖ ≤ 2*r := by rw [ydist]; linarith [dist_triangle_left y s.center x]
  have nv := norm_pos_iff.mp ((by positivity : 0 < r/2).trans_le a)
  let v := ((s.series p q).trunc (order n L)).value (y-s.center)
  have err : ‖h.inverse (field p q y) - h.inverse v‖ ≤ size r k/8 :=
    projection_error h gap rad hk a b
  rw [Laurent.model_value _ _ nv, map_smul,real_inner_smul_right]
  refine mul_pos (by have := norm_pos_iff.mpr nv; positivity) (positive_inner ?_)
  change ‖h.inverse v - (y-x)‖ < _
  have lin := h.linear (hy := hi.trans (by linarith [size_pos hr k]))
  rw [← dist_eq_norm y x,dist_comm y x]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (h.inverse (field p q y)) _).trans_lt ?_
  rw [norm_sub_rev (h.inverse v)]
  linarith [size_pos hr k]

/-- One block may use a different gap depth and precision at every root. -/
def Block.Covers (s : Block n) (p : Fin n → Space) (q : Fin n → ℝ) (L : ℕ)
    (x : Space) : Prop :=
  ∃ r a k g, Test p q x r a k ∧ s.Gap p r (g+14) ∧ dist x s.center = r ∧ cost n a k ≤ L*(g+1)

theorem Block.count (T : Finset Space) (good : ∀ x ∈ T, s.Covers p q L x) :
    T.card ≤ budget n L := by
  choose r a k g h gap rad bits using fun x : T => good x x.property
  let R (x : T) := size (r x) (k x)
  have dis (i j : T) (y : Space) (a : dist i.val y ≤ R i) (b : dist j.val y ≤ R j) :
      i = j := by
    apply Subtype.ext
    have tri := dist_triangle_right i.val j.val y
    rcases le_total (R i) (R j) with le|le
    · apply (h j).exclusion _ (h i).regular.1.2
      change dist j.val i.val ≤ 2 * R j
      rw [dist_comm]
      linarith
    symm
    apply (h i).exclusion _ (h j).regular.1.2
    change dist i.val j.val ≤ 2 * R i
    linarith
  have ct := ((s.series p q).model (order n L)).count s.center (fun i : T => i.val) R
    (fun i => size_pos (h i).pos _) dis (fun i => (h i).inverse.toContinuousLinearMap)
    (fun i => (h i).inverse.injective)
    (fun i _ => (h i).outward (gap i) (rad i) (bits i))
  simpa only [budget,Fintype.card_coe] using ct

end
end Max.Hypotheses.PolyMax.Conditioned.Directional
