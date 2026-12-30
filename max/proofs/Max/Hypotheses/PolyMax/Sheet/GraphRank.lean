import Max.Hypotheses.PolyMax.Sheet.GraphRank.Obstruction
import Max.Hypotheses.PolyMax.Sheet.Relative.Graph
import Max.Hypotheses.PolyMax.Bidegree.Divided.Basic

/-! # Limits of interpolation on the positive distance graph

A family of positive lifted samples satisfies the norm and all the ratio
rows. The sample points are distinct in physical space as well. They
need not solve the three force equations. The rank obstruction therefore
concerns the geometry of the cover alone.

The same sample works for every real softening parameter, including zero.
For example take m=512, h=128 and use `short_512`. For any fixed fraction
below a half, `short_eventually` supplies the obstruction for all
sufficiently large m.
-/

namespace Max.Hypotheses.PolyMax.Sheet.GraphRank

open Bidegree

set_option autoImplicit false
noncomputable section

/-- For any array of m+1 sites there are 2^(m−1) distinct positive lifts
obstructing interpolation whenever the rank inequality is strict. Their
physical coordinates can all be taken on the positive diagonal ray. -/
theorem Short.positive {m h : ℕ} (short : Short m h)
    (p : Fin (m+1) → Space) (j : Fin (m+1)) :
    ∃ x : Fin (2^(m-1)) → Space, Function.Injective x ∧
      (∀ k i, x k ≠ p i) ∧
      ∀ t : ℝ, let z := fun k => Relative.lift p j t (fun _ => true) (x k)
        Function.Injective z ∧
        (∀ k i, 0 < coord i (z k)) ∧
        (∀ (q : Fin (m+1) → ℝ) k,
          Relative.system p q j t (z k) (.inl none) = 0 ∧
          ∀ i, Relative.system p q j t (z k) (.inr i) = 0) ∧
        ¬ Interpolates z (m+7,h) := by
  let I := Fin (2^(m-1))
  let r (k : I) : ℝ := (∑ i, |p i 0|) + 1 + k.val
  let x (k : I) : Space := WithLp.toLp 2 (fun _ => r k)
  have pos (k : I) : 0 < r k := add_pos_of_pos_of_nonneg
    (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_lt_one)
    (Nat.cast_nonneg _)
  have inj : Function.Injective x := by
    intro k l eq
    have e : r k = r l := congrArg (fun y : Space => y 0) eq
    exact Fin.ext (Nat.cast_injective (R := ℝ) (add_left_cancel e))
  have off (k : I) (i) : x k ≠ p i := by
    have top : p i 0 ≤ ∑ a, |p a 0| := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun a => |p a 0|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    intro eq
    have bad : r k = p i 0 := congrArg (fun y : Space => y 0) eq
    unfold r at bad
    linarith [Nat.cast_nonneg (α := ℝ) k.val]
  refine ⟨x,inj,off,fun t => ?_⟩
  let s : Signs (m+1) := fun _ => true
  have safe (k : I) (i) : 0 < Soft.square p t (x k) i :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (dist_ne_zero.mpr (off k i))) (sq_nonneg _)
  have size : 2^m ≤ 2 * Fintype.card I := by
    rw [show Fintype.card I = 2^(m-1) from Fintype.card_fin _,mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨?_,?_,?_,short.fails size j (fun _ => s) safe⟩
  · intro k l eq
    apply inj
    ext i
    exact congrArg (fun w : Relative.Point j => w.1 (some i)) eq
  · intro k i
    rcases i with (_|a)|a
    · change 0 < ‖x k‖^2
      apply sq_pos_of_ne_zero
      apply norm_ne_zero_iff.mpr
      intro eq
      exact (pos k).ne' (congrArg (fun y : Space => y 0) eq)
    · exact pos k
    change 0 < polarity true * Real.sqrt (Soft.square p t (x k) j) /
      Real.sqrt (Soft.square p t (x k) a.val)
    rw [show polarity true = 1 by simp [polarity],one_mul]
    exact div_pos (Real.sqrt_pos.mpr (safe _ _)) (Real.sqrt_pos.mpr (safe _ _))
  intro q k
  refine ⟨Relative.graph_norm _ _ _ _ _ _,fun i => ?_⟩
  rw [Relative.system_ratio,Relative.D_lift,Relative.D_lift,sub_eq_zero,mul_comm]
  exact ratio p j t s (x k) (safe k) i

end
end Max.Hypotheses.PolyMax.Sheet.GraphRank
