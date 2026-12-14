import Aeneas

/-! Success equations shared by the rank-one certificate checkers. -/

namespace Mhd.RankOneKypWitnessArithmetic

open Aeneas Aeneas.Std Result

set_option autoImplicit false

theorem bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {b : β}
    (h : (do let a ← m; f a) = ok b) : ∃ a, m = ok a ∧ f a = ok b := by
  cases hm : m with
  | ok a => exact ⟨a, rfl, by simpa only [hm, bind_tc_ok] using h⟩
  | fail e => simp [hm] at h
  | div => simp [hm] at h

theorem add_val {x y z : I128} (h : x + y = ok z) : z.val = x.val + y.val := by
  have hr := IScalar.add_equiv x y
  rw [h] at hr
  exact hr.2.1

theorem sub_val {x y z : I128} (h : x - y = ok z) : z.val = x.val - y.val := by
  have hr := IScalar.sub_equiv x y
  rw [h] at hr
  exact hr.2.1

theorem mul_val {x y z : I128} (h : x * y = ok z) : z.val = x.val * y.val := by
  have hr := IScalar.mul_equiv x y
  change IScalar.mul x y = ok z at h
  rw [h] at hr
  exact hr.2.2.1

theorem neg_val {x z : I128} (h : -. x = ok z) : z.val = -x.val := by
  change IScalar.tryMk .I128 (-x.val) = ok z at h
  have hr := IScalar.tryMk_eq .I128 (-x.val)
  rw [h] at hr
  exact hr.1

end Mhd.RankOneKypWitnessArithmetic
