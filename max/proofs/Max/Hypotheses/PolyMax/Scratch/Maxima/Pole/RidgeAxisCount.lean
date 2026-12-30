import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisOpposite

/-! # The global bound for equal marks and bisected positive sites

All unmarked sites lie on the perpendicular bisector in the plane. Their
strengths are arbitrary and positive. The two marked strengths agree. There
are no extra geometric hypotheses on the maxima.

`RidgeAxis.budget` proves S2 directly in this class. The scalar opposite-side
test in `RidgeAxisOpposite` rules out simultaneous maxima on both sides.
Combining these results with the axial test and the opposite positive label
gives M ≤ m, including m = 0. Removing the symmetry hypotheses remains open.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisCount

open DefectBasic Ridge RidgeAxis Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i l : Fin n}
  {v e : Space} {b : ℝ}

/-- The perpendicular bisector configuration has at most one maximum per
positive label in total. No frame or side needs to be supplied. -/
theorem count (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (distinct : p i ≠ p l)
    (same : q l = q i) (neg : q i ≤ 0) (pos : ∀ j, j ≠ i → j ≠ l → 0 < q j)
    (sites : Bisected p i l) :
    {X | Maximum p q v b X}.encard ≤ {j | 0 < q j}.encard := by
  obtain ⟨u, hu, tangent, perp⟩ := Offplane.Twin.exists_perp v (p l - p i)
  have f : Frame p i l v u b :=
    ⟨hv, level, distinct, tangent, (real_inner_comm _ _).trans perp, hu⟩
  exact RidgeAxisGlobal.count f same neg pos sites
    (RidgeAxisOpposite.excludes f neg (same.trans_le neg) (fun j hi hl => (pos j hi hl).le) sites)

/-- The bound M ≤ m for exactly two equal negative marks and m positive sites
on their perpendicular bisector. -/
theorem bound {p : Fin (m + 2) → Space} {q : Fin (m + 2) → ℝ} {i l : Fin (m + 2)}
    (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (distinct : p i ≠ p l)
    (same : q l = q i) (neg : q i < 0) (pos : ∀ j, j ≠ i → j ≠ l → 0 < q j)
    (sites : Bisected p i l) : {X | Maximum p q v b X}.encard ≤ m := by
  have il : i ≠ l := fun he => distinct (congrArg p he)
  let J := {j | 0 < q j}
  have sub : J ⊆ ({i, l} : Set (Fin (m + 2)))ᶜ := by
    intro j hj bad
    change 0 < q j at hj
    rcases mem_insert_iff.mp bad with rfl | hj'
    · exact neg.not_gt hj
    rw [mem_singleton_iff.mp hj', same] at hj
    exact neg.not_gt hj
  refine (count hv level distinct same neg.le pos sites).trans ((encard_mono sub).trans_eq ?_)
  have h := encard_add_encard_compl ({i, l} : Set (Fin (m + 2)))
  rw [encard_pair il, encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin,
    Nat.cast_add, Nat.cast_ofNat, add_comm (m : ℕ∞) 2] at h
  exact (ENat.addLECancellable_of_ne_top (by norm_num : (2 : ℕ∞) ≠ ⊤)).inj.mp h

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisCount
