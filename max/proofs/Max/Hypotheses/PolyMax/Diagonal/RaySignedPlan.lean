import Max.Hypotheses.PolyMax.Diagonal.RaySeries

/-! # Transporting signed charges along arbitrary finite pairs

Adding the plan to q moves T.strength j from the right endpoint to
the left endpoint. The residual q retains each pair's net charge.
Labels may be shared by any number of pairs, with arbitrary signs.
-/

namespace Max.Hypotheses.PolyMax.Diagonal.RaySignedPlan

open Electrostatics Finset
set_option autoImplicit false
noncomputable section

structure Plan (n h : ℕ) where
  left : Fin h → Fin n
  right : Fin h → Fin n
  strength : Fin h → ℝ

variable {n h : ℕ} {p : Fin n → Space} {x : Space}

def add (q : Fin n → ℝ) (T : Plan n h) (i : Fin n) :=
  q i + ∑ j, ((if i = T.left j then T.strength j else 0) -
    if i = T.right j then T.strength j else 0)

def moment (p : Fin n → Space) (T : Plan n h) :=
  ∑ j, |T.strength j| * dist (p (T.left j)) (p (T.right j))

def toll (p : Fin n → Space) (T : Plan n h) (x : Space) :=
  ∑ j, |T.strength j| * dist (p (T.left j)) (p (T.right j)) /
    min (dist x (p (T.left j))) (dist x (p (T.right j))) ^ 3

theorem net (q : Fin n → ℝ) (T : Plan n h) : ∑ i, add q T i = ∑ i, q i := by
  simp only [add,sum_add_distrib]
  rw [sum_comm]
  simp [sum_sub_distrib]

theorem linear (q : Fin n → ℝ) (T : Plan n h) (v : Fin n → Space) :
    ∑ i, add q T i • v i - ∑ i, q i • v i =
      ∑ j, T.strength j • (v (T.left j) - v (T.right j)) := by
  simp only [add,add_smul,sum_smul,sum_add_distrib,add_sub_cancel_left]
  rw [sum_comm]
  simp [sub_smul,ite_smul,sum_sub_distrib,smul_sub]

end
end Max.Hypotheses.PolyMax.Diagonal.RaySignedPlan
