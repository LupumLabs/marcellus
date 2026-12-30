import Max.Hypotheses.PolyMax.Scratch.SignSpread.EventError

/-! # A signed determinant estimate without an inverse matrix

Each of the six products changes in at most three places. The cost
is a fixed multiple of the relative input error at the determinant
scale, valid also at a rank-deficient matrix.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.EventDet

open EventModel EventTrial

set_option autoImplicit false
noncomputable section

variable {L E a b c d e f : ℝ}

private theorem triple (ha : |a| ≤ L) (hb : |b| ≤ L) (he : |e| ≤ L) (hf : |f| ≤ L)
    (hu : |a-d| ≤ E) (hv : |b-e| ≤ E) (hw : |c-f| ≤ E) :
    |a*b*c-d*e*f| ≤ 3 * E * L^2 := by
  have pos := (abs_nonneg _).trans ha
  have nn := (abs_nonneg _).trans hu
  rw [show a*b*c-d*e*f = a*b*(c-f) + a*(b-e)*f + (a-d)*e*f by ring]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  simp only [abs_mul]
  calc
    _ ≤ L*L*E + L*E*L + E*L*L := by gcongr
    _ = _ := by ring

theorem lipschitz (A B : Mat) (ha : ∀ u v, |A u v| ≤ L) (hb : ∀ u v, |B u v| ≤ L)
    (err : ∀ u v, |A u v - B u v| ≤ E) :
    |A.det - B.det| ≤ 18*E*L^2 := by
  have b (u v w : Axis) := abs_le.mp
    (triple (ha 0 u) (ha 1 v) (hb 1 v) (hb 2 w) (err 0 u) (err 1 v) (err 2 w))
  rw [Matrix.det_fin_three,Matrix.det_fin_three,abs_le]
  constructor <;> linarith only [b 0 1 2,b 0 2 1,b 1 0 2,b 1 2 0,b 2 0 1,b 2 1 0]

variable {n : ℕ} {p : Fin n → Space} {x : Space} {w : Fin n → ℝ} {η : ℝ}

theorem physical (q : Fin n → ℝ) (i : Fin n) (off : ∀ j, x ≠ p j)
    (live : q i ≠ 0) (near : Near p x w η) (small : η ≤ 1) :
    |(matrix p q i x w).det - (matrix p q i x (exactInput p x)).det| ≤
      36864 * η * (dist x (p i)^6 * mass p q i x (exactInput p x)^3) := by
  let M := 8 * dist x (p i)^2 * mass p q i x (exactInput p x)
  have pos : 0 ≤ M := by
    unfold M
    have := positive p q i x off live
    positivity
  have base (u v) : |matrix p q i x (exactInput p x) u v| ≤ M :=
    EventError.baseline q i p x u v
  have err (u v) : |matrix p q i x w u v - matrix p q i x (exactInput p x) u v| ≤ η*M := by
    rw [show η*M = η * (8 * dist x (p i)^2) * mass p q i x (exactInput p x) by
      unfold M; ring]
    exact EventError.jac q i off near u v
  have approx (u v) : |matrix p q i x w u v| ≤ 2*M := by
    have h := (abs_sub_abs_le_abs_sub _ _).trans (err u v)
    linarith only [h,base u v,mul_le_mul_of_nonneg_right small pos]
  refine (lipschitz _ _ approx (fun u v => (base u v).trans (by linarith)) err).trans_eq ?_
  unfold M
  ring

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.EventDet
