import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightBasic
import Max.Hypotheses.PolyMax.Scratch.Resolution.LiftInteger

/-! # Uniform costs of the lifted Maxwell equations

For n labels with integer coordinates and strengths of absolute value
at most 2^h, h ≥ n and h > 0, the augmented square system and its extra
output have total degree at most 24 and coefficient weight at most 2^(128h).
There is no distance or separation restriction.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightData

open MvPolynomial Height Lift LiftInteger HeightBasic

set_option autoImplicit false
noncomputable section

variable {n h : ℕ} {a : Fin n → Fin 3 → ℤ} {q : Fin n → ℤ}

structure Data (a : Fin n → Fin 3 → ℤ) (q : Fin n → ℤ) (h : ℕ) : Prop where
  positive : 0 < h
  count : n ≤ h
  coord : ∀ i j, (a i j).natAbs ≤ 2 ^ h
  charge : ∀ i, (q i).natAbs ≤ 2 ^ h

theorem labels (H : Data a q h) : n ≤ 2 ^ h :=
  H.count.trans Nat.lt_two_pow_self.le

theorem delta_cost (H : Data a q h) (i : Fin n) (j : Fin 3) :
    Budget (delta a i j) 1 (h + 1) := by
  exact ((variable_cost _).sub (constant (H.coord i j))).weaken (by decide) (by omega)

theorem distance (i : Fin n) : Budget (invDist i) 1 0 := variable_cost _

theorem scale_cost (H : Data a q h) : Budget (scale q) 3 (2 * h) := by
  have term (i : Fin n) : Budget (C |q i| * invDist i ^ 3) 3 h := by
    have sz : |q i|.natAbs ≤ 2 ^ h := by
      rw [← Int.natCast_natAbs, Int.natAbs_natCast]
      exact H.charge i
    exact ((constant sz).mul ((distance i).pow 3)).weaken (by decide) (by omega)
  exact (HeightBasic.sum (labels H) term).weaken le_rfl (by omega)

theorem residual_cost (H : Data a q h) (j : Index n) :
    Budget (residual a q j) 4 (4 * h + 5) := by
  rcases j with j | i
  · have term (i : Fin n) :=
      ((constant (H.charge i)).mul ((distance i).pow 3)).mul (delta_cost H i j)
    exact (HeightBasic.sum (labels H) term).weaken (by decide) (by omega)
  have sq := HeightBasic.sum (by decide : 3 ≤ 2 ^ 2) fun k => (delta_cost H i k).pow 2
  exact ((((distance i).pow 2).mul sq).sub unit_cost).weaken (by decide) (by omega)

theorem spatial_cost (H : Data a q h) (j k : Fin 3) :
    Budget (spatial a q j k) 7 (4 * h + 5) := by
  have term (i : Fin n) := (constant (H.charge i)).mul
    ((((distance i).pow 3).mul (binary j k)).sub
      ((((constant (by decide : (3 : ℤ).natAbs ≤ 2 ^ 2)).mul ((distance i).pow 5)).mul
        (delta_cost H i k)).mul (delta_cost H i j)))
  exact (HeightBasic.sum (labels H) term).weaken (by decide) (by omega)

theorem cost (H : Data a q h) (o : Option (Slot n)) :
    Budget (system a q o) 24 (128 * h) := by
  have pos := H.positive
  rcases o with _ | j
  · have det := HeightBasic.determinant (spatial_cost H)
    exact (((variable_cost none).pow 3).mul det).weaken (by decide) (by omega)
  rcases j with _ | j
  · exact (((variable_cost none).mul (scale_cost H)).sub unit_cost).weaken (by decide)
      (by omega)
  exact (residual_cost H j).weaken (by decide) (by omega)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightData
