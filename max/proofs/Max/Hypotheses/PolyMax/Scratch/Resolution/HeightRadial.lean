import Max.Hypotheses.PolyMax.Scratch.Resolution.LiftCalculus
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightData

/-! # Integer denominators in the three spatial variables

Dᵢ is the squared distance. Multiplying by W = ∏ Dᵢ³ clears the field,
the spatial derivative and the unsigned moment ∑ qᵢ²/Dᵢ³ simultaneously.
The radius factor in the projected observable includes all signed
distances squared. It suppresses large values near remote sites.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightRadial

open Height HeightBasic LiftInteger LiftRadical MvPolynomial Finset

set_option autoImplicit false
noncomputable section

variable {n h : ℕ} (a : Fin n → Fin 3 → ℤ) (q : Fin n → ℤ)

def delta (i : Fin n) (j : Fin 3) : Poly (Fin 3) := X j - C (a i j)

def D (i : Fin n) : Poly (Fin 3) := ∑ j, delta a i j ^ 2

def W : Poly (Fin 3) := ∏ i, D a i ^ 3

def rest (i : Fin n) : Poly (Fin 3) := ∏ k ∈ univ.erase i, D a k ^ 3

def moment : Poly (Fin 3) := ∑ i, C (q i) ^ 2 * rest a i

def radius : Poly (Fin 3) := (1 + ∑ j : Fin 3, X j ^ 2) + ∑ i, D a i

def denominator : Poly (Fin 3) := radius a * W a ^ 3 * moment a q ^ 3

def core (n h : ℕ) := (6*h+12)*n

theorem distance (i : Fin n) (x : Space) : value (D a i) x = ‖x - sites a i‖^2 := by
  simp only [D, delta, value_sum, value_pow, value_sub, value_C, value_X]
  simp [sites, latticeSite,
    EuclideanSpace.norm_sq_eq]

theorem divide (i : Fin n) : W a = D a i ^ 3 * rest a i :=
  (mul_prod_erase _ _ (mem_univ i)).symm

variable {a q}

theorem offset (H : HeightData.Data a q h) (i : Fin n) (j : Fin 3) :
    Budget (delta a i j) 1 (h+1) :=
  ((variable_cost _).sub (constant (H.coord i j))).weaken (by decide) (by omega)

theorem square (H : HeightData.Data a q h) (i : Fin n) :
    Budget (D a i) 2 (2*h+4) :=
  (HeightBasic.sum (by decide : 3 ≤ 2^2) fun j => (offset H i j).pow 2).weaken
    (by decide) (by omega)

theorem radical (H : HeightData.Data a q h) (i : Fin n) :
    Model (sites a) (fun _ r => r i) 2 (2*h+4) :=
  generator i (square H i) (distance a i)

theorem portion (H : HeightData.Data a q h) (S : Finset (Fin n)) :
    Budget (∏ i ∈ S, D a i ^ 3) (6*n) (core n h) := by
  have le := card_le_univ S
  rw [Fintype.card_fin] at le
  refine (LiftCalculus.product S fun i => (square H i).pow 3).weaken (by omega) ?_
  rw [core, show (2*h+4)*3 = 6*h+12 by ring]
  exact Nat.mul_le_mul_left _ le

theorem remaining (H : HeightData.Data a q h) (i : Fin n) :
    Budget (rest a i) (6*n) (core n h) := portion H _

theorem energy (H : HeightData.Data a q h) :
    Budget (moment a q) (6*n) (3*h+core n h) := by
  have term (i : Fin n) := ((constant (H.charge i)).pow 2).mul (remaining H i)
  exact (HeightBasic.sum (HeightData.labels H) term).weaken (by omega) (by omega)

theorem radial_cost (H : HeightData.Data a q h) : Budget (radius a) 2 (3*h+5) := by
  have pos := H.positive
  have sp : Budget (∑ j : Fin 3, (X j : Poly (Fin 3))^2) 2 2 :=
    HeightBasic.sum (by decide : 3 ≤ 2^2) fun j => (variable_cost j).pow 2
  exact (LiftCalculus.add (LiftCalculus.add unit_cost sp)
    (HeightBasic.sum (HeightData.labels H) (square H))).weaken (by decide) (by omega)

theorem bottom (H : HeightData.Data a q h) :
    Budget (denominator a q) (36*n+2) (6*core n h+12*h+5) := by
  have w : Budget (W a) (6*n) (core n h) := portion H _
  exact (((radial_cost H).mul (w.pow 3)).mul ((energy H).pow 3)).weaken
    (by omega) (by omega)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightRadial
