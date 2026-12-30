import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightRadial
import Max.Hypotheses.PolyMax.Scratch.Resolution.FloorProject

/-! # Four outputs on the common radical graph

Three outputs are the field. The fourth uses the square of the spatial
determinant divided by the cube of the sum of squared scalar weights,
with a bounded affine projection. Squaring the scalar weights removes
their signs, so every output refers to a single polynomial system for
all signings of a fixed integer array.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.LiftCleared

open Height HeightBasic HeightRadial LiftRadical MvPolynomial Finset

set_option autoImplicit false
noncomputable section

abbrev Axis (n : ℕ) := Fin 3 ⊕ Fin n

variable {n h b : ℕ} (a : Fin n → Fin 3 → ℤ) (q : Fin n → ℤ) (c : Axis n → ℕ)

def fieldTerm (j : Fin 3) (i : Fin n) :=
  C (q i) * rest a i * D a i * delta a i j

def derivTerm (j k : Fin 3) (i : Fin n) :=
  C (q i) * rest a i * (D a i * (if j = k then 1 else 0) - C 3 * delta a i k * delta a i j)

def linear (P : Fin n → Poly (Fin 3)) : Features n :=
  fun x r => ∑ i, value (P i) x * r i

def matrix (x : Space) (r : Fin n → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun j k => linear (derivTerm a q j k) x r

def vector (x : Space) (r : Fin n → ℝ) : Axis n → ℝ := Sum.elim x.ofLp r

def factor (x : Space) (r : Fin n → ℝ) := FloorProject.affine c (vector x r)

def top (o : Option (Fin 3)) : Features n :=
  o.elim (fun x r => (matrix a q x r).det ^ 2 * factor c x r)
    fun j => linear (fieldTerm a q j)

def bottom (o : Option (Fin 3)) : Poly (Fin 3) :=
  o.elim (denominator a q) fun _ => W a

def degree (n : ℕ) := 36*n+26

def bits (n h b : ℕ) := 6*core n h + 64*h + b + 80

variable {a q c}

theorem combine (H : HeightData.Data a q h) {d : ℕ} {P : Fin n → Poly (Fin 3)}
    (cost : ∀ i, Budget (P i) d b) :
    Model (LiftInteger.sites a) (linear P) (d+2) (h+(n+(b+(2*h+4)))) := by
  apply total (F := fun i x r => value (P i) x * r i)
  · rw [Fintype.card_fin]
    exact HeightData.labels H
  exact fun i => (scalar (cost i)).mul (radical H i)

theorem field_cost (H : HeightData.Data a q h) (j : Fin 3) :
    Model (LiftInteger.sites a) (linear (fieldTerm a q j)) (6*n+5) (core n h+8*h+9) := by
  have count := H.count
  have cost (i : Fin n) := (((constant (H.charge i)).mul (remaining H i)).mul
    (square H i)).mul (offset H i j)
  exact (combine H cost).weaken (by omega) (by omega)

theorem deriv_cost (H : HeightData.Data a q h) (j k : Fin 3) :
    Model (LiftInteger.sites a) (fun x r => matrix a q x r j k) (6*n+4) (core n h+7*h+9) := by
  have count := H.count
  have cost (i : Fin n) := ((constant (H.charge i)).mul (remaining H i)).mul
    (((square H i).mul (binary j k)).sub
      (((constant (by decide : (3:ℤ).natAbs ≤ 2^2)).mul (offset H i k)).mul (offset H i j)))
  exact (combine H cost).weaken (by omega) (by omega)

theorem component (H : HeightData.Data a q h) (j : Axis n) :
    Model (LiftInteger.sites a) (fun x r => vector x r j) 2 (2*h+4) := by
  cases j with
  | inl k =>
    refine LiftCalculus.make ((variable_cost k).weaken (by decide) (by omega)) ?_
    intro x r _
    rw [value_X]
    rfl
  | inr i => exact radical H i

theorem projection (H : HeightData.Data a q h) (small : ∀ j, c j ≤ 2^b) :
    Model (LiftInteger.sites a) (factor c) 2 (b+4*h+7) := by
  have term (j : Axis n) :
      Model (LiftInteger.sites a) (fun x r => (c j : ℝ) * vector x r j) 2
        (n+(b+(2*h+4))) := by
    have size : (c j : ℤ).natAbs ≤ 2^b := by simpa using small j
    refine ((scalar (constant size)).mul (component H j)).congr ?_
    intro x r _
    rw [value_C, Int.cast_natCast]
  have count : Fintype.card (Axis n) ≤ 2^(h+2) := by
    have := HeightData.labels H
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, pow_add]
    have := Nat.two_pow_pos h
    omega
  have one : Model (LiftInteger.sites a) (fun _ _ => 1) 0 0 :=
    LiftCalculus.make unit_cost (fun _ _ _ => value_one _)
  have num := H.count
  exact (LiftCalculus.plus one (total count term)).weaken (by decide) (by omega)

theorem top_cost (H : HeightData.Data a q h) (small : ∀ j, c j ≤ 2^b)
    (o : Option (Fin 3)) :
    Model (LiftInteger.sites a) (top a q c o) (degree n) (bits n h b) := by
  have num := H.count
  unfold bits degree
  cases o with
  | none =>
    have det := LiftCalculus.det (A := matrix a q) (deriv_cost H)
    exact ((LiftCalculus.square det).mul (projection H small)).weaken (by omega) (by omega)
  | some j => exact (field_cost H j).weaken (by omega) (by omega)

theorem bottom_cost (H : HeightData.Data a q h) (b : ℕ) (o : Option (Fin 3)) :
    Budget (bottom a q o) (degree n) (bits n h b) := by
  unfold bits degree
  cases o with
  | none => exact (HeightRadial.bottom H).weaken (by omega) (by omega)
  | some j => exact (portion H univ).weaken (by omega) (by omega)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.LiftCleared
