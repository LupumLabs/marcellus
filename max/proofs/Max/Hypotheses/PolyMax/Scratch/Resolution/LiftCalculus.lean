import Max.Hypotheses.PolyMax.Scratch.Resolution.LiftRadical

/-! # Costs of scalar and matrix formulas on the radical graph

The six products in a spatial determinant are evaluated using ordinary
matrix multiplication in the order displayed. The matrices need only
share an eigenvector at the observation. They need not commute.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.LiftCalculus

open Height HeightBasic LiftRadical MvPolynomial Finset

set_option autoImplicit false
noncomputable section

variable {n d e b c : ℕ} {p : Fin n → Space} {f g : Features n}

theorem add {ι : Type} {P Q : Poly ι} (h : Budget P d b) (k : Budget Q e c) :
    Budget (P + Q) (max d e) (max b c + 1) := by
  refine ⟨(totalDegree_add ..).trans (max_le (h.degree.trans (le_max_left ..))
    (k.degree.trans (le_max_right ..))), (weight_add_le ..).trans ?_⟩
  rw [pow_succ, mul_two]
  exact Nat.add_le_add (h.bits.trans (Nat.pow_le_pow_right (by decide) (le_max_left ..)))
    (k.bits.trans (Nat.pow_le_pow_right (by decide) (le_max_right ..)))

theorem product {I ι : Type} (S : Finset I) {P : I → Poly ι}
    (h : ∀ i, Budget (P i) d b) :
    Budget (∏ i ∈ S, P i) (S.card * d) (b * S.card) := by
  refine ⟨(totalDegree_finsetProd ..).trans ?_, (weight_prod_le ..).trans ?_⟩
  · simpa using sum_le_sum (s := S) fun i _ => (h i).degree
  rw [pow_mul]
  simpa using prod_le_prod' (s := S) fun i _ => (h i).bits

theorem plus (h : Model p f d b) (k : Model p g e c) :
    Model p (fun x r => f x r + g x r) (max d e) (max b c + 1) := by
  obtain ⟨A, ca, a⟩ := h
  obtain ⟨B, cb, l⟩ := k
  refine ⟨A+B, fun s u => add (ca s u) (cb s u), ?_⟩
  intro x r hr s
  simp only [Matrix.add_apply, value_add, add_mul, sum_add_distrib, a x r hr, l x r hr]

theorem minus (h : Model p f d b) (k : Model p g e c) :
    Model p (fun x r => f x r - g x r) (max d e) (max b c + 1) := by
  obtain ⟨A, ca, a⟩ := h
  obtain ⟨B, cb, l⟩ := k
  refine ⟨A-B, fun s u => (ca s u).sub (cb s u), ?_⟩
  intro x r hr s
  simp only [Matrix.sub_apply, value_sub, sub_mul, sum_sub_distrib, a x r hr, l x r hr]

theorem square (h : Model p f d b) : Model p (fun x r => f x r ^ 2) (2*d) (n+2*b) := by
  simp only [sq, two_mul]
  exact h.mul h

theorem det {A : Space → (Fin n → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ i j, Model p (fun x r => A x r i j) d b) :
    Model p (fun x r => (A x r).det) (3*d) (2*n+3*b+5) := by
  have term (i j k : Fin 3) :=
    ((h 0 i).mul (h 1 j)).mul (h 2 k)
  have cost := minus (plus (plus
    (minus (minus (term 0 1 2) (term 0 2 1)) (term 1 0 2))
    (term 1 2 0)) (term 2 0 1)) (term 2 1 0)
  simp only [Matrix.det_fin_three]
  exact cost.weaken (by omega) (by omega)

theorem make {P : Poly (Fin 3)} (h : Budget P d b) (eq : ∀ x : Space, ∀ r,
    Radial p x r → value P x = f x r) : Model p f d b := (scalar h).congr eq

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.LiftCalculus
