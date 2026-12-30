import Max.Hypotheses.PolyMax.Scratch.Resolution.FloorEigen
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightBasic
import Max.Hypotheses.PolyMax.Scratch.Resolution.LiftInteger

/-! # Squarefree monomials in signed distances

The common eigenvector has one coordinate per subset of sites. The entry
at S is the product of the signed distances at S. A radial generator
toggles one index and contributes its squared distance only when that
index was already present. All matrix entries are integer polynomials in
the three spatial coordinates, independent of which signs are used.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.LiftRadical

open Height HeightBasic Finset MvPolynomial

set_option autoImplicit false
noncomputable section

abbrev Features (n : ℕ) := Space → (Fin n → ℝ) → ℝ
abbrev Block (n : ℕ) := Matrix (Finset (Fin n)) (Finset (Fin n)) (Poly (Fin 3))

variable {n d e b c : ℕ} {p : Fin n → Space} {f g : Features n}

def Radial (p : Fin n → Space) (x : Space) (r : Fin n → ℝ) :=
  ∀ i, r i ^ 2 = ‖x - p i‖ ^ 2

def basis (r : Fin n → ℝ) (s : Finset (Fin n)) := ∏ i ∈ s, r i

def Model (p : Fin n → Space) (f : Features n) (d b : ℕ) :=
  ∃ A : Block n, (∀ s u, Budget (A s u) d b) ∧
    ∀ (x : Space) (r : Fin n → ℝ), Radial p x r → ∀ s,
      ∑ u, value (A s u) x * basis r u = f x r * basis r s

theorem Model.weaken (h : Model p f d b) (de : d ≤ e) (bc : b ≤ c) : Model p f e c := by
  obtain ⟨A, cost, eq⟩ := h
  exact ⟨A, fun s u => (cost s u).weaken de bc, eq⟩

theorem Model.congr (h : Model p f d b) (eq : ∀ x r, Radial p x r → f x r = g x r) :
    Model p g d b := by
  obtain ⟨A, cost, apply⟩ := h
  exact ⟨A, cost, fun x r hr s => (apply x r hr s).trans (by rw [eq x r hr])⟩

theorem zeroCost {ι : Type} : Budget (0 : Poly ι) d b := ⟨by simp, by simp⟩

theorem scalar {P : Poly (Fin 3)} (cost : Budget P d b) :
    Model p (fun x _ => value P x) d b := by
  refine ⟨Matrix.diagonal (fun _ => P), ?_, ?_⟩
  · intro s u
    rw [Matrix.diagonal_apply]
    split
    · exact cost
    exact zeroCost
  intro x r _ s
  rw [sum_eq_single s]
  · rw [Matrix.diagonal_apply_eq]
  · intro u _ h
    rw [Matrix.diagonal_apply, if_neg h.symm, value_zero, zero_mul]
  simp

def toggle (i : Fin n) (s : Finset (Fin n)) :=
  if i ∈ s then s.erase i else insert i s

theorem generator (i : Fin n) {P : Poly (Fin 3)} (cost : Budget P d b)
    (val : ∀ x : Space, value P x = ‖x - p i‖ ^ 2) :
    Model p (fun _ r => r i) d b := by
  refine ⟨Matrix.of fun s u => if u = toggle i s then (if i ∈ s then P else 1) else 0,
    ?_, ?_⟩
  · intro s u
    rw [Matrix.of_apply]
    split
    · split
      · exact cost
      exact unit_cost.weaken (Nat.zero_le _) (Nat.zero_le _)
    exact zeroCost
  intro x r hr s
  rw [sum_eq_single (toggle i s)]
  · rw [Matrix.of_apply, if_pos rfl]
    by_cases h : i ∈ s
    · rw [if_pos h, val, ← hr i, toggle, if_pos h, basis, basis,
        ← mul_prod_erase _ _ h, sq, mul_assoc]
    rw [if_neg h, value_one, one_mul, toggle, if_neg h, basis, prod_insert h]
    rfl
  · intro u _ ne
    rw [Matrix.of_apply, if_neg ne, value_zero, zero_mul]
  simp

theorem total {I : Type} [Fintype I] {F : I → Features n} {k : ℕ}
    (count : Fintype.card I ≤ 2^k) (h : ∀ i, Model p (F i) d b) :
    Model p (fun x r => ∑ i, F i x r) d (k+b) := by
  choose A cost apply using h
  refine ⟨∑ i, A i, ?_, ?_⟩
  · intro s u
    rw [Matrix.sum_apply]
    refine ⟨totalDegree_finsetSum_le fun i _ => (cost i s u).degree,
      (weight_sum_le ..).trans ?_⟩
    have bound := sum_le_sum (s := univ) fun i _ => (cost i s u).bits
    rw [sum_const, card_univ, smul_eq_mul] at bound
    rw [pow_add]
    exact bound.trans (Nat.mul_le_mul_right _ count)
  intro x r hr s
  simp only [Matrix.sum_apply, value_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => apply i x r hr s

theorem Model.mul (h : Model p f d b) (l : Model p g e c) :
    Model p (fun x r => f x r * g x r) (d+e) (n+(b+c)) := by
  obtain ⟨A, ca, ha⟩ := h
  obtain ⟨B, cb, hb⟩ := l
  refine ⟨A*B, ?_, ?_⟩
  · intro s u
    rw [Matrix.mul_apply]
    have entry (t) := (ca s t).mul (cb t u)
    refine ⟨totalDegree_finsetSum_le fun i _ => (entry i).degree, (weight_sum_le ..).trans ?_⟩
    have bound := sum_le_sum (s := univ) fun i _ => (entry i).bits
    rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, smul_eq_mul] at bound
    rw [pow_add]
    exact bound
  intro x r hr s
  simp only [Matrix.mul_apply, value_sum, value_mul, sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ t, value (A s t) x * (g x r * basis r t) := by
      refine sum_congr rfl fun t _ => ?_
      rw [← hb x r hr t, mul_sum]
      exact sum_congr rfl fun u _ => mul_assoc ..
    _ = _ := by
      simp_rw [mul_left_comm (value (A s _) x) (g x r)]
      rw [← mul_sum, ha x r hr]
      ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.LiftRadical
