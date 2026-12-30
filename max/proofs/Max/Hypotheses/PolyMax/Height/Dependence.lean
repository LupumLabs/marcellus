import Max.Hypotheses.PolyMax.Height.Dependence.Eliminate

/-! # Effective algebraic dependence

For an integer polynomial map with more outputs than inputs, construct
one nonzero relation by a finite-dimensional count. Equal dimensions
also suffice on the zero set of one nonzero equation. In this case the
map may be rational and a different positive integral power of each
output may be supplied.
-/

namespace Max.Hypotheses.PolyMax.Height

open MvPolynomial Finset Dependence

set_option autoImplicit false
noncomputable section

variable {σ τ : Type} [Fintype σ] [Fintype τ] {d B a : ℕ}

/-- An effective relation among more polynomials than variables. -/
theorem dependence (P : τ → Poly σ) (lt : Fintype.card σ < Fintype.card τ)
    (deg : ∀ j, (P j).totalDegree ≤ d) (size : ∀ j, weight (P j) ≤ 2^B) :
    ∃ Q : Poly τ, Q ≠ 0 ∧ Q.totalDegree ≤ radius (Fintype.card τ) d ∧
      weight Q ≤ 2^((B+8) * radius (Fintype.card τ) d ^ 2) ∧
      ∀ x : σ → ℝ, value Q (fun j => value (P j) x) = 0 := by
  obtain ⟨Q,nz,degree,small,zero⟩ := eliminate (a := 1) P (fun _ => 1) (fun _ => 1)
    (fun _ => Nat.zero_lt_one) (fun _ => le_rfl) (Nat.zero_lt_of_lt lt) lt.le
    deg (fun _ => by simp) size (fun _ => by rw [weight_one]; exact Nat.one_le_pow _ _ (by decide))
    (fun _ : Empty => 0) (fun _ ⟨i,_⟩ => i.elim) (fun i => i.elim) (fun i => i.elim)
    (by simp) (by simpa using more lt d)
  refine ⟨Q,nz,by simpa using degree,small,fun x => ?_⟩
  exact zero x _ (fun i => i.elim) (by simp) (by simp)

/-- Eliminate a single nonzero incidence equation. The values of the
output powers are specified by cross multiplication, avoiding any choice
of real roots. -/
theorem dependence_power (P R : τ → Poly σ) (H : Poly σ) (s : τ → ℕ)
    (pos : ∀ j, 0 < s j) (le : ∀ j, s j ≤ a)
    (hm : 0 < Fintype.card τ) (dim : Fintype.card σ = Fintype.card τ)
    (dp : ∀ j, (P j).totalDegree ≤ d) (dr : ∀ j, (R j).totalDegree ≤ d)
    (sp : ∀ j, weight (P j) ≤ 2^B) (sr : ∀ j, weight (R j) ≤ 2^B)
    (ne : H ≠ 0) (dh : H.totalDegree ≤ d) (sh : weight H ≤ 2^B) :
    ∃ Q : Poly τ, Q ≠ 0 ∧ Q.totalDegree ≤ a * radius (Fintype.card τ) d ∧
      weight Q ≤ 2^((B+8) * radius (Fintype.card τ) d ^ 2) ∧
      ∀ (x : σ → ℝ) (y : τ → ℝ), value H x = 0 → (∀ j, value (R j) x ≠ 0) →
        (∀ j, value (P j) x = value (R j) x * y j ^ s j) → value Q y = 0 := by
  classical
  let m := Fintype.card τ
  let J := Box σ (width m d - d)
  let A := fun e : J => monomial (index e) (1 : ℤ) * H
  have free (c : J → ℤ) (active : ∃ i, c i ≠ 0) : ∑ i, C (c i) * A i ≠ 0 := by
    simp only [A,← mul_assoc,C_mul_monomial,mul_one,← sum_mul]
    exact mul_ne_zero (independent index_injective c active) ne
  have fits (i : J) (j) : (A i).degreeOf j < width m d := by
    apply (degreeOf_mul_le j _ _).trans_lt
    apply lt_of_le_of_lt (Nat.add_le_add_left ((degreeOf_le_totalDegree H j).trans dh) _)
    exact Nat.lt_sub_iff_add_lt.mp (shift_degree i j)
  have small (i : J) : weight (A i) ≤ 2^B := by
    exact (weight_mul_le _ _).trans (by simpa using sh)
  have count : Fintype.card J ≤ radius m d := by
    rw [card_box]
    exact (Nat.pow_le_pow_left (Nat.sub_le _ _) _).trans (rows_le dim.le d)
  have enough : width m d ^ Fintype.card σ < edge m d ^ m + Fintype.card J := by
    rw [card_box,dim]
    exact more_mod hm d
  obtain ⟨Q,nz,degree,size,zero⟩ := eliminate P R s pos le hm dim.le dp dr sp sr
    A free fits small count enough
  exact ⟨Q,nz,degree,size,fun x y hx => zero x y (by simp [A,hx])⟩

/-- The rational-map form of the single-equation bound. -/
theorem dependence_mod (P R : τ → Poly σ) (H : Poly σ)
    (hm : 0 < Fintype.card τ) (dim : Fintype.card σ = Fintype.card τ)
    (dp : ∀ j, (P j).totalDegree ≤ d) (dr : ∀ j, (R j).totalDegree ≤ d)
    (sp : ∀ j, weight (P j) ≤ 2^B) (sr : ∀ j, weight (R j) ≤ 2^B)
    (ne : H ≠ 0) (dh : H.totalDegree ≤ d) (sh : weight H ≤ 2^B) :
    ∃ Q : Poly τ, Q ≠ 0 ∧ Q.totalDegree ≤ radius (Fintype.card τ) d ∧
      weight Q ≤ 2^((B+8) * radius (Fintype.card τ) d ^ 2) ∧
      ∀ x : σ → ℝ, value H x = 0 → (∀ j, value (R j) x ≠ 0) →
        value Q (fun j => value (P j) x / value (R j) x) = 0 := by
  obtain ⟨Q,nz,degree,size,zero⟩ := dependence_power (a := 1) P R H (fun _ => 1)
    (fun _ => Nat.zero_lt_one) (fun _ => le_rfl) hm dim dp dr sp sr ne dh sh
  refine ⟨Q,nz,by simpa using degree,size,fun x hx den => zero x _ hx den fun j => ?_⟩
  rw [pow_one,mul_div_cancel₀ _ (den j)]

end
end Max.Hypotheses.PolyMax.Height
