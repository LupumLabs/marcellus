import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Max.Hypotheses.NonSos.NewtonPolytopeHalving
import Max.Hypotheses.Sonc.IntegerAmgmBenchmarks

/-!
# All-Degree Motzkin Non-SOS Obstruction

Proves via `NewtonPolytopeHalving` that the Motzkin sextic
`M(x, y) = x^4 y^2 + x^2 y^4 + 1 - 3 x^2 y^2` is not a sum of squares of any
finite list of bivariate real polynomials of any degree (paired with the
denominator-free integer AM-GM proof `IntegerAmgmBenchmarks.motzkin_nonneg_amgm`).
-/

namespace Max.Hypotheses.NonSos.MotzkinAllDegreeObstruction

open Max.Hypotheses.NonSos.NewtonPolytopeHalving

set_option autoImplicit false

/-- Motzkin polynomial in `MvPolynomial (Fin 2) ℝ`: `x^4 y^2 + x^2 y^4 + 1 - 3 x^2 y^2`. -/
noncomputable def motzkinMv : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.monomial (exp2 4 2) 1 +
  MvPolynomial.monomial (exp2 2 4) 1 +
  MvPolynomial.monomial (exp2 0 0) 1 +
  MvPolynomial.monomial (exp2 2 2) (-3)

lemma motzkinMv_eval (x y : ℝ) :
    MvPolynomial.eval ![x, y] motzkinMv =
      Max.Hypotheses.Sonc.IntegerAmgmBenchmarks.motzkin x y := by
  unfold motzkinMv Max.Hypotheses.Sonc.IntegerAmgmBenchmarks.motzkin
  simp only [map_add, eval_monomial_exp2]
  ring

private lemma motzkinMv_support_subset {β : Fin 2 →₀ ℕ} (hβ : β ∈ motzkinMv.support) :
    β = exp2 4 2 ∨ β = exp2 2 4 ∨ β = exp2 0 0 ∨ β = exp2 2 2 := by
  by_contra h
  push Not at h
  rcases h with ⟨h1, h2, h3, h4⟩
  have hc : MvPolynomial.coeff β motzkinMv = 0 := by
    unfold motzkinMv
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial,
      if_neg (Ne.symm h1), if_neg (Ne.symm h2), if_neg (Ne.symm h3), if_neg (Ne.symm h4)]
    ring
  exact MvPolynomial.mem_support_iff.mp hβ hc

/-- **All-Degree Motzkin Non-SOS Theorem:**
`motzkinMv` is NOT a sum of squares of any finite list of bivariate real polynomials
of any degree (paired with our denominator-free integer AM-GM proof `motzkin_nonneg_amgm`). -/
theorem motzkin_not_sos (ps : List (MvPolynomial (Fin 2) ℝ)) :
    mvSos ps ≠ motzkinMv := by
  intro heq
  have hhalf : ∀ (w : Fin 2 → ℤ) (M : ℤ),
      (expWeight w (exp2 4 2) ≤ M ∧ expWeight w (exp2 2 4) ≤ M ∧
       expWeight w (exp2 0 0) ≤ M ∧ expWeight w (exp2 2 2) ≤ M) →
      ∀ p ∈ ps, ∀ α ∈ p.support, 2 * expWeight w α ≤ M := by
    intro w M ⟨h1, h2, h3, h4⟩
    refine newton_polytope_sos_half w M fun β hβ => ?_
    rw [heq] at hβ
    rcases motzkinMv_support_subset hβ with rfl | rfl | rfl | rfl <;> assumption
  have hdeg : ∀ p ∈ ps, ∀ α ∈ p.support,
      α 0 + α 1 ≤ 3 ∧ α 0 ≤ 2 ∧ α 1 ≤ 2 ∧
      2 * (α 0 : ℤ) - (α 1 : ℤ) ≤ 3 ∧ 2 * (α 1 : ℤ) - (α 0 : ℤ) ≤ 3 := by
    intro p hp α hα
    have hsum := hhalf ![1, 1] 6 (by simp [expWeight, Fin.sum_univ_two]) p hp α hα
    have hx := hhalf ![1, 0] 4 (by simp [expWeight, Fin.sum_univ_two]) p hp α hα
    have hy := hhalf ![0, 1] 4 (by simp [expWeight, Fin.sum_univ_two]) p hp α hα
    have h2x := hhalf ![2, -1] 6 (by simp [expWeight, Fin.sum_univ_two]) p hp α hα
    have h2y := hhalf ![-1, 2] 6 (by simp [expWeight, Fin.sum_univ_two]) p hp α hα
    simp only [expWeight, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hsum hx hy h2x h2y
    omega
  -- Step 1: kill `(1, 0)` using `coeff (2, 0) motzkinMv = 0`.
  have hkill10 : ∀ p ∈ ps, MvPolynomial.coeff (exp2 1 0) p = 0 := by
    have huniq : ∀ p ∈ ps, ∀ α β : Fin 2 →₀ ℕ,
        α ∈ p.support → β ∈ p.support → α + β = exp2 2 0 →
        α = exp2 1 0 ∧ β = exp2 1 0 := by
      intro p hp α β hα hβ hsum
      have ha := hdeg p hp α hα
      have hb := hdeg p hp β hβ
      have h0 : α 0 + β 0 = 2 := by
        simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 0
      have h1 : α 1 + β 1 = 0 := by
        simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 1
      exact ⟨exp2_ext (by omega) (by omega), exp2_ext (by omega) (by omega)⟩
    have hc := mvSos_coeff_unique_diag ps (exp2 2 0) (exp2 1 0) (exp2_ext rfl rfl) huniq
    have hzero : MvPolynomial.coeff (exp2 2 0) motzkinMv = 0 := by
      unfold motzkinMv
      have hne1 : exp2 4 2 ≠ exp2 2 0 := fun h => by
        have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      have hne2 : exp2 2 4 ≠ exp2 2 0 := fun h => by
        have := congrFun (congrArg DFunLike.coe h) 1; simp at this
      have hne3 : exp2 0 0 ≠ exp2 2 0 := fun h => by
        have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      have hne4 : exp2 2 2 ≠ exp2 2 0 := fun h => by
        have := congrFun (congrArg DFunLike.coe h) 1; simp at this
      simp [MvPolynomial.coeff_monomial, hne1, hne2, hne3, hne4]
    rw [heq, hzero] at hc
    have hmap :
        (ps.map (fun p => (MvPolynomial.coeff (exp2 1 0) p) ^ 2)) =
        ((ps.map (fun p => MvPolynomial.coeff (exp2 1 0) p)).map (fun x => x ^ 2)) := by
      simp [List.map_map]
    rw [hmap] at hc
    intro p hp
    exact (list_sum_sq_eq_zero_iff _).mp hc.symm _ (List.mem_map_of_mem hp)
  -- Step 2: kill `(0, 1)` using `coeff (0, 2) motzkinMv = 0`.
  have hkill01 : ∀ p ∈ ps, MvPolynomial.coeff (exp2 0 1) p = 0 := by
    have huniq : ∀ p ∈ ps, ∀ α β : Fin 2 →₀ ℕ,
        α ∈ p.support → β ∈ p.support → α + β = exp2 0 2 →
        α = exp2 0 1 ∧ β = exp2 0 1 := by
      intro p hp α β hα hβ hsum
      have ha := hdeg p hp α hα
      have hb := hdeg p hp β hβ
      have h0 : α 0 + β 0 = 0 := by
        simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 0
      have h1 : α 1 + β 1 = 2 := by
        simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 1
      exact ⟨exp2_ext (by omega) (by omega), exp2_ext (by omega) (by omega)⟩
    have hc := mvSos_coeff_unique_diag ps (exp2 0 2) (exp2 0 1) (exp2_ext rfl rfl) huniq
    have hzero : MvPolynomial.coeff (exp2 0 2) motzkinMv = 0 := by
      unfold motzkinMv
      have hne1 : exp2 4 2 ≠ exp2 0 2 := fun h => by
        have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      have hne2 : exp2 2 4 ≠ exp2 0 2 := fun h => by
        have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      have hne3 : exp2 0 0 ≠ exp2 0 2 := fun h => by
        have := congrFun (congrArg DFunLike.coe h) 1; simp at this
      have hne4 : exp2 2 2 ≠ exp2 0 2 := fun h => by
        have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      simp [MvPolynomial.coeff_monomial, hne1, hne2, hne3, hne4]
    rw [heq, hzero] at hc
    have hmap :
        (ps.map (fun p => (MvPolynomial.coeff (exp2 0 1) p) ^ 2)) =
        ((ps.map (fun p => MvPolynomial.coeff (exp2 0 1) p)).map (fun x => x ^ 2)) := by
      simp [List.map_map]
    rw [hmap] at hc
    intro p hp
    exact (list_sum_sq_eq_zero_iff _).mp hc.symm _ (List.mem_map_of_mem hp)
  -- Step 3: `coeff (2, 2) motzkinMv = -3`, yet the only surviving pair summing to `(2, 2)` is `(1, 1) + (1, 1)`.
  have huniq22 : ∀ p ∈ ps, ∀ α β : Fin 2 →₀ ℕ,
      α ∈ p.support → β ∈ p.support → α + β = exp2 2 2 →
      α = exp2 1 1 ∧ β = exp2 1 1 := by
    intro p hp α β hα hβ hsum
    have ha := hdeg p hp α hα
    have hb := hdeg p hp β hβ
    have h0 : α 0 + β 0 = 2 := by
      simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 0
    have h1 : α 1 + β 1 = 2 := by
      simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 1
    have hα_ne10 : ¬ (α 0 = 1 ∧ α 1 = 0) := by
      rintro ⟨h0', h1'⟩
      have : α = exp2 1 0 := exp2_ext h0' h1'
      rw [this] at hα
      exact MvPolynomial.mem_support_iff.mp hα (hkill10 p hp)
    have hα_ne01 : ¬ (α 0 = 0 ∧ α 1 = 1) := by
      rintro ⟨h0', h1'⟩
      have : α = exp2 0 1 := exp2_ext h0' h1'
      rw [this] at hα
      exact MvPolynomial.mem_support_iff.mp hα (hkill01 p hp)
    have hβ_ne10 : ¬ (β 0 = 1 ∧ β 1 = 0) := by
      rintro ⟨h0', h1'⟩
      have : β = exp2 1 0 := exp2_ext h0' h1'
      rw [this] at hβ
      exact MvPolynomial.mem_support_iff.mp hβ (hkill10 p hp)
    have hβ_ne01 : ¬ (β 0 = 0 ∧ β 1 = 1) := by
      rintro ⟨h0', h1'⟩
      have : β = exp2 0 1 := exp2_ext h0' h1'
      rw [this] at hβ
      exact MvPolynomial.mem_support_iff.mp hβ (hkill01 p hp)
    exact ⟨exp2_ext (by omega) (by omega), exp2_ext (by omega) (by omega)⟩
  have hc22 := mvSos_coeff_unique_diag ps (exp2 2 2) (exp2 1 1) (exp2_ext rfl rfl) huniq22
  have hm22 : MvPolynomial.coeff (exp2 2 2) motzkinMv = -3 := by
    unfold motzkinMv
    have hne1 : exp2 4 2 ≠ exp2 2 2 := fun h => by
      have := congrFun (congrArg DFunLike.coe h) 0; simp at this
    have hne2 : exp2 2 4 ≠ exp2 2 2 := fun h => by
      have := congrFun (congrArg DFunLike.coe h) 1; simp at this
    have hne3 : exp2 0 0 ≠ exp2 2 2 := fun h => by
      have := congrFun (congrArg DFunLike.coe h) 0; simp at this
    simp [MvPolynomial.coeff_monomial, hne1, hne2, hne3]
  rw [heq, hm22] at hc22
  have hnn : 0 ≤ (ps.map (fun p => (MvPolynomial.coeff (exp2 1 1) p) ^ 2)).sum := by
    have hmap :
        (ps.map (fun p => (MvPolynomial.coeff (exp2 1 1) p) ^ 2)) =
        ((ps.map (fun p => MvPolynomial.coeff (exp2 1 1) p)).map (fun x => x ^ 2)) := by
      simp [List.map_map]
    rw [hmap]
    exact list_sum_sq_nonneg _
  linarith

end Max.Hypotheses.NonSos.MotzkinAllDegreeObstruction
