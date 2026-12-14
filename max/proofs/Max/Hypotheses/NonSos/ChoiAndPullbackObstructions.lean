import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Max.Hypotheses.NonSos.DegenerateZerosAndPullbacks
import Max.Hypotheses.NonSos.NewtonPolytopeHalving
import Max.Hypotheses.Sonc.IntegerAmgmBenchmarks

/-!
# All-Degree Choi `C_4`, Leading Jet `C_4 + u_0^4`, and `p4Poly` Non-SOS Obstructions

Proves via `NewtonPolytopeHalving` and affine jet extraction at `(√2, 0, 0, 0)`:
1. `choi4_not_sos`: Choi's 4-variable quartic `C_4(u)` is not a sum of squares
   of any degree in `ℝ[u_0, u_1, u_2, u_3]`.
2. `choi4_plus_u0_fourth_not_sos`: the leading quartic jet `C_4(u) + u_0^4` is
   not a sum of squares of any degree (via Cauchy-Schwarz).
3. `p4Poly_not_sos`: the 4-variable degree-8 benchmark `p4Poly(x, y, z, w)` is
   not a sum of squares of any degree (paired with `p4Poly_nonneg_amgm`).
-/

namespace Max.Hypotheses.NonSos.ChoiAndPullbackObstructions

open Max.Hypotheses.NonSos.NewtonPolytopeHalving

set_option autoImplicit false

/-- 4-variable Choi form `u_0^2 u_1^2 + u_1^2 u_2^2 + u_2^2 u_0^2 + u_3^4 - 4 u_0 u_1 u_2 u_3`. -/
noncomputable def choi4Mv : MvPolynomial (Fin 4) ℝ :=
  MvPolynomial.monomial (exp4 2 2 0 0) 1 +
  MvPolynomial.monomial (exp4 0 2 2 0) 1 +
  MvPolynomial.monomial (exp4 2 0 2 0) 1 +
  MvPolynomial.monomial (exp4 0 0 0 4) 1 +
  MvPolynomial.monomial (exp4 1 1 1 1) (-4)

lemma choi4Mv_eval (u : Fin 4 → ℝ) :
    MvPolynomial.eval u choi4Mv =
      Max.Hypotheses.Sonc.IntegerAmgmBenchmarks.choi4 u := by
  unfold choi4Mv Max.Hypotheses.Sonc.IntegerAmgmBenchmarks.choi4
  simp only [map_add, eval_monomial_exp4]
  ring

private lemma choi4Mv_support_subset {β : Fin 4 →₀ ℕ} (hβ : β ∈ choi4Mv.support) :
    β = exp4 2 2 0 0 ∨ β = exp4 0 2 2 0 ∨ β = exp4 2 0 2 0 ∨
      β = exp4 0 0 0 4 ∨ β = exp4 1 1 1 1 := by
  by_contra h
  push Not at h
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  have hc : MvPolynomial.coeff β choi4Mv = 0 := by
    unfold choi4Mv
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial,
      if_neg (Ne.symm h1), if_neg (Ne.symm h2), if_neg (Ne.symm h3),
      if_neg (Ne.symm h4), if_neg (Ne.symm h5)]
    ring
  exact MvPolynomial.mem_support_iff.mp hβ hc

/-- **All-Degree Choi `C_4` Non-SOS Theorem:**
`choi4Mv` is NOT a sum of squares of any finite list of 4-variable real polynomials
of any degree (paired with our denominator-free integer AM-GM proof `choi4_nonneg`). -/
theorem choi4_not_sos (ps : List (MvPolynomial (Fin 4) ℝ)) :
    mvSos ps ≠ choi4Mv := by
  intro heq
  have hhalf : ∀ (w : Fin 4 → ℤ) (M : ℤ),
      (expWeight w (exp4 2 2 0 0) ≤ M ∧ expWeight w (exp4 0 2 2 0) ≤ M ∧
       expWeight w (exp4 2 0 2 0) ≤ M ∧ expWeight w (exp4 0 0 0 4) ≤ M ∧
       expWeight w (exp4 1 1 1 1) ≤ M) →
      ∀ p ∈ ps, ∀ α ∈ p.support, 2 * expWeight w α ≤ M := by
    intro w M ⟨h1, h2, h3, h4, h5⟩
    refine newton_polytope_sos_half w M fun β hβ => ?_
    rw [heq] at hβ
    rcases choi4Mv_support_subset hβ with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hdeg : ∀ p ∈ ps, ∀ α ∈ p.support,
      α 0 + α 1 + α 2 + α 3 = 2 ∧ α 0 ≤ 1 ∧ α 1 ≤ 1 ∧ α 2 ≤ 1 := by
    intro p hp α hα
    have hhi := hhalf ![1, 1, 1, 1] 4 (by simp [expWeight, Fin.sum_univ_four]) p hp α hα
    have hlo := hhalf ![-1, -1, -1, -1] (-4) (by simp [expWeight, Fin.sum_univ_four]) p hp α hα
    have hx0 := hhalf ![1, 0, 0, 0] 2 (by simp [expWeight, Fin.sum_univ_four]) p hp α hα
    have hx1 := hhalf ![0, 1, 0, 0] 2 (by simp [expWeight, Fin.sum_univ_four]) p hp α hα
    have hx2 := hhalf ![0, 0, 1, 0] 2 (by simp [expWeight, Fin.sum_univ_four]) p hp α hα
    simp only [expWeight, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hhi hlo hx0 hx1 hx2
    omega
  -- Helper killing `(1,0,0,1)`, `(0,1,0,1)`, `(0,0,1,1)` via zero coefficients `(2,0,0,2)`, `(0,2,0,2)`, `(0,0,2,2)`.
  have hkill_u0u3 : ∀ p ∈ ps, MvPolynomial.coeff (exp4 1 0 0 1) p = 0 := by
    have huniq : ∀ p ∈ ps, ∀ α β : Fin 4 →₀ ℕ,
        α ∈ p.support → β ∈ p.support → α + β = exp4 2 0 0 2 →
        α = exp4 1 0 0 1 ∧ β = exp4 1 0 0 1 := by
      intro p hp α β hα hβ hsum
      have ha := hdeg p hp α hα
      have hb := hdeg p hp β hβ
      have h0 : α 0 + β 0 = 2 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 0
      have h1 : α 1 + β 1 = 0 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 1
      have h2 : α 2 + β 2 = 0 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 2
      have h3 : α 3 + β 3 = 2 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 3
      exact ⟨exp4_ext (by omega) (by omega) (by omega) (by omega),
             exp4_ext (by omega) (by omega) (by omega) (by omega)⟩
    have hc := mvSos_coeff_unique_diag ps (exp4 2 0 0 2) (exp4 1 0 0 1) (exp4_ext rfl rfl rfl rfl) huniq
    have hzero : MvPolynomial.coeff (exp4 2 0 0 2) choi4Mv = 0 := by
      unfold choi4Mv
      have hne1 : exp4 2 2 0 0 ≠ exp4 2 0 0 2 := fun h => by have := congrFun (congrArg DFunLike.coe h) 1; simp at this
      have hne2 : exp4 0 2 2 0 ≠ exp4 2 0 0 2 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      have hne3 : exp4 2 0 2 0 ≠ exp4 2 0 0 2 := fun h => by have := congrFun (congrArg DFunLike.coe h) 2; simp at this
      have hne4 : exp4 0 0 0 4 ≠ exp4 2 0 0 2 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      have hne5 : exp4 1 1 1 1 ≠ exp4 2 0 0 2 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      simp [MvPolynomial.coeff_monomial, hne1, hne2, hne3, hne4, hne5]
    rw [heq, hzero] at hc
    have hmap :
        (ps.map (fun p => (MvPolynomial.coeff (exp4 1 0 0 1) p) ^ 2)) =
        ((ps.map (fun p => MvPolynomial.coeff (exp4 1 0 0 1) p)).map (fun x => x ^ 2)) := by
      simp [List.map_map]
    rw [hmap] at hc
    intro p hp
    exact (list_sum_sq_eq_zero_iff _).mp hc.symm _ (List.mem_map_of_mem hp)
  have hkill_u1u3 : ∀ p ∈ ps, MvPolynomial.coeff (exp4 0 1 0 1) p = 0 := by
    have huniq : ∀ p ∈ ps, ∀ α β : Fin 4 →₀ ℕ,
        α ∈ p.support → β ∈ p.support → α + β = exp4 0 2 0 2 →
        α = exp4 0 1 0 1 ∧ β = exp4 0 1 0 1 := by
      intro p hp α β hα hβ hsum
      have ha := hdeg p hp α hα
      have hb := hdeg p hp β hβ
      have h0 : α 0 + β 0 = 0 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 0
      have h1 : α 1 + β 1 = 2 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 1
      have h2 : α 2 + β 2 = 0 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 2
      have h3 : α 3 + β 3 = 2 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 3
      exact ⟨exp4_ext (by omega) (by omega) (by omega) (by omega),
             exp4_ext (by omega) (by omega) (by omega) (by omega)⟩
    have hc := mvSos_coeff_unique_diag ps (exp4 0 2 0 2) (exp4 0 1 0 1) (exp4_ext rfl rfl rfl rfl) huniq
    have hzero : MvPolynomial.coeff (exp4 0 2 0 2) choi4Mv = 0 := by
      unfold choi4Mv
      have hne1 : exp4 2 2 0 0 ≠ exp4 0 2 0 2 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      have hne2 : exp4 0 2 2 0 ≠ exp4 0 2 0 2 := fun h => by have := congrFun (congrArg DFunLike.coe h) 2; simp at this
      have hne3 : exp4 2 0 2 0 ≠ exp4 0 2 0 2 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      have hne4 : exp4 0 0 0 4 ≠ exp4 0 2 0 2 := fun h => by have := congrFun (congrArg DFunLike.coe h) 1; simp at this
      have hne5 : exp4 1 1 1 1 ≠ exp4 0 2 0 2 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      simp [MvPolynomial.coeff_monomial, hne1, hne2, hne3, hne4, hne5]
    rw [heq, hzero] at hc
    have hmap :
        (ps.map (fun p => (MvPolynomial.coeff (exp4 0 1 0 1) p) ^ 2)) =
        ((ps.map (fun p => MvPolynomial.coeff (exp4 0 1 0 1) p)).map (fun x => x ^ 2)) := by
      simp [List.map_map]
    rw [hmap] at hc
    intro p hp
    exact (list_sum_sq_eq_zero_iff _).mp hc.symm _ (List.mem_map_of_mem hp)
  have hkill_u2u3 : ∀ p ∈ ps, MvPolynomial.coeff (exp4 0 0 1 1) p = 0 := by
    have huniq : ∀ p ∈ ps, ∀ α β : Fin 4 →₀ ℕ,
        α ∈ p.support → β ∈ p.support → α + β = exp4 0 0 2 2 →
        α = exp4 0 0 1 1 ∧ β = exp4 0 0 1 1 := by
      intro p hp α β hα hβ hsum
      have ha := hdeg p hp α hα
      have hb := hdeg p hp β hβ
      have h0 : α 0 + β 0 = 0 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 0
      have h1 : α 1 + β 1 = 0 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 1
      have h2 : α 2 + β 2 = 2 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 2
      have h3 : α 3 + β 3 = 2 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 3
      exact ⟨exp4_ext (by omega) (by omega) (by omega) (by omega),
             exp4_ext (by omega) (by omega) (by omega) (by omega)⟩
    have hc := mvSos_coeff_unique_diag ps (exp4 0 0 2 2) (exp4 0 0 1 1) (exp4_ext rfl rfl rfl rfl) huniq
    have hzero : MvPolynomial.coeff (exp4 0 0 2 2) choi4Mv = 0 := by
      unfold choi4Mv
      have hne1 : exp4 2 2 0 0 ≠ exp4 0 0 2 2 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      have hne2 : exp4 0 2 2 0 ≠ exp4 0 0 2 2 := fun h => by have := congrFun (congrArg DFunLike.coe h) 1; simp at this
      have hne3 : exp4 2 0 2 0 ≠ exp4 0 0 2 2 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      have hne4 : exp4 0 0 0 4 ≠ exp4 0 0 2 2 := fun h => by have := congrFun (congrArg DFunLike.coe h) 2; simp at this
      have hne5 : exp4 1 1 1 1 ≠ exp4 0 0 2 2 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      simp [MvPolynomial.coeff_monomial, hne1, hne2, hne3, hne4, hne5]
    rw [heq, hzero] at hc
    have hmap :
        (ps.map (fun p => (MvPolynomial.coeff (exp4 0 0 1 1) p) ^ 2)) =
        ((ps.map (fun p => MvPolynomial.coeff (exp4 0 0 1 1) p)).map (fun x => x ^ 2)) := by
      simp [List.map_map]
    rw [hmap] at hc
    intro p hp
    exact (list_sum_sq_eq_zero_iff _).mp hc.symm _ (List.mem_map_of_mem hp)
  -- Every remaining support exponent has `α 3 ≠ 1`, so NO pair can sum to `(1, 1, 1, 1)`.
  have hno1111 : ∀ p ∈ ps, ∀ α β : Fin 4 →₀ ℕ,
      α ∈ p.support → β ∈ p.support → α + β ≠ exp4 1 1 1 1 := by
    intro p hp α β hα hβ hsum
    have ha := hdeg p hp α hα
    have hb := hdeg p hp β hβ
    have h3 : α 3 + β 3 = 1 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 3
    have hne1 : ∀ γ : Fin 4 →₀ ℕ, γ ∈ p.support → γ 3 ≠ 1 := by
      intro γ hγ hγ3
      have hgd := hdeg p hp γ hγ
      have hcases : (γ 0 = 1 ∧ γ 1 = 0 ∧ γ 2 = 0) ∨ (γ 0 = 0 ∧ γ 1 = 1 ∧ γ 2 = 0) ∨
          (γ 0 = 0 ∧ γ 1 = 0 ∧ γ 2 = 1) := by omega
      rcases hcases with ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩
      · have : γ = exp4 1 0 0 1 := exp4_ext c0 c1 c2 hγ3
        rw [this] at hγ
        exact MvPolynomial.mem_support_iff.mp hγ (hkill_u0u3 p hp)
      · have : γ = exp4 0 1 0 1 := exp4_ext c0 c1 c2 hγ3
        rw [this] at hγ
        exact MvPolynomial.mem_support_iff.mp hγ (hkill_u1u3 p hp)
      · have : γ = exp4 0 0 1 1 := exp4_ext c0 c1 c2 hγ3
        rw [this] at hγ
        exact MvPolynomial.mem_support_iff.mp hγ (hkill_u2u3 p hp)
    have hα3 := hne1 α hα
    have hβ3 := hne1 β hβ
    omega
  have hc0 := coeff_mvSos_eq_zero_of_no_pair ps (exp4 1 1 1 1) hno1111
  have hm1111 : MvPolynomial.coeff (exp4 1 1 1 1) choi4Mv = -4 := by
    unfold choi4Mv
    have hne1 : exp4 2 2 0 0 ≠ exp4 1 1 1 1 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
    have hne2 : exp4 0 2 2 0 ≠ exp4 1 1 1 1 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
    have hne3 : exp4 2 0 2 0 ≠ exp4 1 1 1 1 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
    have hne4 : exp4 0 0 0 4 ≠ exp4 1 1 1 1 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
    simp [MvPolynomial.coeff_monomial, hne1, hne2, hne3, hne4]
  rw [heq, hm1111] at hc0
  norm_num at hc0

/-! ### Leading quartic jet `C_4(u) + u_0^4 ∉ SOS` and `p4Poly ∉ SOS` -/

/-- Elementary Cauchy-Schwarz inequality on lists of pairs: `(∑ a_k b_k)^2 ≤ (∑ a_k^2)(∑ b_k^2)`. -/
private lemma list_cauchy_schwarz (ps : List (MvPolynomial (Fin 4) ℝ))
    (f g : MvPolynomial (Fin 4) ℝ → ℝ) :
    ((ps.map (fun p => f p * g p)).sum) ^ 2 ≤
      (ps.map (fun p => (f p) ^ 2)).sum * (ps.map (fun p => (g p) ^ 2)).sum := by
  have hquad : ∀ t : ℝ,
      0 ≤ (ps.map (fun p => (f p) ^ 2)).sum * t ^ 2 +
          2 * (ps.map (fun p => f p * g p)).sum * t +
          (ps.map (fun p => (g p) ^ 2)).sum := by
    intro t
    have hsum :
        (ps.map (fun p => (f p * t + g p) ^ 2)).sum =
          (ps.map (fun p => (f p) ^ 2)).sum * t ^ 2 +
          2 * (ps.map (fun p => f p * g p)).sum * t +
          (ps.map (fun p => (g p) ^ 2)).sum := by
      induction ps with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        ring
    rw [← hsum]
    have hmap :
        (ps.map (fun p => (f p * t + g p) ^ 2)) =
        ((ps.map (fun p => f p * t + g p)).map (fun x => x ^ 2)) := by
      simp [List.map_map]
    rw [hmap]
    exact list_sum_sq_nonneg _
  set A := (ps.map (fun p => (f p) ^ 2)).sum
  set B := (ps.map (fun p => f p * g p)).sum
  set C := (ps.map (fun p => (g p) ^ 2)).sum
  have hA : 0 ≤ A := by
    have hmap : (ps.map (fun p => (f p) ^ 2)) = ((ps.map f).map (fun x => x ^ 2)) := by
      simp [List.map_map]
    rw [show A = (ps.map (fun p => (f p) ^ 2)).sum from rfl, hmap]
    exact list_sum_sq_nonneg _
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      have hf0 : ∀ p ∈ ps, f p = 0 := by
        have hmap : (ps.map (fun p => (f p) ^ 2)) = ((ps.map f).map (fun x => x ^ 2)) := by
          simp [List.map_map]
        rw [show A = (ps.map (fun p => (f p) ^ 2)).sum from rfl, hmap] at hA0
        intro p hp
        exact (list_sum_sq_eq_zero_iff _).mp hA0 _ (List.mem_map_of_mem hp)
      change (ps.map (fun p => f p * g p)).sum = 0
      clear hquad hA hA0 A B C
      induction ps with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, hf0 p (by simp), zero_mul, zero_add]
        exact ih (fun q hq => hf0 q (by simp [hq]))
    rw [hA0, hB0]
    norm_num
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hspec := hquad (-B / A)
    have hsimp : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by
      field_simp [hA0]
      ring
    rw [hsimp] at hspec
    have hnum : 0 ≤ A * C - B ^ 2 := by
      have := mul_nonneg hspec (le_of_lt hApos)
      rwa [div_mul_cancel₀ _ hA0] at this
    linarith

/-- Leading quartic jet of `p4Poly` at `(√2, 0, 0, 0)`: `C_4(u) + u_0^4`. -/
noncomputable def choi4PlusU0FourthMv : MvPolynomial (Fin 4) ℝ :=
  choi4Mv + MvPolynomial.monomial (exp4 4 0 0 0) 1

private lemma choi4PlusU0FourthMv_support_subset {β : Fin 4 →₀ ℕ}
    (hβ : β ∈ choi4PlusU0FourthMv.support) :
    β = exp4 2 2 0 0 ∨ β = exp4 0 2 2 0 ∨ β = exp4 2 0 2 0 ∨
      β = exp4 0 0 0 4 ∨ β = exp4 1 1 1 1 ∨ β = exp4 4 0 0 0 := by
  by_contra h
  push Not at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  have hc : MvPolynomial.coeff β choi4PlusU0FourthMv = 0 := by
    unfold choi4PlusU0FourthMv choi4Mv
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial,
      if_neg (Ne.symm h1), if_neg (Ne.symm h2), if_neg (Ne.symm h3),
      if_neg (Ne.symm h4), if_neg (Ne.symm h5), if_neg (Ne.symm h6)]
    ring
  exact MvPolynomial.mem_support_iff.mp hβ hc

/-- **All-Degree Leading-Jet Non-SOS Theorem:**
`C_4(u) + u_0^4` is NOT a sum of squares of any degree in `ℝ[u_0, u_1, u_2, u_3]`,
proved by `newton_polytope_sos_half` + Cauchy-Schwarz (`4 ≤ ∑ c_k^2 = -2 ∑ a_k b_k`
with `(∑ a_k b_k)^2 ≤ 1`, contradiction). -/
theorem choi4_plus_u0_fourth_not_sos (ps : List (MvPolynomial (Fin 4) ℝ)) :
    mvSos ps ≠ choi4PlusU0FourthMv := by
  intro heq
  have hhalf : ∀ (w : Fin 4 → ℤ) (M : ℤ),
      (expWeight w (exp4 2 2 0 0) ≤ M ∧ expWeight w (exp4 0 2 2 0) ≤ M ∧
       expWeight w (exp4 2 0 2 0) ≤ M ∧ expWeight w (exp4 0 0 0 4) ≤ M ∧
       expWeight w (exp4 1 1 1 1) ≤ M ∧ expWeight w (exp4 4 0 0 0) ≤ M) →
      ∀ p ∈ ps, ∀ α ∈ p.support, 2 * expWeight w α ≤ M := by
    intro w M ⟨h1, h2, h3, h4, h5, h6⟩
    refine newton_polytope_sos_half w M fun β hβ => ?_
    rw [heq] at hβ
    rcases choi4PlusU0FourthMv_support_subset hβ with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hdeg : ∀ p ∈ ps, ∀ α ∈ p.support,
      α 0 + α 1 + α 2 + α 3 = 2 ∧ α 1 ≤ 1 ∧ α 2 ≤ 1 := by
    intro p hp α hα
    have hhi := hhalf ![1, 1, 1, 1] 4 (by simp [expWeight, Fin.sum_univ_four]) p hp α hα
    have hlo := hhalf ![-1, -1, -1, -1] (-4) (by simp [expWeight, Fin.sum_univ_four]) p hp α hα
    have hx1 := hhalf ![0, 1, 0, 0] 2 (by simp [expWeight, Fin.sum_univ_four]) p hp α hα
    have hx2 := hhalf ![0, 0, 1, 0] 2 (by simp [expWeight, Fin.sum_univ_four]) p hp α hα
    simp only [expWeight, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hhi hlo hx1 hx2
    omega
  -- Kill `(0,1,0,1)` and `(0,0,1,1)` via zero coefficients `(0,2,0,2)` and `(0,0,2,2)`.
  have hkill_u1u3 : ∀ p ∈ ps, MvPolynomial.coeff (exp4 0 1 0 1) p = 0 := by
    have huniq : ∀ p ∈ ps, ∀ α β : Fin 4 →₀ ℕ,
        α ∈ p.support → β ∈ p.support → α + β = exp4 0 2 0 2 →
        α = exp4 0 1 0 1 ∧ β = exp4 0 1 0 1 := by
      intro p hp α β hα hβ hsum
      have ha := hdeg p hp α hα
      have hb := hdeg p hp β hβ
      have h0 : α 0 + β 0 = 0 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 0
      have h1 : α 1 + β 1 = 2 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 1
      have h2 : α 2 + β 2 = 0 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 2
      have h3 : α 3 + β 3 = 2 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 3
      exact ⟨exp4_ext (by omega) (by omega) (by omega) (by omega),
             exp4_ext (by omega) (by omega) (by omega) (by omega)⟩
    have hc := mvSos_coeff_unique_diag ps (exp4 0 2 0 2) (exp4 0 1 0 1) (exp4_ext rfl rfl rfl rfl) huniq
    have hzero : MvPolynomial.coeff (exp4 0 2 0 2) choi4PlusU0FourthMv = 0 := by
      unfold choi4PlusU0FourthMv choi4Mv
      have hne1 : exp4 2 2 0 0 ≠ exp4 0 2 0 2 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      have hne2 : exp4 0 2 2 0 ≠ exp4 0 2 0 2 := fun h => by have := congrFun (congrArg DFunLike.coe h) 2; simp at this
      have hne3 : exp4 2 0 2 0 ≠ exp4 0 2 0 2 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      have hne4 : exp4 0 0 0 4 ≠ exp4 0 2 0 2 := fun h => by have := congrFun (congrArg DFunLike.coe h) 1; simp at this
      have hne5 : exp4 1 1 1 1 ≠ exp4 0 2 0 2 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      have hne6 : exp4 4 0 0 0 ≠ exp4 0 2 0 2 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      simp [MvPolynomial.coeff_monomial, hne1, hne2, hne3, hne4, hne5, hne6]
    rw [heq, hzero] at hc
    have hmap :
        (ps.map (fun p => (MvPolynomial.coeff (exp4 0 1 0 1) p) ^ 2)) =
        ((ps.map (fun p => MvPolynomial.coeff (exp4 0 1 0 1) p)).map (fun x => x ^ 2)) := by
      simp [List.map_map]
    rw [hmap] at hc
    intro p hp
    exact (list_sum_sq_eq_zero_iff _).mp hc.symm _ (List.mem_map_of_mem hp)
  have hkill_u2u3 : ∀ p ∈ ps, MvPolynomial.coeff (exp4 0 0 1 1) p = 0 := by
    have huniq : ∀ p ∈ ps, ∀ α β : Fin 4 →₀ ℕ,
        α ∈ p.support → β ∈ p.support → α + β = exp4 0 0 2 2 →
        α = exp4 0 0 1 1 ∧ β = exp4 0 0 1 1 := by
      intro p hp α β hα hβ hsum
      have ha := hdeg p hp α hα
      have hb := hdeg p hp β hβ
      have h0 : α 0 + β 0 = 0 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 0
      have h1 : α 1 + β 1 = 0 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 1
      have h2 : α 2 + β 2 = 2 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 2
      have h3 : α 3 + β 3 = 2 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 3
      exact ⟨exp4_ext (by omega) (by omega) (by omega) (by omega),
             exp4_ext (by omega) (by omega) (by omega) (by omega)⟩
    have hc := mvSos_coeff_unique_diag ps (exp4 0 0 2 2) (exp4 0 0 1 1) (exp4_ext rfl rfl rfl rfl) huniq
    have hzero : MvPolynomial.coeff (exp4 0 0 2 2) choi4PlusU0FourthMv = 0 := by
      unfold choi4PlusU0FourthMv choi4Mv
      have hne1 : exp4 2 2 0 0 ≠ exp4 0 0 2 2 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      have hne2 : exp4 0 2 2 0 ≠ exp4 0 0 2 2 := fun h => by have := congrFun (congrArg DFunLike.coe h) 1; simp at this
      have hne3 : exp4 2 0 2 0 ≠ exp4 0 0 2 2 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      have hne4 : exp4 0 0 0 4 ≠ exp4 0 0 2 2 := fun h => by have := congrFun (congrArg DFunLike.coe h) 2; simp at this
      have hne5 : exp4 1 1 1 1 ≠ exp4 0 0 2 2 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      have hne6 : exp4 4 0 0 0 ≠ exp4 0 0 2 2 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      simp [MvPolynomial.coeff_monomial, hne1, hne2, hne3, hne4, hne5, hne6]
    rw [heq, hzero] at hc
    have hmap :
        (ps.map (fun p => (MvPolynomial.coeff (exp4 0 0 1 1) p) ^ 2)) =
        ((ps.map (fun p => MvPolynomial.coeff (exp4 0 0 1 1) p)).map (fun x => x ^ 2)) := by
      simp [List.map_map]
    rw [hmap] at hc
    intro p hp
    exact (list_sum_sq_eq_zero_iff _).mp hc.symm _ (List.mem_map_of_mem hp)
  -- Extract the 4 scalar sums: `∑ a^2 = 1`, `∑ b^2 = 1`, `∑ d^2 = 1`,
  -- `∑ c^2 + 2 ∑ a b = 0`, and `2 ∑ c d = -4`.
  let fa : MvPolynomial (Fin 4) ℝ → ℝ := MvPolynomial.coeff (exp4 2 0 0 0)
  let fb : MvPolynomial (Fin 4) ℝ → ℝ := MvPolynomial.coeff (exp4 0 0 0 2)
  let fc : MvPolynomial (Fin 4) ℝ → ℝ := MvPolynomial.coeff (exp4 1 0 0 1)
  let fd : MvPolynomial (Fin 4) ℝ → ℝ := MvPolynomial.coeff (exp4 0 1 1 0)
  have hsum_a : (ps.map (fun p => (fa p) ^ 2)).sum = 1 := by
    have huniq : ∀ p ∈ ps, ∀ α β : Fin 4 →₀ ℕ,
        α ∈ p.support → β ∈ p.support → α + β = exp4 4 0 0 0 →
        α = exp4 2 0 0 0 ∧ β = exp4 2 0 0 0 := by
      intro p hp α β hα hβ hsum
      have ha := hdeg p hp α hα
      have hb := hdeg p hp β hβ
      have h0 : α 0 + β 0 = 4 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 0
      have h1 : α 1 + β 1 = 0 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 1
      have h2 : α 2 + β 2 = 0 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 2
      have h3 : α 3 + β 3 = 0 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 3
      exact ⟨exp4_ext (by omega) (by omega) (by omega) (by omega),
             exp4_ext (by omega) (by omega) (by omega) (by omega)⟩
    have hc := mvSos_coeff_unique_diag ps (exp4 4 0 0 0) (exp4 2 0 0 0) (exp4_ext rfl rfl rfl rfl) huniq
    have hm : MvPolynomial.coeff (exp4 4 0 0 0) choi4PlusU0FourthMv = 1 := by
      unfold choi4PlusU0FourthMv choi4Mv
      have hne1 : exp4 2 2 0 0 ≠ exp4 4 0 0 0 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      have hne2 : exp4 0 2 2 0 ≠ exp4 4 0 0 0 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      have hne3 : exp4 2 0 2 0 ≠ exp4 4 0 0 0 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      have hne4 : exp4 0 0 0 4 ≠ exp4 4 0 0 0 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      have hne5 : exp4 1 1 1 1 ≠ exp4 4 0 0 0 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      simp [MvPolynomial.coeff_monomial, hne1, hne2, hne3, hne4, hne5]
    rw [heq, hm] at hc
    exact hc.symm
  have hsum_b : (ps.map (fun p => (fb p) ^ 2)).sum = 1 := by
    have huniq : ∀ p ∈ ps, ∀ α β : Fin 4 →₀ ℕ,
        α ∈ p.support → β ∈ p.support → α + β = exp4 0 0 0 4 →
        α = exp4 0 0 0 2 ∧ β = exp4 0 0 0 2 := by
      intro p hp α β hα hβ hsum
      have ha := hdeg p hp α hα
      have hb := hdeg p hp β hβ
      have h0 : α 0 + β 0 = 0 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 0
      have h1 : α 1 + β 1 = 0 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 1
      have h2 : α 2 + β 2 = 0 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 2
      have h3 : α 3 + β 3 = 4 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 3
      exact ⟨exp4_ext (by omega) (by omega) (by omega) (by omega),
             exp4_ext (by omega) (by omega) (by omega) (by omega)⟩
    have hc := mvSos_coeff_unique_diag ps (exp4 0 0 0 4) (exp4 0 0 0 2) (exp4_ext rfl rfl rfl rfl) huniq
    have hm : MvPolynomial.coeff (exp4 0 0 0 4) choi4PlusU0FourthMv = 1 := by
      unfold choi4PlusU0FourthMv choi4Mv
      have hne1 : exp4 2 2 0 0 ≠ exp4 0 0 0 4 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      have hne2 : exp4 0 2 2 0 ≠ exp4 0 0 0 4 := fun h => by have := congrFun (congrArg DFunLike.coe h) 1; simp at this
      have hne3 : exp4 2 0 2 0 ≠ exp4 0 0 0 4 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      have hne5 : exp4 1 1 1 1 ≠ exp4 0 0 0 4 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      have hne6 : exp4 4 0 0 0 ≠ exp4 0 0 0 4 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      simp [MvPolynomial.coeff_monomial, hne1, hne2, hne3, hne5, hne6]
    rw [heq, hm] at hc
    exact hc.symm
  have hsum_d : (ps.map (fun p => (fd p) ^ 2)).sum = 1 := by
    have huniq : ∀ p ∈ ps, ∀ α β : Fin 4 →₀ ℕ,
        α ∈ p.support → β ∈ p.support → α + β = exp4 0 2 2 0 →
        α = exp4 0 1 1 0 ∧ β = exp4 0 1 1 0 := by
      intro p hp α β hα hβ hsum
      have ha := hdeg p hp α hα
      have hb := hdeg p hp β hβ
      have h0 : α 0 + β 0 = 0 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 0
      have h1 : α 1 + β 1 = 2 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 1
      have h2 : α 2 + β 2 = 2 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 2
      have h3 : α 3 + β 3 = 0 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 3
      exact ⟨exp4_ext (by omega) (by omega) (by omega) (by omega),
             exp4_ext (by omega) (by omega) (by omega) (by omega)⟩
    have hc := mvSos_coeff_unique_diag ps (exp4 0 2 2 0) (exp4 0 1 1 0) (exp4_ext rfl rfl rfl rfl) huniq
    have hm : MvPolynomial.coeff (exp4 0 2 2 0) choi4PlusU0FourthMv = 1 := by
      unfold choi4PlusU0FourthMv choi4Mv
      have hne1 : exp4 2 2 0 0 ≠ exp4 0 2 2 0 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      have hne3 : exp4 2 0 2 0 ≠ exp4 0 2 2 0 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      have hne4 : exp4 0 0 0 4 ≠ exp4 0 2 2 0 := fun h => by have := congrFun (congrArg DFunLike.coe h) 1; simp at this
      have hne5 : exp4 1 1 1 1 ≠ exp4 0 2 2 0 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      have hne6 : exp4 4 0 0 0 ≠ exp4 0 2 2 0 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      simp [MvPolynomial.coeff_monomial, hne1, hne3, hne4, hne5, hne6]
    rw [heq, hm] at hc
    exact hc.symm
  -- Coefficient of `(2, 0, 0, 2)` is `∑ c^2 + 2 ∑ a * b = 0`.
  have h2002 : (ps.map (fun p => (fc p) ^ 2 + 2 * (fa p * fb p))).sum = 0 := by
    have hcoeff_each : ∀ p ∈ ps,
        MvPolynomial.coeff (exp4 2 0 0 2) (p ^ 2) = (fc p) ^ 2 + 2 * (fa p * fb p) := by
      intro p hp
      rw [sq, MvPolynomial.coeff_mul]
      let S : Finset ((Fin 4 →₀ ℕ) × (Fin 4 →₀ ℕ)) :=
        {(exp4 1 0 0 1, exp4 1 0 0 1), (exp4 2 0 0 0, exp4 0 0 0 2), (exp4 0 0 0 2, exp4 2 0 0 0)}
      have hsub : S ⊆ Finset.antidiagonal (exp4 2 0 0 2) := by
        intro x hx
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact Finset.mem_antidiagonal.mpr (exp4_ext rfl rfl rfl rfl)
      rw [← Finset.sum_subset hsub]
      · have hne12 : (exp4 1 0 0 1, exp4 1 0 0 1) ≠ (exp4 2 0 0 0, exp4 0 0 0 2) := fun h => by
          have := congrFun (congrArg DFunLike.coe (congrArg Prod.fst h)) 0; simp at this
        have hne13 : (exp4 1 0 0 1, exp4 1 0 0 1) ≠ (exp4 0 0 0 2, exp4 2 0 0 0) := fun h => by
          have := congrFun (congrArg DFunLike.coe (congrArg Prod.fst h)) 0; simp at this
        have hne23 : (exp4 2 0 0 0, exp4 0 0 0 2) ≠ (exp4 0 0 0 2, exp4 2 0 0 0) := fun h => by
          have := congrFun (congrArg DFunLike.coe (congrArg Prod.fst h)) 0; simp at this
        simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hne12, hne13,
          hne23, or_self, not_false_eq_true, Finset.sum_singleton]
        dsimp only [fa, fb, fc]
        ring
      · intro x hx hnot
        have hsum : x.1 + x.2 = exp4 2 0 0 2 := Finset.mem_antidiagonal.mp hx
        by_cases h1 : x.1 ∈ p.support
        · by_cases h2 : x.2 ∈ p.support
          · have ha := hdeg p hp x.1 h1
            have hb := hdeg p hp x.2 h2
            have c0 : x.1 0 + x.2 0 = 2 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 0
            have c1 : x.1 1 + x.2 1 = 0 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 1
            have c2 : x.1 2 + x.2 2 = 0 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 2
            have c3 : x.1 3 + x.2 3 = 2 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 3
            have hcases : (x.1 0 = 1 ∧ x.2 0 = 1) ∨ (x.1 0 = 2 ∧ x.2 0 = 0) ∨
                (x.1 0 = 0 ∧ x.2 0 = 2) := by omega
            exfalso
            apply hnot
            simp only [S, Finset.mem_insert, Finset.mem_singleton]
            rcases hcases with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
            · exact Or.inl (Prod.ext (exp4_ext k1 (by omega) (by omega) (by omega))
                (exp4_ext k2 (by omega) (by omega) (by omega)))
            · exact Or.inr (Or.inl (Prod.ext (exp4_ext k1 (by omega) (by omega) (by omega))
                (exp4_ext k2 (by omega) (by omega) (by omega))))
            · exact Or.inr (Or.inr (Prod.ext (exp4_ext k1 (by omega) (by omega) (by omega))
                (exp4_ext k2 (by omega) (by omega) (by omega))))
          · rw [MvPolynomial.notMem_support_iff.mp h2, mul_zero]
        · rw [MvPolynomial.notMem_support_iff.mp h1, zero_mul]
    have hzero : MvPolynomial.coeff (exp4 2 0 0 2) choi4PlusU0FourthMv = 0 := by
      unfold choi4PlusU0FourthMv choi4Mv
      have hne1 : exp4 2 2 0 0 ≠ exp4 2 0 0 2 := fun h => by have := congrFun (congrArg DFunLike.coe h) 1; simp at this
      have hne2 : exp4 0 2 2 0 ≠ exp4 2 0 0 2 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      have hne3 : exp4 2 0 2 0 ≠ exp4 2 0 0 2 := fun h => by have := congrFun (congrArg DFunLike.coe h) 2; simp at this
      have hne4 : exp4 0 0 0 4 ≠ exp4 2 0 0 2 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      have hne5 : exp4 1 1 1 1 ≠ exp4 2 0 0 2 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      have hne6 : exp4 4 0 0 0 ≠ exp4 2 0 0 2 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      simp [MvPolynomial.coeff_monomial, hne1, hne2, hne3, hne4, hne5, hne6]
    have htot := mvSos_coeff ps (exp4 2 0 0 2)
    rw [heq, hzero] at htot
    rw [← List.map_congr_left hcoeff_each]
    exact htot.symm
  -- Coefficient of `(1, 1, 1, 1)` is `2 ∑ c * d = -4`.
  have h1111 : (ps.map (fun p => 2 * (fc p * fd p))).sum = -4 := by
    have hcoeff_each : ∀ p ∈ ps,
        MvPolynomial.coeff (exp4 1 1 1 1) (p ^ 2) = 2 * (fc p * fd p) := by
      intro p hp
      rw [sq, MvPolynomial.coeff_mul]
      let S : Finset ((Fin 4 →₀ ℕ) × (Fin 4 →₀ ℕ)) :=
        {(exp4 1 0 0 1, exp4 0 1 1 0), (exp4 0 1 1 0, exp4 1 0 0 1)}
      have hsub : S ⊆ Finset.antidiagonal (exp4 1 1 1 1) := by
        intro x hx
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_antidiagonal.mpr (exp4_ext rfl rfl rfl rfl)
      rw [← Finset.sum_subset hsub]
      · have hne12 : (exp4 1 0 0 1, exp4 0 1 1 0) ≠ (exp4 0 1 1 0, exp4 1 0 0 1) := fun h => by
          have := congrFun (congrArg DFunLike.coe (congrArg Prod.fst h)) 0; simp at this
        simp only [S, Finset.sum_insert, Finset.mem_singleton, hne12, not_false_eq_true,
          Finset.sum_singleton]
        dsimp only [fc, fd]
        ring
      · intro x hx hnot
        have hsum : x.1 + x.2 = exp4 1 1 1 1 := Finset.mem_antidiagonal.mp hx
        by_cases h1 : x.1 ∈ p.support
        · by_cases h2 : x.2 ∈ p.support
          · have ha := hdeg p hp x.1 h1
            have hb := hdeg p hp x.2 h2
            have c0 : x.1 0 + x.2 0 = 1 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 0
            have c1 : x.1 1 + x.2 1 = 1 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 1
            have c2 : x.1 2 + x.2 2 = 1 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 2
            have c3 : x.1 3 + x.2 3 = 1 := by simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) 3
            have hne_u1u3 : ∀ γ ∈ p.support, ¬ (γ 0 = 0 ∧ γ 1 = 1 ∧ γ 2 = 0 ∧ γ 3 = 1) := by
              rintro γ hγ ⟨z0, z1, z2, z3⟩
              have : γ = exp4 0 1 0 1 := exp4_ext z0 z1 z2 z3
              rw [this] at hγ
              exact MvPolynomial.mem_support_iff.mp hγ (hkill_u1u3 p hp)
            have hne_u2u3 : ∀ γ ∈ p.support, ¬ (γ 0 = 0 ∧ γ 1 = 0 ∧ γ 2 = 1 ∧ γ 3 = 1) := by
              rintro γ hγ ⟨z0, z1, z2, z3⟩
              have : γ = exp4 0 0 1 1 := exp4_ext z0 z1 z2 z3
              rw [this] at hγ
              exact MvPolynomial.mem_support_iff.mp hγ (hkill_u2u3 p hp)
            have hx1_ne1 := hne_u1u3 x.1 h1
            have hx1_ne2 := hne_u2u3 x.1 h1
            have hx2_ne1 := hne_u1u3 x.2 h2
            have hx2_ne2 := hne_u2u3 x.2 h2
            have h13_or : x.1 3 = 1 ∨ x.2 3 = 1 := by omega
            exfalso
            apply hnot
            simp only [S, Finset.mem_insert, Finset.mem_singleton]
            rcases h13_or with h13 | h23
            · have ha0 : x.1 0 = 1 := by omega
              have ha1 : x.1 1 = 0 := by omega
              have ha2 : x.1 2 = 0 := by omega
              have hb0 : x.2 0 = 0 := by omega
              have hb1 : x.2 1 = 1 := by omega
              have hb2 : x.2 2 = 1 := by omega
              have hb3 : x.2 3 = 0 := by omega
              exact Or.inl (Prod.ext (exp4_ext ha0 ha1 ha2 h13) (exp4_ext hb0 hb1 hb2 hb3))
            · have hb0 : x.2 0 = 1 := by omega
              have hb1 : x.2 1 = 0 := by omega
              have hb2 : x.2 2 = 0 := by omega
              have ha0 : x.1 0 = 0 := by omega
              have ha1 : x.1 1 = 1 := by omega
              have ha2 : x.1 2 = 1 := by omega
              have ha3 : x.1 3 = 0 := by omega
              exact Or.inr (Prod.ext (exp4_ext ha0 ha1 ha2 ha3) (exp4_ext hb0 hb1 hb2 h23))
          · rw [MvPolynomial.notMem_support_iff.mp h2, mul_zero]
        · rw [MvPolynomial.notMem_support_iff.mp h1, zero_mul]
    have hm : MvPolynomial.coeff (exp4 1 1 1 1) choi4PlusU0FourthMv = -4 := by
      unfold choi4PlusU0FourthMv choi4Mv
      have hne1 : exp4 2 2 0 0 ≠ exp4 1 1 1 1 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      have hne2 : exp4 0 2 2 0 ≠ exp4 1 1 1 1 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      have hne3 : exp4 2 0 2 0 ≠ exp4 1 1 1 1 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      have hne4 : exp4 0 0 0 4 ≠ exp4 1 1 1 1 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      have hne6 : exp4 4 0 0 0 ≠ exp4 1 1 1 1 := fun h => by have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      simp [MvPolynomial.coeff_monomial, hne1, hne2, hne3, hne4, hne6]
    have htot := mvSos_coeff ps (exp4 1 1 1 1)
    rw [heq, hm] at htot
    rw [← List.map_congr_left hcoeff_each]
    exact htot.symm
  -- Split linear combinations and apply Cauchy-Schwarz twice:
  -- `∑ c^2 = -2 ∑ a b ≤ 2`, yet `4 = (∑ c d)^2 ≤ (∑ c^2) * 1 ≤ 2`, contradiction.
  have hsplit1_gen : ∀ ls : List (MvPolynomial (Fin 4) ℝ),
      (ls.map (fun p => (fc p) ^ 2 + 2 * (fa p * fb p))).sum =
      (ls.map (fun p => (fc p) ^ 2)).sum + 2 * (ls.map (fun p => fa p * fb p)).sum := by
    intro ls
    induction ls with
    | nil => simp
    | cons p ls ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hsplit2_gen : ∀ ls : List (MvPolynomial (Fin 4) ℝ),
      (ls.map (fun p => 2 * (fc p * fd p))).sum = 2 * (ls.map (fun p => fc p * fd p)).sum := by
    intro ls
    induction ls with
    | nil => simp
    | cons p ls ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [hsplit1_gen ps] at h2002
  rw [hsplit2_gen ps] at h1111
  have hcs_ab := list_cauchy_schwarz ps fa fb
  rw [hsum_a, hsum_b, mul_one] at hcs_ab
  have hcs_cd := list_cauchy_schwarz ps fc fd
  rw [hsum_d, mul_one] at hcs_cd
  have hcd : (ps.map (fun p => fc p * fd p)).sum = -2 := by linarith
  have hc2_ge4 : 4 ≤ (ps.map (fun p => (fc p) ^ 2)).sum := by
    rw [hcd] at hcs_cd
    linarith
  have hab_sq : ((ps.map (fun p => fa p * fb p)).sum) ^ 2 ≤ 1 := hcs_ab
  have hc2_eq : (ps.map (fun p => (fc p) ^ 2)).sum = -2 * (ps.map (fun p => fa p * fb p)).sum := by
    linarith
  nlinarith

/-- The repository's 4-variable degree-8 benchmark `p4Poly` in `MvPolynomial (Fin 4) ℝ`:
`C_4(x^2 - 2, y, z, w) + (x^2 - 2)^4 + y^6 + z^6 + w^6`. -/
noncomputable def p4PolyMv : MvPolynomial (Fin 4) ℝ :=
  let u : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 0 ^ 2 - MvPolynomial.C 2
  let y : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 1
  let z : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 2
  let w : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 3
  u ^ 2 * y ^ 2 + u ^ 2 * z ^ 2 + y ^ 2 * z ^ 2 + w ^ 4 - 4 * u * y * z * w +
    u ^ 4 + y ^ 6 + z ^ 6 + w ^ 6

lemma p4PolyMv_eval (x y z w : ℝ) :
    MvPolynomial.eval ![x, y, z, w] p4PolyMv =
      Max.Hypotheses.NonSos.DegenerateZerosAndPullbacks.p4Poly x y z w := by
  unfold p4PolyMv Max.Hypotheses.NonSos.DegenerateZerosAndPullbacks.p4Poly
    Max.Hypotheses.NonSos.DegenerateZerosAndPullbacks.choiForm
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

private lemma poly_mvSos_coeff_zero {n : ℕ} (qs : List (Polynomial (MvPolynomial (Fin n) ℝ))) :
    ((qs.map (fun q => q ^ 2)).sum).coeff 0 = mvSos (qs.map (fun q => q.coeff 0)) := by
  induction qs with
  | nil => simp [mvSos]
  | cons q qs ih =>
    have hcons : mvSos (q.coeff 0 :: qs.map (fun r => r.coeff 0)) =
        (q.coeff 0) ^ 2 + mvSos (qs.map (fun r => r.coeff 0)) := by simp [mvSos]
    simp only [List.map_cons, List.sum_cons, Polynomial.coeff_add, ih, hcons]
    rw [sq, sq, Polynomial.mul_coeff_zero]

private lemma poly_mvSos_coeff_two_of_c0_zero {n : ℕ}
    (qs : List (Polynomial (MvPolynomial (Fin n) ℝ)))
    (hc0 : ∀ q ∈ qs, q.coeff 0 = 0) :
    ((qs.map (fun q => q ^ 2)).sum).coeff 2 = mvSos (qs.map (fun q => q.coeff 1)) := by
  induction qs with
  | nil => simp [mvSos]
  | cons q qs ih =>
    have hcons : mvSos (q.coeff 1 :: qs.map (fun r => r.coeff 1)) =
        (q.coeff 1) ^ 2 + mvSos (qs.map (fun r => r.coeff 1)) := by simp [mvSos]
    simp only [List.map_cons, List.sum_cons, Polynomial.coeff_add, hcons]
    have hq2 : (q ^ 2).coeff 2 = (q.coeff 1) ^ 2 := by
      rw [sq, sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.sum_antidiagonal_succ]
      simp [hc0 q (by simp)]
    rw [hq2, ih (fun r hr => hc0 r (by simp [hr]))]

private lemma poly_mvSos_coeff_four_of_c01_zero {n : ℕ}
    (qs : List (Polynomial (MvPolynomial (Fin n) ℝ)))
    (hc0 : ∀ q ∈ qs, q.coeff 0 = 0) (hc1 : ∀ q ∈ qs, q.coeff 1 = 0) :
    ((qs.map (fun q => q ^ 2)).sum).coeff 4 = mvSos (qs.map (fun q => q.coeff 2)) := by
  induction qs with
  | nil => simp [mvSos]
  | cons q qs ih =>
    have hcons : mvSos (q.coeff 2 :: qs.map (fun r => r.coeff 2)) =
        (q.coeff 2) ^ 2 + mvSos (qs.map (fun r => r.coeff 2)) := by simp [mvSos]
    simp only [List.map_cons, List.sum_cons, Polynomial.coeff_add, hcons]
    have hq4 : (q ^ 2).coeff 4 = (q.coeff 2) ^ 2 := by
      rw [sq, sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.sum_antidiagonal_succ]
      simp [hc0 q (by simp), hc1 q (by simp)]
    rw [hq4, ih (fun r hr => hc0 r (by simp [hr])) (fun r hr => hc1 r (by simp [hr]))]

/-- **All-Degree `p4Poly` Non-SOS Theorem:**
The repository's 4-variable degree-8 benchmark `p4Poly` is NOT a sum of squares of
any degree in `ℝ[x, y, z, w]` (paired directly with our zero-denominator integer AM-GM
positivity proof `p4Poly_nonneg_amgm`). Proved by extracting the quartic jet along
`(√2 + t * u_0 / (2 √2), t * u_1, t * u_2, t * u_3)` and reducing to
`choi4_plus_u0_fourth_not_sos`. -/
theorem p4Poly_not_sos (ps : List (MvPolynomial (Fin 4) ℝ)) :
    mvSos ps ≠ p4PolyMv := by
  intro heq
  set s2 : ℝ := Real.sqrt 2
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_ne : s2 ≠ 0 := by
    intro h0
    rw [h0] at hs2_sq
    norm_num at hs2_sq
  let cR : ℝ →+* Polynomial (MvPolynomial (Fin 4) ℝ) := Polynomial.C.comp MvPolynomial.C
  let t : Polynomial (MvPolynomial (Fin 4) ℝ) := Polynomial.X
  let u0 : Polynomial (MvPolynomial (Fin 4) ℝ) := Polynomial.C (MvPolynomial.X 0)
  let u1 : Polynomial (MvPolynomial (Fin 4) ℝ) := Polynomial.C (MvPolynomial.X 1)
  let u2 : Polynomial (MvPolynomial (Fin 4) ℝ) := Polynomial.C (MvPolynomial.X 2)
  let u3 : Polynomial (MvPolynomial (Fin 4) ℝ) := Polynomial.C (MvPolynomial.X 3)
  let jet : MvPolynomial (Fin 4) ℝ →+* Polynomial (MvPolynomial (Fin 4) ℝ) :=
    MvPolynomial.eval₂Hom cR ![cR s2 + cR (1 / (2 * s2)) * u0 * t, u1 * t, u2 * t, u3 * t]
  have hjet_sos_gen : ∀ ls : List (MvPolynomial (Fin 4) ℝ),
      jet (mvSos ls) = ((ls.map jet).map (fun q => q ^ 2)).sum := by
    intro ls
    induction ls with
    | nil => simp [mvSos]
    | cons p ls ih =>
      have hcons : mvSos (p :: ls) = p ^ 2 + mvSos ls := by simp [mvSos]
      rw [hcons, map_add, map_pow, ih]
      simp
  have hjet_sos := hjet_sos_gen ps
  -- Compute `jet (X 0 ^ 2 - C 2) = u0 * t + cR (1 / 8) * u0^2 * t^2`.
  have hjet_u :
      jet (MvPolynomial.X 0 ^ 2 - MvPolynomial.C 2) =
        u0 * t + cR (1 / 8 : ℝ) * u0 ^ 2 * t ^ 2 := by
    simp only [jet, map_sub, map_pow, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
      Matrix.cons_val_zero]
    have h1 : cR s2 ^ 2 = cR 2 := by rw [← map_pow, hs2_sq]
    have h2 : 2 * cR s2 * cR (1 / (2 * s2)) = 1 := by
      have : (2 : Polynomial (MvPolynomial (Fin 4) ℝ)) = cR 2 := (map_ofNat cR 2).symm
      rw [this, ← map_mul, ← map_mul]
      have hval : 2 * s2 * (1 / (2 * s2)) = 1 := by field_simp [hs2_ne]
      rw [hval, map_one]
    have h3 : cR (1 / (2 * s2)) ^ 2 = cR (1 / 8 : ℝ) := by
      rw [← map_pow]
      congr 1
      have : (1 / (2 * s2)) ^ 2 = 1 / (4 * s2 ^ 2) := by ring
      rw [this, hs2_sq]
      norm_num
    calc (cR s2 + cR (1 / (2 * s2)) * u0 * t) ^ 2 - cR 2
        = (cR s2 ^ 2 - cR 2) + (2 * cR s2 * cR (1 / (2 * s2))) * (u0 * t) +
            cR (1 / (2 * s2)) ^ 2 * u0 ^ 2 * t ^ 2 := by ring
      _ = u0 * t + cR (1 / 8 : ℝ) * u0 ^ 2 * t ^ 2 := by rw [h1, h2, h3]; ring
  -- Expand `jet p4PolyMv = C (choi4PlusU0FourthMv) * t^4 + t^5 * rest`.
  have hjet_p4 : ∃ rest : Polynomial (MvPolynomial (Fin 4) ℝ),
      jet p4PolyMv = Polynomial.C choi4PlusU0FourthMv * t ^ 4 + rest * t ^ 5 := by
    have hchoi_eq :
        Polynomial.C choi4PlusU0FourthMv =
          u0 ^ 2 * u1 ^ 2 + u0 ^ 2 * u2 ^ 2 + u1 ^ 2 * u2 ^ 2 + u3 ^ 4 -
            4 * u0 * u1 * u2 * u3 + u0 ^ 4 := by
      have hmon : ∀ a b c d : ℕ,
          Polynomial.C (MvPolynomial.monomial (exp4 a b c d) (1 : ℝ)) =
            u0 ^ a * u1 ^ b * u2 ^ c * u3 ^ d := by
        intro a b c d
        have h1 : MvPolynomial.monomial (exp4 a b c d) (1 : ℝ) =
            MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b *
              MvPolynomial.X 2 ^ c * MvPolynomial.X 3 ^ d := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype, Fin.prod_univ_four]
          · simp
          · intro _; simp
        rw [h1]
        simp only [u0, u1, u2, u3, map_mul, map_pow]
      have hmon4 :
          Polynomial.C (MvPolynomial.monomial (exp4 1 1 1 1) (-4 : ℝ)) =
            -(4 * u0 * u1 * u2 * u3) := by
        have h1 : MvPolynomial.monomial (exp4 1 1 1 1) (-4 : ℝ) =
            MvPolynomial.C (-4 : ℝ) * (MvPolynomial.X 0 * MvPolynomial.X 1 *
              MvPolynomial.X 2 * MvPolynomial.X 3) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype, Fin.prod_univ_four]
          · simp
          · intro _; simp
        rw [h1]
        have hC : Polynomial.C (MvPolynomial.C (-4 : ℝ)) =
            (-4 : Polynomial (MvPolynomial (Fin 4) ℝ)) := by
          rw [map_neg, map_ofNat, map_neg, map_ofNat]
        simp only [u0, u1, u2, u3, map_mul, hC]
        ring
      unfold choi4PlusU0FourthMv choi4Mv
      simp only [map_add, hmon, hmon4, pow_zero, mul_one, one_mul]
      ring
    set r0 := cR (1 / 8 : ℝ) * u0 ^ 2
    have hjet_u' : jet (MvPolynomial.X 0) ^ 2 - 2 = u0 * t + r0 * t ^ 2 := by
      simpa only [map_sub, map_pow, map_ofNat] using hjet_u
    have hp4_eval :
        jet p4PolyMv =
          (u0 * t + r0 * t ^ 2) ^ 2 * (u1 * t) ^ 2 +
          (u0 * t + r0 * t ^ 2) ^ 2 * (u2 * t) ^ 2 +
          (u1 * t) ^ 2 * (u2 * t) ^ 2 + (u3 * t) ^ 4 -
          4 * (u0 * t + r0 * t ^ 2) * (u1 * t) * (u2 * t) * (u3 * t) +
          (u0 * t + r0 * t ^ 2) ^ 4 + (u1 * t) ^ 6 + (u2 * t) ^ 6 + (u3 * t) ^ 6 := by
      unfold p4PolyMv
      have hj1 : jet (MvPolynomial.X 1) = u1 * t := by simp [jet]
      have hj2 : jet (MvPolynomial.X 2) = u2 * t := by simp [jet]
      have hj3 : jet (MvPolynomial.X 3) = u3 * t := by simp [jet]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, hj1, hj2, hj3]
      rw [hjet_u']
    refine ⟨(2 * u0 * r0 + r0 ^ 2 * t) * (u1 ^ 2 + u2 ^ 2) - 4 * r0 * u1 * u2 * u3 +
      (4 * u0 ^ 3 * r0 + 6 * u0 ^ 2 * r0 ^ 2 * t + 4 * u0 * r0 ^ 3 * t ^ 2 + r0 ^ 4 * t ^ 3) +
      (u1 ^ 6 + u2 ^ 6 + u3 ^ 6) * t, ?_⟩
    rw [hp4_eval, hchoi_eq]
    ring
  obtain ⟨rest, hrest⟩ := hjet_p4
  let qs := ps.map jet
  have hqs_eq : (qs.map (fun q => q ^ 2)).sum =
      Polynomial.C choi4PlusU0FourthMv * Polynomial.X ^ 4 + rest * Polynomial.X ^ 5 := by
    rw [← hjet_sos, heq, hrest]
  have hc0_all : ∀ q ∈ qs, q.coeff 0 = 0 := by
    have h0 := congrArg (fun P => P.coeff 0) hqs_eq
    rw [poly_mvSos_coeff_zero, Polynomial.coeff_add,
      Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_X_pow'] at h0
    simp only [show ¬ 4 ≤ 0 by omega, show ¬ 5 ≤ 0 by omega, ↓reduceIte, add_zero] at h0
    have hall := (mvSos_eq_zero_iff _).mp h0
    intro q hq
    exact hall (q.coeff 0) (List.mem_map_of_mem hq)
  have hc1_all : ∀ q ∈ qs, q.coeff 1 = 0 := by
    have h2 := congrArg (fun P => P.coeff 2) hqs_eq
    rw [poly_mvSos_coeff_two_of_c0_zero qs hc0_all, Polynomial.coeff_add,
      Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_X_pow'] at h2
    simp only [show ¬ 4 ≤ 2 by omega, show ¬ 5 ≤ 2 by omega, ↓reduceIte, add_zero] at h2
    have hall := (mvSos_eq_zero_iff _).mp h2
    intro q hq
    exact hall (q.coeff 1) (List.mem_map_of_mem hq)
  have h4 := congrArg (fun P => P.coeff 4) hqs_eq
  rw [poly_mvSos_coeff_four_of_c01_zero qs hc0_all hc1_all, Polynomial.coeff_add] at h4
  have hrhs4 : (Polynomial.C choi4PlusU0FourthMv * Polynomial.X ^ 4).coeff 4 =
      choi4PlusU0FourthMv := by
    have h := Polynomial.coeff_mul_X_pow (Polynomial.C choi4PlusU0FourthMv) 4 0
    simpa only [zero_add, Polynomial.coeff_C_zero] using h
  have hrhs4' : (rest * Polynomial.X ^ 5).coeff 4 = 0 := by
    rw [Polynomial.coeff_mul_X_pow']
    simp
  rw [hrhs4, hrhs4', add_zero] at h4
  exact choi4_plus_u0_fourth_not_sos (qs.map (fun q => q.coeff 2)) h4

end Max.Hypotheses.NonSos.ChoiAndPullbackObstructions
