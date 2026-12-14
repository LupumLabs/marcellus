import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount.Degree

/-! # The branch test of an irreducible factor

For a factor `Q(s, y)` of degree `d` put `A₁ = Q_s`, `B₁ = Q_y` and
`L₁ = Q_ss B₁² - 2 Q_sy A₁ B₁ + Q_yy A₁²` (`branchCurv`). On a regular branch implicit
differentiation (not formalized here) gives slope `-A₁/B₁` and second derivative `-L₁/B₁³`. The
branch test is `W = B₁⁴ J(s, y, -A₁/B₁) + K₀ B₁ L₁`, the first term expanded by sending each
monomial `c sᵃ yᵇ wᵏ` of `J` (`k ≤ 4`) to `c sᵃ yᵇ (-A₁)ᵏ B₁^(4-k)` (`slopeSubst`, `branchTest`).
Where `B₁ ≠ 0`, `W = B₁⁴ (J(s, y, w) - K₀ j)` with `w = -A₁/B₁` and `j = -L₁/B₁³`
(`branchTest_eval`). With those as the slope and second derivative of the branch, and the
formal partial derivatives in `J` evaluating to the analytic ones (polynomial data; not
formalized here), `graph_residual_identity` gives `W` the sign of the residual on the branch.
With `J` of state degree at most `3n - 3` and slope degree at most `4`, `K₀` of state degree at
most `3n - 2` without `w`, and `Q` of degree `d` without `w`, `W` has state degree at most
`3n + 4d - 7` and no `w` (`branchTest_degree`).
-/

open MvPolynomial

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount

variable {R : Type*} [CommRing R]

/-- `L₁ = Q_ss B₁² - 2 Q_sy A₁ B₁ + Q_yy A₁²` with `A₁ = Q_s`, `B₁ = Q_y`. -/
noncomputable def branchCurv (Q : MvPolynomial (Fin 3) R) : MvPolynomial (Fin 3) R :=
  pderiv 0 (pderiv 0 Q) * pderiv 1 Q ^ 2 - 2 * pderiv 0 (pderiv 1 Q) * pderiv 0 Q * pderiv 1 Q +
    pderiv 1 (pderiv 1 Q) * pderiv 0 Q ^ 2

/-- `B⁴ J(s, y, -A/B)` cleared of denominators: the monomial `c sᵃ yᵇ wᵏ` of `J` becomes
`c sᵃ yᵇ (-A)ᵏ B^(4-k)`. Meant for `J` of slope degree at most four (`4 - k` truncates
above), as `slopeSubst_eval` and `Bideg.slopeSubst` require. -/
noncomputable def slopeSubst (J A B : MvPolynomial (Fin 3) R) : MvPolynomial (Fin 3) R :=
  ∑ μ ∈ J.support, C (coeff μ J) * X 0 ^ μ 0 * X 1 ^ μ 1 * (-A) ^ μ 2 * B ^ (4 - μ 2)

/-- The branch test `W = B₁⁴ J(s, y, -A₁/B₁) + K₀ B₁ L₁`. -/
noncomputable def branchTest (J K Q : MvPolynomial (Fin 3) R) : MvPolynomial (Fin 3) R :=
  slopeSubst J (pderiv 0 Q) (pderiv 1 Q) + K * pderiv 1 Q * branchCurv Q

theorem Bideg.slopeSubst {J A B : MvPolynomial (Fin 3) R} {e d : ℕ} (hJ : Bideg J e 4)
    (hA : Bideg A d 0) (hB : Bideg B d 0) :
    Bideg (JunctionCount.slopeSubst J A B) (e + 4 * d) 0 := by
  refine Bideg.sum _ fun μ hμ => ?_
  obtain ⟨h1, h2⟩ := hJ μ hμ
  have hq : μ 2 * d + (4 - μ 2) * d = 4 * d := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' h2]
  refine (((((Bideg.C _).mul ((Bideg.X_state (Or.inl rfl)).pow (μ 0))).mul
    ((Bideg.X_state (Or.inr rfl)).pow (μ 1))).mul (hA.neg.pow (μ 2))).mul
    (hB.pow (4 - μ 2))).mono ?_ (by omega)
  omega

/-- **N8.** The branch test has state degree at most `3n + 4d - 7` and no `w`. -/
theorem branchTest_degree {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {J K Q : MvPolynomial (Fin 3) R}
    (hJ : ∀ μ ∈ J.support, μ 0 + μ 1 ≤ 3 * n - 3 ∧ μ 2 ≤ 4)
    (hK : ∀ μ ∈ K.support, μ 0 + μ 1 ≤ 3 * n - 2 ∧ μ 2 ≤ 0)
    (hQ : ∀ μ ∈ Q.support, μ 0 + μ 1 ≤ d ∧ μ 2 ≤ 0) :
    ∀ μ ∈ (branchTest J K Q).support, μ 0 + μ 1 ≤ 3 * n + 4 * d - 7 ∧ μ 2 ≤ 0 := by
  have hJ' : Bideg J (3 * n - 3) 4 := hJ
  have hK' : Bideg K (3 * n - 2) 0 := hK
  have hQ' : Bideg Q d 0 := hQ
  have hA := hQ'.pderiv (i := 0) (Or.inl rfl)
  have hB := hQ'.pderiv (i := 1) (Or.inr rfl)
  show Bideg _ _ _
  refine ((hJ'.slopeSubst hA hB).mono (by omega) le_rfl).add ?_
  rcases Nat.lt_or_ge d 2 with h1 | h2
  · -- `d = 1`: the second derivatives vanish.
    have hA0 : Bideg (pderiv 0 Q) 0 0 := hA.mono (by omega) le_rfl
    have hB0 : Bideg (pderiv 1 Q) 0 0 := hB.mono (by omega) le_rfl
    have hL : branchCurv Q = 0 := by
      simp [branchCurv, hA0.pderiv_eq_zero (Or.inl rfl), hB0.pderiv_eq_zero (Or.inl rfl),
        hB0.pderiv_eq_zero (Or.inr rfl)]
    rw [hL, mul_zero]
    exact Bideg.zero
  · have hss := hA.pderiv (i := 0) (Or.inl rfl)
    have hsy := hB.pderiv (i := 0) (Or.inl rfl)
    have hyy := hB.pderiv (i := 1) (Or.inr rfl)
    have t1 : Bideg (pderiv 0 (pderiv 0 Q) * pderiv 1 Q ^ 2) (3 * d - 4) 0 :=
      (hss.mul (hB.pow 2)).mono (by omega) (by omega)
    have t2 : Bideg (2 * pderiv 0 (pderiv 1 Q) * pderiv 0 Q * pderiv 1 Q) (3 * d - 4) 0 :=
      ((((Bideg.ofNat 2).mul hsy).mul hA).mul hB).mono (by omega) (by omega)
    have t3 : Bideg (pderiv 1 (pderiv 1 Q) * pderiv 0 Q ^ 2) (3 * d - 4) 0 :=
      (hyy.mul (hA.pow 2)).mono (by omega) (by omega)
    have hL : Bideg (branchCurv Q) (3 * d - 4) 0 := (t1.sub t2).add t3
    exact ((hK'.mul hB).mul hL).mono (by omega) (by omega)

/-- Evaluation of the cleared substitution where `B ≠ 0`. -/
theorem slopeSubst_eval {J A B : MvPolynomial (Fin 3) ℝ} {e : ℕ} (hJ : Bideg J e 4)
    (x : Fin 3 → ℝ) (hB : eval x B ≠ 0) :
    eval x (slopeSubst J A B) =
      eval x B ^ 4 * eval (Function.update x 2 (-eval x A / eval x B)) J := by
  rw [MvPolynomial.eval_eq' (Function.update x 2 _) J, Finset.mul_sum]
  simp only [slopeSubst, map_sum, map_mul, map_pow, map_neg, eval_C, eval_X]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have h4 := (hJ μ hμ).2
  rw [Fin.prod_univ_three]
  simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
    Function.update_of_ne]
  have hpow : eval x B ^ 4 = eval x B ^ μ 2 * eval x B ^ (4 - μ 2) := by
    rw [← pow_add, Nat.add_sub_cancel' h4]
  rw [hpow, div_pow]
  field_simp

/-- **N8.** Where `B₁ ≠ 0`, `W = B₁⁴ (J(s, y, w) - K₀ j)` with the implicit slope `w = -A₁/B₁`
and second derivative `j = -L₁/B₁³`. -/
theorem branchTest_eval {J K Q : MvPolynomial (Fin 3) ℝ} {e : ℕ} (hJ : Bideg J e 4)
    (x : Fin 3 → ℝ) (hB : eval x (pderiv 1 Q) ≠ 0) :
    eval x (branchTest J K Q) = eval x (pderiv 1 Q) ^ 4 *
      (eval (Function.update x 2 (-eval x (pderiv 0 Q) / eval x (pderiv 1 Q))) J -
        eval x K * (-eval x (branchCurv Q) / eval x (pderiv 1 Q) ^ 3)) := by
  rw [branchTest, map_add, slopeSubst_eval hJ x hB, map_mul, map_mul]
  field_simp
  ring

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount
