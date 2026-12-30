import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormSection
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormMahler

/-! # A coefficient product bound for multivariate polynomial factors

If the product is bounded by B on the complex unit torus, the product
of any two coefficients costs at most 2^(n·(d+e)) B in n variables and
factor degrees d,e. This estimate is independent of root separation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormFactors

open MvPolynomial Finset BranchFormGaussian BranchFormSection

set_option autoImplicit false
noncomputable section

variable {σ : Type}

def Cap (P : Poly σ) (B : ℝ) : Prop :=
  ∀ z : σ → ℂ, (∀ i, ‖z i‖ = 1) → ‖value z P‖ ≤ B

variable [Fintype σ] {P Q : Poly σ} {d e : ℕ} {B : ℝ}

theorem section_bound (i : σ) (s t : σ →₀ ℕ) (dp : P.totalDegree ≤ d)
    (dq : Q.totalDegree ≤ e) (b : 0 ≤ B) (cap : Cap (P*Q) B) :
    Cap (clip {i} s P * clip {i} t Q) (2^(d+e) * B) := by
  classical
  intro x hx
  rw [map_mul,norm_mul,← extract,← extract]
  apply BranchFormMahler.pair _ _ ((degree_circle i x P).trans dp)
    ((degree_circle i x Q).trans dq) b
  intro z hz
  rw [← map_mul,phase]
  exact cap _ fun j => by rw [norm_mul,hx,norm_pow,hz,one_pow,one_mul]

theorem many (S : Finset σ) (s t : σ →₀ ℕ) (dp : P.totalDegree ≤ d)
    (dq : Q.totalDegree ≤ e) (b : 0 ≤ B) (cap : Cap (P*Q) B) :
    Cap (clip S s P * clip S t Q) ((2^(d+e))^S.card * B) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [start] using cap
  | @insert i S hi ih =>
    rw [BranchFormSection.add,BranchFormSection.add,card_insert_of_notMem hi,pow_succ',
      mul_assoc]
    exact section_bound i s t ((degree S s P).trans dp) ((degree S t Q).trans dq)
      (by positivity) ih

theorem product (s t : σ →₀ ℕ) (dp : P.totalDegree ≤ d) (dq : Q.totalDegree ≤ e)
    (b : 0 ≤ B) (cap : Cap (P*Q) B) :
    |coeff s P| * |coeff t Q| ≤ (2^(d+e))^(Fintype.card σ) * B := by
  have h := many univ s t dp dq b cap (fun _ => 1) (by simp)
  rw [final,final,map_mul,norm_mul,card_univ] at h
  simpa [value,eval₂Hom_monomial] using h

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormFactors
