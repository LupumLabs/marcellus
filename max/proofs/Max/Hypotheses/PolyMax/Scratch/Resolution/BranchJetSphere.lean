import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetPolynomial
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormFactors
import Max.Hypotheses.PolyMax.Angular.Mean

/-! # From real directional estimates to polynomial cost

For a homogeneous ternary polynomial of degree k, a bound M on the
real unit sphere gives a torus bound 4ᵏ M by averaging along one
complex disk. Coordinate Parseval gives the same bound for each
coefficient. The coefficient sum costs at most 32ᵏ M. In particular
a derivative estimate on real unit vectors can pay for an operator
estimate on any sheared chart.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetSphere

open MvPolynomial Finset BranchFormShear BranchFormSection BranchFormFactors
open BranchFormMass (size)
open Angular
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {P : Form} {k : ℕ} {M : ℝ}

private theorem single {p : Polynomial ℂ} (pos : 0 ≤ M)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ M) (i : ℕ) : ‖p.coeff i‖ ≤ M := by
  by_cases hit : i ∈ p.support
  · apply le_of_sq_le_sq _ pos
    apply (single_le_sum (s := p.support) (f := fun j => ‖p.coeff j‖^2)
      (fun _ _ => sq_nonneg _) hit).trans
    rw [p.sum_sq_norm_coeff_eq_circleAverage]
    apply Real.circleAverage_mono_on_of_le_circle
      ((p.continuous.norm.pow 2).continuousOn.circleIntegrable')
    intro z hz
    exact pow_le_pow_left₀ (norm_nonneg _) (h z (by simpa [Metric.mem_sphere] using hz)) 2
  rwa [Polynomial.notMem_support_iff.mp hit,norm_zero]

theorem coefficient (s : Fin 3 →₀ ℕ) (pos : 0 ≤ M) (cap : Cap P M) :
    |coeff s P| ≤ M := by
  have each (S : Finset (Fin 3)) : Cap (clip S s P) M := by
    induction S using Finset.induction_on with
    | empty => rwa [start]
    | @insert i S hi ih =>
      intro z hz
      rw [BranchFormSection.add,← extract]
      apply single pos
      intro t ht
      rw [phase]
      exact ih _ fun j => by rw [norm_mul,hz,norm_pow,ht,one_pow,one_mul]
  have est := each univ (fun _ => 1) (by simp)
  rw [final] at est
  simpa [value,eval₂Hom_monomial] using est

private theorem scale_complex (hom : P.IsHomogeneous k) (z : ℂ) (u : Three) :
    value (fun j => z * ↑(u j)) P = z^k * ↑(eval u P) := by
  change eval₂ Complex.ofRealHom _ P = _
  rw [eval₂_eq',eval_eq',Complex.ofReal_sum,mul_sum]
  apply sum_congr rfl
  intro d hd
  have deg : ∑ i, d i = k := by
    rw [← Finsupp.degree_eq_sum,Finsupp.degree_eq_weight_one]
    exact hom (mem_support_iff.mp hd)
  simp only [Complex.ofRealHom_eq_coe,Complex.ofReal_mul,Complex.ofReal_prod,
    Complex.ofReal_pow,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,deg]
  ring

def turn (x : Fin 3 → ℂ) (z : ℂ) : Space :=
  WithLp.toLp 2 fun i => 2 * (conj z * x i).re

theorem short {x : Fin 3 → ℂ} {z : ℂ} (hx : ∀ i, ‖x i‖ = 1) (hz : ‖z‖ = 1) :
    ‖turn x z‖ ≤ 4 := by
  have cmp (j : Fin 3) : ‖turn x z j‖ ≤ 2 := by
    change ‖(2:ℝ) * _‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),Real.norm_eq_abs]
    have h := Complex.abs_re_le_norm (conj z * x j)
    rw [norm_mul,Complex.norm_conj,hz,hx] at h
    linarith
  apply le_of_sq_le_sq _ (by norm_num)
  rw [EuclideanSpace.norm_sq_eq]
  apply (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (cmp i) 2).trans
  norm_num

def lift (P : Form) (x : Fin 3 → ℂ) (z : ℂ) :=
  value (fun i => x i + z^2 * conj (x i)) P

theorem disk (hom : P.IsHomogeneous k) (x : Fin 3 → ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    lift P x z = z^k * ↑(eval (turn x z) P) := by
  rw [lift,← scale_complex hom]
  apply congrArg (fun w : Fin 3 → ℂ => value w P)
  funext i
  change x i + z^2 * conj (x i) = z * ↑(2 * (conj z * x i).re)
  rw [← Complex.add_conj,map_mul,starRingEnd_self_apply]
  have one : z * conj z = 1 := by rw [Complex.mul_conj,← Complex.sq_norm,hz]; norm_num
  linear_combination -(x i) * one

theorem cap (hom : P.IsHomogeneous k) (bound : ∀ u : Space, ‖u‖ ≤ 4 →
    |eval u P| ≤ M) : Cap P M := by
  intro x hx
  have analytic (z : ℂ) (_ : ‖z‖ ≤ 1) : DifferentiableAt ℂ (lift P x) z := by
    change DifferentiableAt ℂ (fun t => eval₂ Complex.ofRealHom
      (fun i => x i + t^2 * conj (x i)) P) z
    simp only [eval₂_eq']
    fun_prop
  have eq : mean (lift P x) = value x P := by
    rw [mean_eq analytic]
    simp [lift]
  rw [← eq]
  apply norm_mean_le
  intro z hz
  rw [disk hom x hz,norm_mul,norm_pow,hz,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact bound _ (short hx hz)

theorem size_le (hom : P.IsHomogeneous k) (pos : 0 ≤ M)
    (bound : ∀ u : Space, ‖u‖ = 1 → |eval u P| ≤ M) :
    size P ≤ 32^k * M := by
  have torus : Cap P (4^k*M) := by
    apply cap hom
    intro u hu
    obtain ⟨v,unit,eq⟩ : ∃ v : Space, ‖v‖ = 1 ∧ u = ‖u‖ • v := by
      by_cases zero : u = 0
      · exact ⟨EuclideanSpace.single 0 1,by simp,by simp [zero]⟩
      exact ⟨NormedSpace.normalize u,NormedSpace.norm_normalize zero,
        (NormedSpace.norm_smul_normalize u).symm⟩
    have line : (fun i => u i) = ‖u‖ • (fun i => v i) := by
      ext i
      exact congrArg (fun w : Space => w i) eq
    change |eval (fun i => u i) P| ≤ _
    rw [line,BranchFormShear.scale hom,abs_mul,abs_pow,abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu k) (bound _ unit)
      (abs_nonneg _) (by positivity)
  obtain ⟨s,le⟩ := BranchFormMass.large hom.totalDegree_le
  refine le.trans ((mul_le_mul_of_nonneg_left (coefficient s (by positivity) torus)
    (by positivity)).trans_eq ?_)
  rw [Fintype.card_fin,← mul_assoc,← pow_mul,mul_comm k, pow_mul,← mul_pow]
  norm_num

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetSphere
