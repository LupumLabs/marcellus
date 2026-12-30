import Max.Hypotheses.PolyMax.Projective.Isolation.Recurrence
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Derivatives at zero in the time variable -/

namespace Max.Hypotheses.PolyMax.Projective.Isolation

open Finset Filter Topology
open scoped ContDiff

set_option autoImplicit false
noncomputable section

variable {f g : ℝ → ℂ}

theorem finite_order (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤)

def jet (f : ℝ → ℂ) (k : ℕ) := iteratedDeriv k f 0

@[simp] theorem jet_zero (f : ℝ → ℂ) : jet f 0 = f 0 := by simp [jet]

theorem jet_congr (h : f =ᶠ[𝓝 0] g) (k : ℕ) : jet f k = jet g k :=
  h.iteratedDeriv_eq k

theorem jet_sub (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    jet (fun t => f t - g t) = jet f - jet g := by
  funext k
  exact iteratedDeriv_fun_sub (hf.of_le (finite_order k)) (hg.of_le (finite_order k))

theorem jet_mul (z : ℂ) (f : ℝ → ℂ) (k : ℕ) :
    jet (fun t => z * f t) k = z * jet f k :=
  iteratedDeriv_const_mul_field z f

theorem jet_sum {ι : Type*} [Fintype ι] {F : ι → ℝ → ℂ}
    (h : ∀ i, ContDiffAt ℝ ∞ (F i) 0) (k : ℕ) :
    jet (fun t => ∑ i, F i t) k = ∑ i, jet (F i) k :=
  iteratedDeriv_fun_sum fun i _ => (h i).of_le (finite_order k)

private lemma pow_jet (p k : ℕ) :
    jet (fun t : ℝ => (t : ℂ)^p) k = if k = p then (p.factorial : ℂ) else 0 := by
  have eq := iteratedDeriv_smul_const (𝕜 := ℝ) (n := k) (x := 0)
    (f := fun t : ℝ => t^p) (by fun_prop) (1 : ℂ)
  rw [iteratedDeriv_fun_pow_zero] at eq
  simpa [jet,Complex.real_smul] using eq

theorem jet_shift (p : ℕ) (z : ℂ) (hf : ContDiffAt ℝ ∞ f 0) (k : ℕ) :
    jet (fun t : ℝ => ((t : ℂ)^p * z) * f t) k = shift p z (jet f) k := by
  have hp : ContDiffAt ℝ k (fun t : ℝ => (t : ℂ)^p) 0 :=
    Complex.ofRealCLM.contDiff.contDiffAt.pow p
  have hz : ContDiffAt ℝ k (fun t => z * f t) 0 :=
    contDiffAt_const.mul (hf.of_le (finite_order k))
  simp only [mul_assoc,jet]
  rw [iteratedDeriv_fun_mul hp hz]
  have eq (i) : iteratedDeriv i (fun t : ℝ => (t : ℂ)^p) 0 =
      if i = p then (p.factorial : ℂ) else 0 := pow_jet _ _
  by_cases le : p ≤ k
  · rw [sum_eq_single_of_mem p (mem_range.mpr (by omega)),eq,if_pos rfl,
      iteratedDeriv_const_mul_field,shift,if_pos le]
    rfl
    intro i _ hi
    rw [eq,if_neg hi,mul_zero,zero_mul]
  rw [shift,if_neg le]
  exact sum_eq_zero fun i hi => by
    rw [eq,if_neg (show i ≠ p by have := mem_range.mp hi; omega),mul_zero,zero_mul]

theorem jet_euler (hf : ContDiffAt ℝ ∞ f 0) (k : ℕ) :
    jet (fun t : ℝ => (t : ℂ) * deriv f t) k = (k : ℂ) * jet f k := by
  have der : ContDiffAt ℝ ∞ (deriv f) 0 := hf.derivWithin (by simp)
  have eq := jet_shift 1 1 der k
  cases k with
  | zero => simp
  | succ k =>
    simpa [shift,jet,iteratedDeriv_succ',Nat.choose_one_right] using eq

end
end Max.Hypotheses.PolyMax.Projective.Isolation
