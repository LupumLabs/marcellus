import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Physical

/-! # Squaring the cycle moves all negative contributions off the real locus -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Moments

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Lift Finset

variable {n D : ℕ} {p : Fin n → Space} {a b : Fin n → ℂ}
  {h : Bounded (system p) D}

def cycleSquare (e : Equiv.Perm (Fin n)) (z : Point n) : ℂ :=
  (cycle e (radii z))^2

private def numerator (e : Equiv.Perm (Fin n)) (r : Fin n → ℂ) :=
  ((∏ i, (r (e i) + r (e (finRotate n i)))) / 2^n)^2

private theorem balanced (e : Equiv.Perm (Fin n)) : Form (numerator e) where
  analytic r _ := by
    have coord (i) : AnalyticAt ℂ (fun v : Fin n → ℂ => v i) r :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt r
    exact ((analyticAt_fun_prod univ (fun i _ => (coord (e i)).add (coord (e (finRotate n i))))).div
      analyticAt_const (pow_ne_zero _ two_ne_zero)).pow 2
  homogeneous c r := by
    simp only [numerator,Pi.smul_apply,smul_eq_mul,← mul_add,prod_mul_distrib,
      prod_const,card_univ,Fintype.card_fin]
    rw [mul_comm 2 n,pow_mul, mul_div_assoc,mul_pow]

private theorem identify (e : Equiv.Perm (Fin n)) {z : Point n} (hz : system p a z = 0) :
    cycleSquare e z = evaluate (numerator e) z := by
  let r := radii z
  have step (i) : (1:ℂ) + 1 * (r (e (finRotate n i)) / r (e i)) =
      (r (e i) + r (e (finRotate n i))) / r (e i) := by
    rw [add_div,div_self (nonzero hz _),one_mul]
  change ((∏ i, (1 + 1 * (r (e (finRotate n i)) / r (e i)))) / 2^n)^2 =
    numerator e r / ∏ i, (r i)^2
  simp_rw [step]
  rw [prod_div_distrib,Equiv.prod_comp e r,numerator,prod_pow,div_pow,div_pow,div_pow]
  ring

theorem square_independent (gp : General p) (ha : a ∈ locus h) (hb : b ∈ locus h)
    (e : Equiv.Perm (Fin n)) :
    trace h (cycleSquare e) a = trace h (cycleSquare e) b := by
  have eq (x) : trace h (cycleSquare e) x = trace h (evaluate (numerator e)) x :=
    sum_congr rfl fun _ hz => identify e ((h.mem).mp hz).root
  rw [eq,eq]
  exact (balanced e).independent gp ha hb

theorem real_nonnegative {z : Point n} (hz : system p a z = 0) (real : RealPosition z)
    (e : Equiv.Perm (Fin n)) : 0 ≤ (cycleSquare e z).re := by
  obtain ⟨s,x,rfl⟩ := lift_of_real hz real
  let d (i : Fin n) := (if s i then 1 else -1 : ℝ) * ‖x - p i‖
  have eq : radii (signed p s x) = fun i => (d i : ℂ) := by
    rw [signed,radii_sign]
    funext i
    cases h : s i <;> simp [d,h,radii,Path.flip]
  rw [cycleSquare,eq,cycle_real,← Complex.ofReal_pow,Complex.ofReal_re]
  exact sq_nonneg _

end
end Max.Hypotheses.PolyMax.ComplexDegree.Moments
