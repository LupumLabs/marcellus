import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesDerivative
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesGrowth

/-! # Exact signed expansion through the first spatial derivative

The normalized coefficients can have arbitrarily large derivatives.
The estimates will instead use the actual derivatives of the contracted
moments, including any motion of the chosen common denominator.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesMixture

open RaySeriesDerivative RaySeriesPower RayRationalSeries Conditioned.InvCube Finset
set_option autoImplicit false
noncomputable section

variable {x : Space} {w b : Space → ℝ}

theorem smooth (lt : w x < 1) (hw : DifferentiableAt ℝ w x) (N : ℕ) :
    DifferentiableAt ℝ (residual N ∘ w) x :=
  ((slope lt).sub (polynomial lt N)).differentiableAt.comp x hw

theorem one (lo : 0 ≤ w x) (lt : w x < 1) (hw : DifferentiableAt ℝ w x)
    (hb : DifferentiableAt ℝ b x) (v : Space) (N : ℕ) :
    HasSum (fun j => coeff (j+N+1) *
      fderiv ℝ (fun y => b y * w y^(j+N+1)) x v)
      (fderiv ℝ (fun y => b y * (residual N ∘ w) y) x v) := by
  have d : DifferentiableAt ℝ (residual N) (w x) :=
    ((slope lt).sub (polynomial lt N)).differentiableAt
  rw [fderiv_fun_mul hb (smooth lt hw N),_root_.add_apply,_root_.smul_apply,
    _root_.smul_apply,smul_eq_mul,smul_eq_mul,
    (d.hasDerivAt.comp_hasFDerivAt x hw.hasFDerivAt).fderiv,_root_.smul_apply,
    smul_eq_mul]
  apply HasSum.congr_fun ((((summed lo lt N).mul_right (fderiv ℝ w x v)).mul_left (b x)).add
    ((tail (N+1) lo lt).mul_right (fderiv ℝ b x v)))
  intro j
  rw [fderiv_fun_mul hb (hw.fun_pow _),fderiv_fun_pow _ hw]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,Nat.add_sub_cancel,nsmul_eq_mul,
    change,Nat.cast_add,Nat.cast_one,← Nat.add_assoc]
  ring

variable {ι : Type} {s : Finset ι} {u c : ι → Space → ℝ}

def rest (s : Finset ι) (u c : ι → Space → ℝ) (N : ℕ) (y : Space) :=
  ∑ i ∈ s, c i y * (residual N ∘ u i) y

theorem exact (s : Finset ι) (c : ι → Space → ℝ) (ok : ∀ i ∈ s, 0 ≤ u i x ∧ u i x < 1)
    (N : ℕ) :
    HasSum (fun j => coeff (j+N+1) * term s u c (j+N+1) x) (rest s u c N x) := by
  apply HasSum.congr_fun (hasSum_sum (s := s) fun i hi =>
    (tail (N+1) (ok i hi).1 (ok i hi).2).mul_left (c i x))
  intro j
  rw [term,mul_sum]
  exact sum_congr rfl fun i _ => by rw [Nat.add_assoc,mul_left_comm]

theorem derivative (ok : ∀ i ∈ s, 0 ≤ u i x ∧ u i x < 1)
    (hu : ∀ i ∈ s, DifferentiableAt ℝ (u i) x)
    (hc : ∀ i ∈ s, DifferentiableAt ℝ (c i) x) (v : Space) (N : ℕ) :
    HasSum (fun j => coeff (j+N+1) * fderiv ℝ (term s u c (j+N+1)) x v)
      (fderiv ℝ (rest s u c N) x v) := by
  unfold rest
  rw [fderiv_fun_sum (fun i hi => (hc i hi).fun_mul (smooth (ok i hi).2 (hu i hi) N)),
    _root_.sum_apply]
  apply HasSum.congr_fun (hasSum_sum (s := s) fun i hi =>
    one (ok i hi).1 (ok i hi).2 (hu i hi) (hc i hi) v N)
  intro j
  unfold term
  rw [fderiv_fun_sum (fun i hi => (hc i hi).fun_mul ((hu i hi).fun_pow _)),
    _root_.sum_apply,mul_sum]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesMixture
