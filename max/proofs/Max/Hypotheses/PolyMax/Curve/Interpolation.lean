import Max.Hypotheses.PolyMax.Curve.Jet
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # The final coefficient of a jet interpolation

Differentiating the interpolation equations relates the zeros of this
coefficient and of its derivative to the two adjacent matching problems.
This avoids differentiating determinants.
-/

namespace Max.Hypotheses.PolyMax.Curve

open Filter Topology Matrix Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {m : ℕ}

def coeff (f : ι → Jet) (v : Fin m → ι) (g : Jet) (j : Fin m) (x : ℝ) : ℝ :=
  (matrix f v x).det⁻¹ * (matrix f v x).cramer (fun r => g r.val x) j

variable {f : ι → Jet} {v : Fin m → ι} {g : Jet} {x : ℝ} {i : ι}

private theorem analytic_det {A : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (entry : ∀ r j, AnalyticAt ℝ (fun t => A t r j) x) :
    AnalyticAt ℝ (fun t => (A t).det) x := by
  simp_rw [det_apply']
  exact univ.analyticAt_fun_sum fun σ _ =>
    analyticAt_const.mul (univ.analyticAt_fun_prod fun j _ => entry (σ j) j)

theorem matrix_det_analytic (af : ∀ i r, AnalyticAt ℝ (f i r) x) (v : Fin m → ι) :
    AnalyticAt ℝ (fun t => (matrix f v t).det) x :=
  analytic_det fun r j => af (v j) r.val

theorem coeff_analytic (h : (matrix f v x).det ≠ 0)
    (af : ∀ i r, AnalyticAt ℝ (f i r) x) (ag : ∀ r, AnalyticAt ℝ (g r) x) (j : Fin m) :
    AnalyticAt ℝ (coeff f v g j) x := by
  unfold coeff
  simp_rw [cramer_apply]
  refine ((matrix_det_analytic af v).inv h).mul (analytic_det ?_)
  intro r k
  by_cases e : k = j
  · subst k
    simpa only [updateCol_self] using ag r.val
  · simp only [updateCol_ne e]
    exact af (v k) r.val

theorem coeff_solves (h : (matrix f v x).det ≠ 0) (g : Jet) (r : ℕ) (hr : r < m) :
    ∑ j, f (v j) r x * coeff f v g j x = g r x := by
  let A := matrix f v x
  let b : Fin m → ℝ := fun r => g r.val x
  have eq : A *ᵥ (A.det⁻¹ • A.cramer b) = b := by
    rw [mulVec_smul, mulVec_cramer, inv_smul_smul₀ h]
  exact congrFun eq ⟨r, hr⟩

theorem coeff_unique (h : (matrix f v x).det ≠ 0) {c : Fin m → ℝ}
    (eq : ∀ r < m, ∑ j, f (v j) r x * c j = g r x) :
    c = fun j => coeff f v g j x := by
  apply injective_matrix h
  ext r
  exact (eq r.val r.isLt).trans (coeff_solves h g r.val r.isLt).symm

theorem fits_iff_last (h : (matrix f (extend v i) x).det ≠ 0) (g : Jet) :
    Fits f v g x ↔ coeff f (extend v i) g (Fin.last m) x = 0 := by
  constructor
  · rintro ⟨c, hc⟩
    have e := coeff_unique (g := g) (c := extend c 0) h fun r hr => by
      rw [Fin.sum_univ_castSucc]
      simpa using hc r (Nat.le_of_lt_succ hr)
    simpa using (congrFun e (Fin.last m)).symm
  · intro last
    refine ⟨fun j => coeff f (extend v i) g j.castSucc x, fun r hr => ?_⟩
    have eq := coeff_solves h g r (Nat.lt_succ_of_le hr)
    rw [Fin.sum_univ_castSucc] at eq
    simpa [last] using eq

/-- An analytic array of successive derivatives. -/
structure SystemAt (f : ι → Jet) (x : ℝ) : Prop where
  analytic : ∀ i r, AnalyticAt ℝ (f i r) x
  next : ∀ i r, HasDerivAt (f i r) (f i (r + 1) x) x

variable [Fintype ι]

theorem SystemAt.total_analytic (sys : SystemAt f x) (r : ℕ) :
    AnalyticAt ℝ (total f r) x :=
  univ.analyticAt_fun_sum fun i _ => sys.analytic i r

private theorem coeff_deriv_row (h : (matrix f v x).det ≠ 0) (sys : SystemAt f x)
    (r : ℕ) (hr : r < m) :
    (∑ j, f (v j) (r+1) x * coeff f v (total f) j x) +
      ∑ j, f (v j) r x * deriv (coeff f v (total f) j) x = total f (r+1) x := by
  rw [← sum_add_distrib]
  have de := HasDerivAt.fun_sum (u := univ) fun j _ =>
    (sys.next (v j) r).fun_mul (coeff_analytic h sys.analytic sys.total_analytic j
      |>.differentiableAt.hasDerivAt)
  have dg : HasDerivAt (total f r) (total f (r+1) x) x :=
    HasDerivAt.fun_sum fun i _ => sys.next i r
  refine de.unique (dg.congr_of_eventuallyEq ?_)
  filter_upwards [(matrix_det_analytic sys.analytic v).continuousAt.eventually_ne h]
    with y hy using coeff_solves hy (total f) r hr

private theorem coeff_deriv_zero (h : (matrix f v x).det ≠ 0) (sys : SystemAt f x)
    (r : ℕ) (hr : r < m) :
    ∑ j, f (v j) r x * deriv (coeff f v (total f) j) x = 0 ↔
    ∑ j, f (v j) (r+1) x * coeff f v (total f) j x = total f (r+1) x := by
  rw [← coeff_deriv_row h sys r hr]
  exact left_eq_add.symm

/-- The coefficient vector is stationary exactly when one more
derivative is matched. -/
theorem fits_iff_stationary (pos : 0 < m) (h : (matrix f v x).det ≠ 0) (sys : SystemAt f x) :
    Fits f v (total f) x ↔ (fun j => deriv (coeff f v (total f) j) x) = 0 := by
  constructor
  · rintro ⟨c, hc⟩
    have e := coeff_unique (g := total f) h fun r hr => hc r hr.le
    apply zero_coeffs h
    intro r hr
    rw [coeff_deriv_zero h sys r hr]
    simpa only [e] using hc (r+1) hr
  · intro zero
    refine ⟨fun j => coeff f v (total f) j x, fun r hr => ?_⟩
    cases r with
    | zero => exact coeff_solves h _ _ pos
    | succ r =>
      rw [← coeff_deriv_zero h sys r hr]
      exact sum_eq_zero fun j _ => mul_eq_zero_of_right _ (congrFun zero j)

theorem fits_extend_iff (h : (matrix f v x).det ≠ 0)
    (e : (matrix f (extend v i) x).det ≠ 0) (sys : SystemAt f x) :
    Fits f (extend v i) (total f) x ↔
      deriv (coeff f (extend v i) (total f) (Fin.last m)) x = 0 := by
  rw [fits_iff_stationary (Nat.succ_pos _) e sys]
  constructor
  · exact fun eq => congrFun eq (Fin.last m)
  · intro last
    have lower := zero_coeffs (c := fun j => deriv (coeff f (extend v i) (total f)
        j.castSucc) x) h fun r hr => by
      have row := (coeff_deriv_zero e sys r (Nat.lt_succ_of_lt hr)).mpr
        (coeff_solves e (total f) (r+1) (Nat.succ_lt_succ hr))
      rw [Fin.sum_univ_castSucc] at row
      simpa [last] using row
    funext j
    exact Fin.lastCases (motive := fun j =>
      deriv (coeff f (extend v i) (total f) j) x = 0) last (fun k => congrFun lower k) j

end
end Max.Hypotheses.PolyMax.Curve
