import Max.Hypotheses.PolyMax.Projective.Generic.Recover

/-! # Real charts for the exceptional coefficients

The nonzero roots are indexed by U, including both members of each
conjugate pair. If z corresponds to i then its coordinate is Re z + Im z.
The conjugation permutation recovers both real and imaginary parts, with
one coordinate for a real root. The missing coordinate o pays for the
extra linear equation. All remaining parameters are free row weights.
-/

namespace Max.Hypotheses.PolyMax.Projective.Generic

open Finset
open scoped Classical ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {n b : ℕ} {d c : Fin n → ℝ} {r : Fin b → ℝ}
  {U : Finset (Fin n)} {o : Fin n} {y : Fin b → ℂ}

def point (ρ : U → U) (t : Fin n → ℝ) (i : U) : ℂ :=
  (((t i + t (ρ i)) / 2 : ℝ) : ℂ) + Complex.I * ((t i - t (ρ i)) / 2 : ℝ)

def slot (ρ : U → U) (t : Fin n → ℝ) : Option U → ℂ
  | some i => point ρ t i
  | none => 0

def denom (ρ : U → U) (a : Option U) (t : Fin n → ℝ) (x : ℝ) : ℂ :=
  form x (slot ρ t a) * ∏ i, form x (point ρ t i)

def chart (d : Fin n → ℝ) (r : Fin b → ℝ) (U : Finset (Fin n)) (o : Fin n)
    (ρ : U → U) (a : Option U) (f : Fin b → Option U) (t : Fin n → ℝ) (j : Fin n) : ℝ :=
  recover d (insert o U) (fun i => denom ρ a t (d i)) t j /
    ∏ i, factor (d j) (r i) (slot ρ t (f i))

theorem prod_factor_ne (hn : NoPole d y) (r : Fin b → ℝ) (j : Fin n) :
    ∏ i, factor (d j) (r i) (y i) ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun i _ => ?_
  rw [factor_eq]
  exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hn i j)) _).ne'

private theorem diff_prod {ι R : Type} [Fintype ι] [NormedCommRing R] [NormedAlgebra ℝ R]
    {t : Fin n → ℝ} {g : ι → (Fin n → ℝ) → R}
    (dg : ∀ i, DifferentiableAt ℝ (g i) t) :
    DifferentiableAt ℝ (fun u => ∏ i, g i u) t :=
  (HasFDerivAt.finsetProd (g := g) (u := univ) fun i _ => (dg i).hasFDerivAt).differentiableAt

private theorem diff_div {R : Type} [NormedDivisionRing R] [NormedAlgebra ℝ R]
    {t : Fin n → ℝ} {f g : (Fin n → ℝ) → R}
    (df : DifferentiableAt ℝ f t) (dg : DifferentiableAt ℝ g t) (nz : g t ≠ 0) :
    DifferentiableAt ℝ (fun u => f u / g u) t := by
  simp only [div_eq_mul_inv]
  exact df.mul (dg.inv nz)

private theorem ofReal_diff {t : Fin n → ℝ} {f : (Fin n → ℝ) → ℝ}
    (hf : DifferentiableAt ℝ f t) :
    DifferentiableAt ℝ (fun x => (f x : ℂ)) t :=
  Complex.ofRealCLM.differentiableAt.comp t hf

private theorem re_diff {t : Fin n → ℝ} {f : (Fin n → ℝ) → ℂ}
    (hf : DifferentiableAt ℝ f t) :
    DifferentiableAt ℝ (fun x => (f x).re) t :=
  Complex.reCLM.differentiableAt.comp t hf

private theorem point_diff (ρ : U → U) (t : Fin n → ℝ) (i : U) :
    DifferentiableAt ℝ (fun x => point ρ x i) t := by
  unfold point
  apply DifferentiableAt.fun_add
  · apply ofReal_diff
    fun_prop
  apply DifferentiableAt.fun_mul (differentiableAt_const _)
  apply ofReal_diff
  fun_prop

private theorem slot_diff (ρ : U → U) (t : Fin n → ℝ) (i : Option U) :
    DifferentiableAt ℝ (fun x => slot ρ x i) t := by
  cases i with
  | some i => exact point_diff ρ t i
  | none => exact differentiableAt_const _

private theorem denom_diff (ρ : U → U) (a : Option U) (t : Fin n → ℝ) (v : ℝ) :
    DifferentiableAt ℝ (fun x => denom ρ a x v) t := by
  unfold denom form
  apply DifferentiableAt.mul
  · exact (differentiableAt_const _).add ((differentiableAt_const _).mul (slot_diff ρ t a))
  apply diff_prod
  intro i
  exact (differentiableAt_const _).add ((differentiableAt_const _).mul (point_diff ρ t i))

theorem chart_diff (o : Fin n) (r : Fin b → ℝ) {ρ : U → U} {a : Option U}
    {f : Fin b → Option U} {t : Fin n → ℝ}
    (hn : NoPole d (fun i => slot ρ t (f i))) (nd : ∀ j, denom ρ a t (d j) ≠ 0) :
    DifferentiableAt ℝ (chart d r U o ρ a f) t := by
  apply differentiableAt_pi.mpr
  intro j
  unfold chart
  refine diff_div ?_ ?_ ?nz
  case nz => exact prod_factor_ne hn r j
  · simp only [recover]
    by_cases h : j ∈ insert o U
    · simp only [if_pos h]
      apply re_diff
      simp only [div_eq_mul_inv]
      apply DifferentiableAt.fun_mul _ (differentiableAt_const _)
      apply DifferentiableAt.fun_mul _ (denom_diff ρ a t (d j))
      apply DifferentiableAt.fun_neg
      apply DifferentiableAt.fun_sum
      intro i _
      apply DifferentiableAt.fun_mul
      · apply DifferentiableAt.fun_mul _ (differentiableAt_const _)
        apply ofReal_diff
        fun_prop
      exact (denom_diff ρ a t (d i)).inv (nd i)
    simp only [if_neg h]
    fun_prop
  apply diff_prod
  intro i
  simp only [factor_eq]
  refine DifferentiableAt.rpow ?_ (differentiableAt_const _) ?_
  · unfold form
    exact ((differentiableAt_const _).fun_add
      ((differentiableAt_const _).fun_mul (slot_diff ρ t (f i)))).norm ℝ (hn i j)
  exact norm_ne_zero_iff.mpr (hn i j)

end
end Max.Hypotheses.PolyMax.Projective.Generic
