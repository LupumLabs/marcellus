import Max.Hypotheses.PolyMax.Parametric.Dependence
import Max.Hypotheses.PolyMax.Parametric.Submersion
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Avoiding two regular algebraic relations along an entire path -/

namespace Max.Hypotheses.PolyMax.Parametric.Relation

open Filter Set MeasureTheory Polynomial

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {s : Set ι}

def value (p : Equation s) (i : ι) (x : ι → ℝ) := (specialize p x).eval (x i)

def slope (p : Equation s) (i : ι) (x : ι → ℝ) := (derivative (specialize p x)).eval (x i)

private theorem smooth_coeff (p : MvPolynomial s ℚ) :
    ContDiff ℝ 1 (fun x : ι → ℝ => (MvPolynomial.aeval (fun k : s => x k.val)) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.aeval_C] using
      (contDiff_const (c := algebraMap ℚ ℝ a) (E := ι → ℝ) (𝕜 := ℝ) (n := 1))
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p k hp =>
    simp only [map_mul,MvPolynomial.aeval_X]
    exact hp.mul (contDiff_apply ℝ ℝ _)

theorem smooth (p : Equation s) (i : ι) : ContDiff ℝ 1 (value p i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    unfold value specialize at hp hq ⊢
    simp only [Polynomial.map_add,eval_add]
    exact hp.add hq
  | monomial n c =>
    unfold value specialize
    simp only [map_monomial,eval_monomial,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]
    exact (smooth_coeff c).mul ((contDiff_apply ℝ ℝ i).pow n)

omit [Fintype ι] in
theorem along (p : Equation s) (i : ι) (x v : ι → ℝ) (zero : ∀ k ∈ s, v k = 0) :
    HasDerivAt (fun t : ℝ => value p i (x + t • v)) (slope p i x * v i) 0 := by
  have fixed (t : ℝ) : specialize p (x + t • v) = specialize p x := by
    unfold specialize
    rw [show (fun k : s => (x + t • v) k.val) = fun k : s => x k.val from
      funext fun k => by simp [zero k k.property]]
  simp only [value,fixed,Pi.add_apply,Pi.smul_apply,smul_eq_mul,slope]
  have lin : HasDerivAt (fun t : ℝ => x i + t * v i) (v i) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (x i)
  simpa only [Function.comp_def,zero_mul,add_zero] using
    ((specialize p x).hasDerivAt _).comp (0:ℝ) lin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  (L : E →L[ℝ] (ι → ℝ)) {path : ℝ → E}

/-- Independent variation of the two omitted coordinates makes the
joint equations transverse. Both polynomials can use the whole base. -/
theorem avoid (onto : Function.Surjective L) (sm : ContDiff ℝ 1 path)
    (i j : ι) (p q : Equation s) :
    ∀ᵐ a ∂μ, ∀ t, i ∉ s → j ∉ s →
      value p i (L (a+path t)) = 0 → slope p i (L (a+path t)) ≠ 0 →
      value q j (L (a+path t)) = 0 → slope q j (L (a+path t)) ≠ 0 → i = j := by
  classical
  by_cases same : i = j
  · exact Eventually.of_forall fun _ _ _ _ _ _ _ _ => same
  let X (z : E × ℝ) := L (z.1 + path z.2)
  let F (z) := (value p i (X z),value q j (X z))
  let U := {z | i ∉ s ∧ j ∉ s ∧ slope p i (X z) ≠ 0 ∧ slope q j (X z) ≠ 0}
  have ct : ContDiff ℝ 1 X := by unfold X; fun_prop
  have hf : ContDiff ℝ 1 F := ((smooth p i).comp ct).prodMk ((smooth q j).comp ct)
  have rank (z) (h : z ∈ U) (_ : F z = 0) : Function.Surjective (fderiv ℝ F z) := by
    obtain ⟨hi,hj,hp,hq⟩ := h
    rintro ⟨r,b⟩
    let v (k) := if k = i then r / slope p i (X z) else
      if k = j then b / slope q j (X z) else 0
    have zero (k) (hk : k ∈ s) : v k = 0 := by
      simp [v, show k ≠ i from fun e => hi (e ▸ hk), show k ≠ j from fun e => hj (e ▸ hk)]
    obtain ⟨d,hd⟩ := onto v
    let w : E × ℝ := (d,0)
    have eq (u : ℝ) : X (z + u • w) = X z + u • v := by
      simp only [X,w,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_zero,add_zero]
      rw [add_right_comm,map_add,map_smul,hd]
    have line : HasDerivAt (fun u : ℝ => z + u • w) w 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add z
    have test := ((hf.differentiable one_ne_zero).differentiableAt
      (x := z + (0:ℝ) • w)).hasFDerivAt.comp_hasDerivAt (0:ℝ) line
    have other := (along p i (X z) v zero).prodMk (along q j (X z) v zero)
    simp only [Function.comp_def,F,eq,zero_smul,add_zero] at test
    refine ⟨w,?_⟩
    simpa only [v,if_pos rfl,if_neg (Ne.symm same),ite_true,mul_div_cancel₀ _ hp,mul_div_cancel₀ _ hq] using
      test.unique other
  filter_upwards [ae_avoid μ (U := U) (F := F) (by simp)
    (fun _ _ => hf.contDiffAt) rank] with a good t hi hj e hp f hq
  exact (good t ⟨hi,hj,hp,hq⟩ (Prod.ext e f)).elim

end
end Max.Hypotheses.PolyMax.Parametric.Relation
