import Navier.CompleteWorkWitness.Synthesis

/-! Exact spatial orthogonality for the fixed transverse/poloidal family.
The catalog retains both quadratures, every tensor entry and the normal entry.
There is no sampling or finite-test replacement of the physical action. -/
namespace Navier.CompleteWorkWitness.PhysicalMoments
open Set MeasureTheory Navier.Semantics FreeSurfaceTriadAlgebra FreeSurfaceTriadGreen
open FreeSurfaceTriadTestClosure FreeSurfaceTriadMoments FreeSurfaceTriadPolynomial
open scoped BigOperators ENNReal RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
noncomputable section

theorem quadrature_inner (a b c d : ℝ) :
    inner ℝ (quadratureCoefficients a b) (quadratureCoefficients c d)=(a*c+b*d)/2 := by
  simp only [quadratureCoefficients,PiLp.inner_apply,Fin.sum_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  simp only [RCLike.inner_apply',conj_trivial]
  rw [div_mul_div_comm,div_mul_div_comm,Real.mul_self_sqrt (by norm_num : (0:ℝ)≤2)]
  ring

theorem horizontal_series_bilinear (a b c d : Fin 6 → ℝ) :
    horizontalIntegral (fun p => (∑ m,(a m*Real.cos (phase m p.1 p.2)+
      b m*Real.sin (phase m p.1 p.2)))*(∑ m,(c m*Real.cos (phase m p.1 p.2)+
      d m*Real.sin (phase m p.1 p.2))))=∑ m,(a m*c m+b m*d m)/2 := by
  rw [horizontalIntegral_eq_patchMean _ (by dsimp only [phase]; fun_prop)]
  have representation : (fun x : HorizontalRealization =>
      (∑ m,(a m*Real.cos (phase m (x 0) (x 1))+b m*Real.sin (phase m (x 0) (x 1))))*
      (∑ m,(c m*Real.cos (phase m (x 0) (x 1))+d m*Real.sin (phase m (x 0) (x 1)))))=
      fun x => FreeSurfaceHorizontalRealization.bandHeight catalog
        (fun m => quadratureCoefficients (a m) (b m)) x*
        FreeSurfaceHorizontalRealization.bandHeight catalog
        (fun m => quadratureCoefficients (c m) (d m)) x := by
    funext x
    simp only [FreeSurfaceHorizontalRealization.bandHeight,catalog,quadratureCoefficients_height]
  rw [representation,FreeSurfaceHorizontalRealization.bandHeight_inner]
  exact Finset.sum_congr rfl (fun m _ => quadrature_inner _ _ _ _)

abbrev Polynomials := Fin 3 → Fin 3 → Fin 6 → FreeSurfaceTriadPolynomial.Polynomial

def crossEntry (i j : Fin 3) : Prop := (i=2 ∨ j=2) ∧ ¬(i=2 ∧ j=2)

instance (i j : Fin 3) : Decidable (crossEntry i j) := inferInstanceAs (Decidable ((i=2 ∨ j=2) ∧ ¬(i=2 ∧ j=2)))

def series (P : Polynomials) (s : ℝ) (i j : Fin 3) (p : Point) : ℝ :=
  ∑ m,evaluate (P i j m) s p.2*
    (if crossEntry i j then Real.sin (phase m p.1.1 p.1.2)
     else Real.cos (phase m p.1.1 p.1.2))

theorem series_continuous (P : Polynomials) (s : ℝ) (i j : Fin 3) :
    Continuous (series P s i j) := by
  unfold series
  apply continuous_finsetSum
  intro m _
  apply ((evaluate_continuous _).comp (continuous_const.prodMk continuous_snd)).mul
  split <;> dsimp only [phase] <;> fun_prop

theorem horizontal_series_product (P Q : Polynomials) (s r : ℝ) (i j : Fin 3) :
    horizontalIntegral (fun p => series P s i j (p,r)*series Q s i j (p,r))=
      (1/2:ℝ)*∑ m,evaluate (P i j m) s r*evaluate (Q i j m) s r := by
  by_cases cross : crossEntry i j
  · have h := horizontal_series_bilinear (fun _ => 0) (fun m => evaluate (P i j m) s r)
      (fun _ => 0) (fun m => evaluate (Q i j m) s r)
    simpa only [series,if_pos cross,zero_mul,zero_add,add_zero,←Finset.sum_div,div_eq_mul_inv,mul_comm,one_mul,Finset.mul_sum] using h
  · have h := horizontal_series_bilinear (fun m => evaluate (P i j m) s r) (fun _ => 0)
      (fun m => evaluate (Q i j m) s r) (fun _ => 0)
    simpa only [series,if_neg cross,zero_mul,zero_add,add_zero,←Finset.sum_div,div_eq_mul_inv,mul_comm,one_mul,Finset.mul_sum] using h

theorem unit_horizontal_product (P Q : Polynomials) (i j : Fin 3) :
    unitIntegral (fun z => horizontalIntegral
      (fun p => series P z.1 i j (p,z.2)*series Q z.1 i j (p,z.2)))=
      (1/2:ℝ)*∑ m,Moments.realBilinear (P i j m) (Q i j m) := by
  simp_rw [horizontal_series_product]
  rw [unitIntegral_const_mul,unitIntegral_sum]
  · congr 1
    exact Finset.sum_congr rfl (fun m _ => Moments.real_bilinear_integral _ _)
  · intro m
    exact (evaluate_continuous _).mul (evaluate_continuous _)

theorem test_series (test : TestPolynomial.Test) (s : ℝ) (i j : Fin 3) :
    series (fun i j m => Synthesis.realPolynomial test m i j) s i j=Synthesis.tensor test s i j := by
  rfl

end
end Navier.CompleteWorkWitness.PhysicalMoments
