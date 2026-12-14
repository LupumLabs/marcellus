import Navier.Semantics.FreeSurfaceTriadScaling

/-! All 225 ordered products of the 3 by 5 coefficient array are retained.
The sum is nonnegative because it is the exact integral of a square; ordered
cross terms are allowed to be negative. -/
namespace Navier.Semantics.FreeSurfaceTriadScaling

open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

def momentDenominator (t : Fin 3) (d : Fin 5) (u : Fin 3) (e : Fin 5) : ℕ :=
  (t.val+u.val+1)*(d.val+e.val+1)

theorem denominator_pos (t : Fin 3) (d : Fin 5) (u : Fin 3) (e : Fin 5) :
    0<momentDenominator t d u e := by
  unfold momentDenominator
  exact Nat.mul_pos (by omega) (by omega)

theorem denominator_dvd (t : Fin 3) (d : Fin 5) (u : Fin 3) (e : Fin 5) :
    momentDenominator t d u e ∣ 151200 := by
  have all : ∀ (t : Fin 3) (d : Fin 5) (u : Fin 3) (e : Fin 5),
      momentDenominator t d u e ∣ 151200 := by decide +kernel
  exact all t d u e

theorem momentWeight_cast (t : Fin 3) (d : Fin 5) (u : Fin 3) (e : Fin 5) :
    ((151200/momentDenominator t d u e:ℕ):ℚ)=
      (151200:ℚ)/(momentDenominator t d u e:ℚ) := by
  have hden : (momentDenominator t d u e:ℚ)≠0 := by
    exact_mod_cast Nat.ne_of_gt (denominator_pos t d u e)
  apply (eq_div_iff hden).2
  exact_mod_cast Nat.div_mul_cancel (denominator_dvd t d u e)

def squareMomentNum (p : Polynomial) : ℤ :=
  ∑ t,∑ d,∑ u,∑ e,p t d*p u e*(151200/momentDenominator t d u e:ℕ)

theorem squareMomentNum_div (p : Polynomial) (h : ℚ) (hh : h≠0) :
    (squareMomentNum p:ℚ)/(h^2*151200)=
      FreeSurfaceTriadRational.squareMoment (fun t d => (p t d:ℚ)/h) := by
  unfold squareMomentNum FreeSurfaceTriadRational.squareMoment
  simp only [FreeSurfaceTriadRational.sumFin_eq_sum]
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast]
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro e _
  rw [momentWeight_cast]
  rw [←Nat.cast_mul]
  have hden : (momentDenominator t d u e:ℚ)≠0 := by
    exact_mod_cast Nat.ne_of_gt (denominator_pos t d u e)
  change (p t d:ℚ)*(p u e:ℚ)*(151200/(momentDenominator t d u e:ℚ))/(h^2*151200)=
    ((p t d:ℚ)/h)*((p u e:ℚ)/h)/(momentDenominator t d u e:ℚ)
  field_simp [hh,hden]

def completeMomentNum (a : Coeff) (D dtNum dtDen : ℕ) : ℤ :=
  ∑ i,∑ j,∑ m,(squareMomentNum (cosineNum a D dtNum dtDen i j m)+
    squareMomentNum (sineNum a D dtNum dtDen i j m))

theorem completeMomentNum_div (a : Coeff) (D dtNum dtDen : ℕ)
    (hD : 0<D) (hdt : 0<dtDen) :
    (completeMomentNum a D dtNum dtDen:ℚ)/((tensorDen D dtDen:ℚ)^2*151200)=
      FreeSurfaceTriadRational.sumFin (fun i => FreeSurfaceTriadRational.sumFin (fun j =>
        FreeSurfaceTriadRational.sumFin (fun m =>
          FreeSurfaceTriadRational.squareMoment
            (FreeSurfaceTriadRational.cosinePolynomial (initial a D) (derivative a D)
              (duration dtNum dtDen) i j m)+
          FreeSurfaceTriadRational.squareMoment
            (FreeSurfaceTriadRational.sinePolynomial (initial a D) (derivative a D)
              (duration dtNum dtDen) i j m)))) := by
  have hh : (tensorDen D dtDen:ℚ)≠0 := by
    exact_mod_cast Nat.ne_of_gt (tensorDen_pos D dtDen hD hdt)
  unfold completeMomentNum
  simp only [FreeSurfaceTriadRational.sumFin_eq_sum]
  simp only [Int.cast_sum,Int.cast_add]
  simp only [Finset.sum_div,add_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro m _
  rw [squareMomentNum_div _ _ hh,squareMomentNum_div _ _ hh]
  congr 1
  · congr 1
    funext t d
    exact cosineNum_div a D dtNum dtDen hD hdt i j m t d
  · congr 1
    funext t d
    exact sineNum_div a D dtNum dtDen hD hdt i j m t d

/-- The returned rational budget before the source's zero normalization. -/
def rationalBudget (a : Coeff) (D dtNum dtDen : ℕ) : ℚ :=
  (dtNum:ℚ)*(completeMomentNum a D dtNum dtDen:ℚ)/
    (4*(dtDen:ℚ)*(tensorDen D dtDen:ℚ)^2*151200)

theorem cellBudget_eq (a : Coeff) (D dtNum dtDen : ℕ)
    (hD : 0<D) (hdt : 0<dtDen) :
    rationalBudget a D dtNum dtDen=
      FreeSurfaceTriadRational.cellBudget (initial a D) (derivative a D)
        (duration dtNum dtDen) := by
  unfold rationalBudget FreeSurfaceTriadRational.cellBudget
  rw [←completeMomentNum_div a D dtNum dtDen hD hdt]
  unfold duration
  ring

theorem cellBudget_cast_eq (a : Coeff) (D dtNum dtDen : ℕ)
    (hD : 0<D) (hdt : 0<dtDen) :
    (rationalBudget a D dtNum dtDen:ℝ)=
      FreeSurfaceTriadPolynomial.cellBudget
        (FreeSurfaceTriadRational.castCoeff (initial a D))
        (FreeSurfaceTriadRational.castCoeff (derivative a D))
        (duration dtNum dtDen:ℝ) := by
  rw [cellBudget_eq a D dtNum dtDen hD hdt,FreeSurfaceTriadRational.cellBudget_cast]

theorem cellBudget_rate_eq (a : Coeff) (D dtNum dtDen : ℕ)
    (hD : 0<D) (hdt : 0<dtDen) :
    rationalBudget a D dtNum dtDen=
      FreeSurfaceTriadRational.cellBudget (initial a D)
        (FreeSurfaceTriadRational.rate (initial a D)) (duration dtNum dtDen) := by
  rw [←rateNum_div a D hD]
  exact cellBudget_eq a D dtNum dtDen hD hdt

theorem cellBudget_rate_cast_eq (a : Coeff) (D dtNum dtDen : ℕ)
    (hD : 0<D) (hdt : 0<dtDen) :
    (rationalBudget a D dtNum dtDen:ℝ)=
      FreeSurfaceTriadPolynomial.cellBudget
        (FreeSurfaceTriadRational.castCoeff (initial a D))
        (FreeSurfaceTriadAlgebra.rate (FreeSurfaceTriadRational.castCoeff (initial a D)))
        (duration dtNum dtDen:ℝ) := by
  rw [cellBudget_rate_eq a D dtNum dtDen hD hdt,
    FreeSurfaceTriadRational.cellBudget_cast,FreeSurfaceTriadRational.rate_cast]

theorem rationalSquareMoment_nonneg (p : FreeSurfaceTriadRational.Polynomial) :
    0≤FreeSurfaceTriadRational.squareMoment p := by
  have hr : 0≤(FreeSurfaceTriadRational.squareMoment p:ℝ) := by
    rw [FreeSurfaceTriadRational.squareMoment_cast,
      ←FreeSurfaceTriadPolynomial.unitIntegral_evaluate_square]
    unfold FreeSurfaceTriadPolynomial.unitIntegral
    exact MeasureTheory.integral_nonneg (fun s =>
      MeasureTheory.integral_nonneg (fun r => sq_nonneg _))
  exact_mod_cast hr

theorem squareMomentNum_nonneg (p : Polynomial) : 0≤squareMomentNum p := by
  have h := rationalSquareMoment_nonneg (fun t d => (p t d:ℚ)/(1:ℚ))
  rw [←squareMomentNum_div p 1 (by norm_num)] at h
  have := mul_nonneg h (by norm_num : (0:ℚ)≤151200)
  norm_num at this
  exact this

theorem completeMomentNum_nonneg (a : Coeff) (D dtNum dtDen : ℕ) :
    0≤completeMomentNum a D dtNum dtDen := by
  unfold completeMomentNum
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
    Finset.sum_nonneg (fun m _ => add_nonneg (squareMomentNum_nonneg _)
      (squareMomentNum_nonneg _))))

theorem budgetDenominator_pos (D dtDen : ℕ) (hD : 0<D) (hdt : 0<dtDen) :
    0<4*dtDen*(tensorDen D dtDen)^2*151200 := by
  have := tensorDen_pos D dtDen hD hdt
  positivity

theorem rationalBudget_nonneg (a : Coeff) (D dtNum dtDen : ℕ) :
    0≤rationalBudget a D dtNum dtDen := by
  unfold rationalBudget
  have hm : 0≤(completeMomentNum a D dtNum dtDen:ℚ) := by
    exact_mod_cast completeMomentNum_nonneg a D dtNum dtDen
  positivity

end Navier.Semantics.FreeSurfaceTriadScaling
