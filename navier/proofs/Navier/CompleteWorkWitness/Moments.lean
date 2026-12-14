import Navier.CompleteWork.MomentBounds
import Navier.CompleteWork.TensorUniversalBounds

/-! Exact signed bilinear moments and serial-prefix capacity bounds. Final
square nonnegativity never substitutes for a bound on intermediate signs. -/
namespace Navier.CompleteWorkWitness.Moments
open Navier.Semantics Navier.CompleteWork
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 4096
noncomputable section

abbrev Polynomial := FreeSurfaceTriadScaling.Polynomial

def term (p q : Polynomial) (index : Fin 225) : ℤ :=
  let positions:=MomentIndex.pairChart index
  p positions.1.1 positions.1.2*q positions.2.1 positions.2.2*
    (151200/FreeSurfaceTriadScaling.momentDenominator
      positions.1.1 positions.1.2 positions.2.1 positions.2.2:ℕ)

def pairTerm (p q : Polynomial) (index : ℕ) : ℤ :=
  if inside:index<225 then term p q ⟨index,inside⟩ else 0

def momentPrefix (p q : Polynomial) (count : ℕ) : ℤ :=
  ∑ index∈Finset.range count,pairTerm p q index

def bilinear (p q : Polynomial) : ℤ := ∑ index,term p q index

theorem bilinear_four_sums (p q : Polynomial) : bilinear p q=
    ∑ t,∑ d,∑ u,∑ e,p t d*q u e*
      (151200/FreeSurfaceTriadScaling.momentDenominator t d u e:ℕ) := by
  let summand : ((Fin 3×Fin 5)×(Fin 3×Fin 5)) → ℤ := fun z =>
    p z.1.1 z.1.2*q z.2.1 z.2.2*
      (151200/FreeSurfaceTriadScaling.momentDenominator z.1.1 z.1.2 z.2.1 z.2.2:ℕ)
  change (∑ index,summand (MomentIndex.pairChart index))=_
  rw [MomentIndex.pairChart.sum_comp]
  simp only [summand,Fintype.sum_prod_type]

theorem bilinear_self (p : Polynomial) :
    bilinear p p=FreeSurfaceTriadScaling.squareMomentNum p := by
  rw [bilinear_four_sums]
  rfl

theorem bilinear_self_nonneg (p : Polynomial) : 0≤bilinear p p := by
  rw [bilinear_self]
  exact FreeSurfaceTriadScaling.squareMomentNum_nonneg p

theorem prefix_zero (p q : Polynomial) : momentPrefix p q 0=0 := by simp [momentPrefix]
theorem prefix_succ (p q : Polynomial) (count : ℕ) :
    momentPrefix p q (count+1)=momentPrefix p q count+pairTerm p q count :=
  Finset.sum_range_succ _ _
theorem prefix_complete (p q : Polynomial) : momentPrefix p q 225=bilinear p q := by
  exact (Finset.sum_fin_eq_sum_range (term p q)).symm

theorem last_pair_retained (p q : Polynomial) :
    term p q ⟨224,by decide⟩=p 2 4*q 2 4*3360 := rfl

theorem term_bound (p q : Polynomial) (P Q : ℕ)
    (hp : ∀ t d,(p t d).natAbs≤P) (hq : ∀ t d,(q t d).natAbs≤Q)
    (index : Fin 225) : (term p q index).natAbs≤P*Q*151200 := by
  unfold term
  simp only [Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.mul_le_mul (Nat.mul_le_mul (hp _ _) (hq _ _)) (Nat.div_le_self _ _)

theorem prefix_bound (p q : Polynomial) (P Q count : ℕ)
    (hp : ∀ t d,(p t d).natAbs≤P) (hq : ∀ t d,(q t d).natAbs≤Q) :
    (momentPrefix p q count).natAbs≤count*(P*Q*151200) := by
  calc
    _≤∑ index∈Finset.range count,(pairTerm p q index).natAbs := Int.natAbs_sum_le _ _
    _≤∑ _index∈Finset.range count,P*Q*151200 := by
      apply Finset.sum_le_sum
      intro index _
      unfold pairTerm
      split
      · exact term_bound p q P Q hp hq _
      · simp
    _=count*(P*Q*151200) := by simp

def realBilinear (p q : FreeSurfaceTriadPolynomial.Polynomial) : ℝ :=
  ∑ t,∑ d,∑ u,∑ e,p t d*q u e/
    ((t.val+u.val+1:ℕ)*(d.val+e.val+1:ℕ):ℝ)

theorem real_bilinear_integral (p q : FreeSurfaceTriadPolynomial.Polynomial) :
    FreeSurfaceTriadPolynomial.unitIntegral
      (fun z => FreeSurfaceTriadPolynomial.evaluate p z.1 z.2*
        FreeSurfaceTriadPolynomial.evaluate q z.1 z.2)=realBilinear p q := by
  let left : Fin 3×Fin 5 → ℝ×ℝ → ℝ := fun td z => p td.1 td.2*z.1^td.1.val*z.2^td.2.val
  let right : Fin 3×Fin 5 → ℝ×ℝ → ℝ := fun td z => q td.1 td.2*z.1^td.1.val*z.2^td.2.val
  have lc (td : Fin 3×Fin 5) : Continuous (left td) := by dsimp [left]; fun_prop
  have rc (td : Fin 3×Fin 5) : Continuous (right td) := by dsimp [right]; fun_prop
  have expansion : (fun z => FreeSurfaceTriadPolynomial.evaluate p z.1 z.2*
      FreeSurfaceTriadPolynomial.evaluate q z.1 z.2)=
      fun z => ∑ td,∑ ue,left td z*right ue z := by
    funext z
    have lp : FreeSurfaceTriadPolynomial.evaluate p z.1 z.2=∑ td,left td z := by
      rw [Fintype.sum_prod_type]; rfl
    have rp : FreeSurfaceTriadPolynomial.evaluate q z.1 z.2=∑ td,right td z := by
      rw [Fintype.sum_prod_type]; rfl
    rw [lp,rp,Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [expansion,FreeSurfaceTriadPolynomial.unitIntegral_sum (fun td z => ∑ ue,left td z*right ue z)
    (fun td => continuous_finsetSum _ (fun ue _ => (lc td).mul (rc ue)))]
  have row (td : Fin 3×Fin 5) := FreeSurfaceTriadPolynomial.unitIntegral_sum
    (fun ue z => left td z*right ue z) (fun ue => (lc td).mul (rc ue))
  simp_rw [row]
  simp only [left,right,FreeSurfaceTriadPolynomial.unitIntegral_pair,Fintype.sum_prod_type,realBilinear]

theorem moment_weight_real (t u : Fin 3) (d e : Fin 5) :
    ((151200/FreeSurfaceTriadScaling.momentDenominator t d u e:ℕ):ℝ)=
      (151200:ℝ)/(FreeSurfaceTriadScaling.momentDenominator t d u e:ℝ) := by
  have hd : (FreeSurfaceTriadScaling.momentDenominator t d u e:ℝ)≠0 := by
    exact_mod_cast Nat.ne_of_gt (FreeSurfaceTriadScaling.denominator_pos t d u e)
  apply (eq_div_iff hd).2
  exact_mod_cast Nat.div_mul_cancel (FreeSurfaceTriadScaling.denominator_dvd t d u e)

theorem bilinear_real (p q : Polynomial) (P Q : ℝ) (hp : P≠0) (hq : Q≠0) :
    (bilinear p q:ℝ)/(P*Q*151200)=
      realBilinear (fun t d => (p t d:ℝ)/P) (fun t d => (q t d:ℝ)/Q) := by
  rw [bilinear_four_sums]
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,Finset.sum_div,realBilinear]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro e _
  rw [moment_weight_real]
  have hd : (FreeSurfaceTriadScaling.momentDenominator t d u e:ℝ)≠0 := by
    exact_mod_cast Nat.ne_of_gt (FreeSurfaceTriadScaling.denominator_pos t d u e)
  rw [←Nat.cast_mul]
  change (p t d:ℝ)*(q u e:ℝ)*(151200/(FreeSurfaceTriadScaling.momentDenominator t d u e:ℝ))/
    (P*Q*151200)=((p t d:ℝ)/P)*((q u e:ℝ)/Q)/(FreeSurfaceTriadScaling.momentDenominator t d u e:ℝ)
  field_simp [hp,hq,hd]

/-- Bounds include all 54 component accumulations and every ordered product.
They are independent of the eventual nonnegativity of the square moments. -/
theorem moment_capacity_constants :
    6*9*225*((2:ℕ)^1840*2^70*151200)<2^1942 ∧
    6*9*225*((2:ℕ)^70*2^70*151200)<2^172 ∧
    6*225*((2:ℕ)^1840*2^1840*151200)<2^3712 ∧
    2^1942<Navier.FreeSurface.ResidualArithmetic.capacity ∧
    2^3712<Navier.FreeSurface.ResidualArithmetic.capacity := by
  norm_num [Navier.FreeSurface.ResidualArithmetic.capacity,Navier.SourceProofs.Inventory.radix]

end
end Navier.CompleteWorkWitness.Moments
