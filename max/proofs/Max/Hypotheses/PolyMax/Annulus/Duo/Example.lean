import Max.Hypotheses.PolyMax.Annulus.Duo.Gap
import Max.Hypotheses.PolyMax.Annulus.Duo.Unlike

/-! # Four sites on a line with two strong sources

Strengths 4 and 1 at distance one and two tiny strengths farther out.
The class of two strong sources is not empty, no label dominates at any
bound, and the count gives three equilibria. The sites are collinear,
so this instance serves the count only. On the same sites the wide class
gives three equilibria for strong charges 1 and 1 and for 36/25 and -1.
Strong charges 1 and -1 with weak charges that cancel give two, and with
two equal weak charges three. Strong charges 441/400 and -1, inside the
factor 1 + 1/M, give three.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Duo.Line

open Electrostatics Finset Sheet

set_option autoImplicit false
noncomputable section

def axis : Space := EuclideanSpace.single 0 1

def place : Fin 4 → ℝ := ![0, 1, 3, 4]

def sites (i : Fin 4) : Space := place i • axis

def strengths : Fin 4 → ℝ := ![4, 1, 1/5^48, 1/5^48]

private theorem dist_axis (s t : ℝ) : dist (s • axis) (t • axis) = |s - t| := by
  have unit : ‖axis‖ = 1 := by simp [axis]
  rw [dist_eq_norm, ← sub_smul, norm_smul, unit, mul_one, Real.norm_eq_abs]

private theorem ratio_eq : ratio (strengths 0) (strengths 1) = 2 := by
  have e : |strengths 0| / |strengths 1| = 2^2 := by norm_num [strengths]
  rw [ratio, e, Real.sqrt_sq (by norm_num)]

/-- The zeros sit at two thirds and at twice the distance of the strong sites. -/
private theorem zero_eq (s : Bool) :
    zero sites strengths 0 1 s = (2 / (2 + polarity s)) • axis := by
  simp [zero, ratio_eq, sites, place]

theorem duo : Duo sites strengths 0 1 5 where
  large := by norm_num
  size := by norm_num
  sep := fun i j ne => by
    rw [sites, sites, dist_axis]
    fin_cases i <;> fin_cases j <;> simp [place] at ne ⊢ <;> norm_num
  diam := fun i j => by
    rw [sites, sites, dist_axis]
    fin_cases i <;> fin_cases j <;> simp [place] <;> norm_num
  distinct := by decide
  active := by norm_num [strengths]
  upper := by norm_num [strengths]
  lower := by norm_num [strengths]
  weak := fun i ia ib => by
    fin_cases i <;> simp [strengths] at ia ib ⊢
  clear := fun i ia ib s => by
    rw [zero_eq, sites, dist_axis]
    fin_cases i <;> cases s <;> simp [place, polarity] at ia ib ⊢ <;> norm_num

/-- No label dominates, whatever the bound. -/
theorem free (o : Fin 4) (N : ℝ) : ¬ Dominant sites strengths o N :=
  duo.free (by norm_num [strengths]) o N

/-- One equilibrium for each weak site and one for the two strong sites. -/
theorem count : {x | Equilibrium sites strengths x}.encard = 3 := by
  have active : ((univ.erase (0 : Fin 4)).erase 1).filter (fun i => strengths i ≠ 0) =
      {2, 3} := by
    ext i
    fin_cases i <;> simp [strengths]
  rw [duo_count duo, active]
  rfl

/-- Equal strengths on the two strong labels. -/
def even : Fin 4 → ℝ := ![1, 1, 1/5^48, 1/5^48]

private theorem even_ratio : ratio (even 0) (even 1) = 1 := by
  have e : |even 0| / |even 1| = 1 := by norm_num [even]
  rw [ratio, e, Real.sqrt_one]

theorem wide : Wide sites even 0 1 5 where
  large := by norm_num
  size := by norm_num
  sep := duo.sep
  diam := duo.diam
  distinct := by decide
  active := by norm_num [even]
  upper := by norm_num [even]
  lower := by norm_num [even]
  weak := fun i ia ib => by
    fin_cases i <;> simp [even] at ia ib ⊢

/-- Two equal charges of like sign and two weak ones farther out have three
equilibria. -/
theorem even_count : {x | Equilibrium sites even x}.encard = 3 := by
  have active : ((univ.erase (0 : Fin 4)).erase 1).filter (fun i => even i ≠ 0) =
      {2, 3} := by
    ext i
    fin_cases i <;> simp [even]
  have mid : zero sites even 0 1 true = (1/2 : ℝ) • axis := by
    simp [zero, even_ratio, sites, place, polarity]
    norm_num
  have clear (i : Fin 4) (ia : i ≠ 0) (ib : i ≠ 1) :
      1/5 ≤ dist (sites i) (zero sites even 0 1 true) := by
    rw [mid, sites, dist_axis]
    fin_cases i <;> simp [place] at ia ib ⊢ <;> norm_num
  rw [like_count wide (by norm_num [even]) clear, active]
  rfl

/-- Opposite signs on the two strong labels, with distance ratio six fifths. -/
def skew : Fin 4 → ℝ := ![36/25, -1, 1/5^48, 1/5^48]

private theorem skew_ratio : ratio (skew 0) (skew 1) = 6/5 := by
  have e : |skew 0| / |skew 1| = (6/5)^2 := by norm_num [skew]
  rw [ratio, e, Real.sqrt_sq (by norm_num)]

theorem skew_wide : Wide sites skew 0 1 5 where
  large := by norm_num
  size := by norm_num
  sep := duo.sep
  diam := duo.diam
  distinct := by decide
  active := by norm_num [skew]
  upper := by norm_num [skew]
  lower := by norm_num [skew]
  weak := fun i ia ib => by
    fin_cases i <;> simp [skew] at ia ib ⊢ <;> norm_num

/-- Charges 36/25 and -1 and two weak ones have three equilibria. The zero
of the strong pair lies beyond all four sites. -/
theorem skew_count : {x | Equilibrium sites skew x}.encard = 3 := by
  have active : ((univ.erase (0 : Fin 4)).erase 1).filter (fun i => skew i ≠ 0) =
      {2, 3} := by
    ext i
    fin_cases i <;> simp [skew]
  have beyond : zero sites skew 0 1 false = (6 : ℝ) • axis := by
    simp [zero, skew_ratio, sites, place, polarity]
    norm_num
  have clear (i : Fin 4) (ia : i ≠ 0) (ib : i ≠ 1) :
      1/5 ≤ dist (sites i) (zero sites skew 0 1 false) := by
    rw [beyond, sites, dist_axis]
    fin_cases i <;> simp [place] at ia ib ⊢ <;> norm_num
  rw [unlike_count skew_wide (by norm_num [skew]) (by norm_num [skew]) clear, active]
  rfl

/-- Equal strengths of opposite signs and two weak charges that cancel. -/
def opposed : Fin 4 → ℝ := ![1, -1, 1/5^48, -(1/5^48)]

theorem opposed_wide : Wide sites opposed 0 1 5 where
  large := by norm_num
  size := by norm_num
  sep := duo.sep
  diam := duo.diam
  distinct := by decide
  active := by norm_num [opposed]
  upper := by norm_num [opposed]
  lower := by norm_num [opposed]
  weak := fun i ia ib => by
    fin_cases i <;> simp [opposed] at ia ib ⊢

/-- Charges 1 and -1 and two weak charges that cancel have two equilibria. -/
theorem opposed_count : {x | Equilibrium sites opposed x}.encard = 2 := by
  have active : ((univ.erase (0 : Fin 4)).erase 1).filter (fun i => opposed i ≠ 0) =
      {2, 3} := by
    ext i
    fin_cases i <;> simp [opposed]
  rw [neutral_count opposed_wide (by simp [opposed]) (by simp [Fin.sum_univ_four, opposed]),
    active]
  rfl

/-- Equal strengths of opposite signs and two equal weak charges. -/
def tilted : Fin 4 → ℝ := ![1, -1, 1/5^48, 1/5^48]

theorem tilted_wide : Wide sites tilted 0 1 5 where
  large := by norm_num
  size := by norm_num
  sep := duo.sep
  diam := duo.diam
  distinct := by decide
  active := by norm_num [tilted]
  upper := by norm_num [tilted]
  lower := by norm_num [tilted]
  weak := fun i ia ib => by
    fin_cases i <;> simp [tilted] at ia ib ⊢

/-- Charges 1 and -1 and two equal weak charges have three equilibria. -/
theorem tilted_count : {x | Equilibrium sites tilted x}.encard = 3 := by
  have active : ((univ.erase (0 : Fin 4)).erase 1).filter (fun i => tilted i ≠ 0) =
      {2, 3} := by
    ext i
    fin_cases i <;> simp [tilted]
  have charged : ∑ j, tilted j ≠ 0 := by
    rw [Fin.sum_univ_four]
    simp only [tilted, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  rw [dipole_total tilted_wide (by simp [tilted]) charged, active]
  rfl

/-- Opposite signs on the two strong labels, with distance ratio 21/20. -/
def narrow : Fin 4 → ℝ := ![441/400, -1, 1/5^48, 1/5^48]

private theorem narrow_ratio : ratio (narrow 0) (narrow 1) = 21/20 := by
  have e : |narrow 0| / |narrow 1| = (21/20)^2 := by norm_num [narrow]
  rw [ratio, e, Real.sqrt_sq (by norm_num)]

theorem narrow_wide : Wide sites narrow 0 1 5 where
  large := by norm_num
  size := by norm_num
  sep := duo.sep
  diam := duo.diam
  distinct := by decide
  active := by norm_num [narrow]
  upper := by norm_num [narrow]
  lower := by norm_num [narrow]
  weak := fun i ia ib => by
    fin_cases i <;> simp [narrow] at ia ib ⊢ <;> norm_num

/-- Charges 441/400 and -1 and two weak ones have three equilibria. The
strengths are closer than the factor 1 + 1/M. The zero of the strong pair
is 21 from the first strong site, so no clearance is asked. -/
theorem narrow_count : {x | Equilibrium sites narrow x}.encard = 3 := by
  have active : ((univ.erase (0 : Fin 4)).erase 1).filter (fun i => narrow i ≠ 0) =
      {2, 3} := by
    ext i
    fin_cases i <;> simp [narrow]
  have beyond : zero sites narrow 0 1 false = (21 : ℝ) • axis := by
    simp [zero, narrow_ratio, sites, place, polarity]
    norm_num
  have far : ¬ dist (zero sites narrow 0 1 false) (sites 0) ≤ 2 * 5 := by
    rw [beyond, sites, dist_axis]
    norm_num [place]
  have charged : ∑ j, narrow j ≠ 0 := by
    rw [Fin.sum_univ_four]
    simp only [narrow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  rw [unlike_total narrow_wide (by norm_num [narrow]) (fun i _ _ near => absurd near far),
    if_neg charged, active]
  rfl

end
end Max.Hypotheses.PolyMax.Annulus.Duo.Line
