import Max.Hypotheses.PolyMax.Scratch.SignSpread.PhysicalSheet
import Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplaySharp

/-! # A restricted polynomial on the physical axial chart

The radial square root can be eliminated on the interval between the two
axial sites. Squaring is exact only with a sign guard. The guard includes
the central double point where both unsquared terms vanish. At a rational
point an unguarded polynomial zero has no positive lift, even with all four
charges positive.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplaySheet

open Electrostatics ReplaySites ReplayAxis PhysicalSheet Polynomial

set_option autoImplicit false
noncomputable section


variable {u s : ℝ}

def core (u s : ℝ) := u*(1+2*s)^2-(1-s)^2

def rhs (s : ℝ) := 6*s*(1-s)^2*(1+2*s)^2

def poly (u : ℝ) : ℝ[X] :=
  (C u*(1+2*X)^2-(1-X)^2)^2*(1+X^2)^3 - (6*X*(1-X)^2*(1+2*X)^2)^2

def Guard (u s : ℝ) : Prop := 0 ≤ core u s * rhs s

theorem evaluate (u s : ℝ) :
    (poly u).eval s = core u s ^ 2 * (1+s^2)^3 - rhs s ^ 2 := by
  simp [poly,core,rhs]

theorem physical (h : Inside s) :
    Equilibrium p (q u) (point s) ↔ u = demand s := by
  refine ⟨fun e => ?_,fun e => e.symm ▸ root h⟩
  have k := e.2
  rw [force h] at k
  have v : background s - u/(1-s)^2 = 0 := congrArg (fun z : Space => z 0) k
  rw [demand,sub_eq_zero.mp v,← mul_div_assoc,
    mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_pos.mpr h.2).ne')]

theorem unsquared (h : Inside s) :
    u = demand s ↔ core u s * radius s^3 = rhs s := by
  have b : 0 < 1+2*s := by linarith [h.1]
  have r := radius_pos s
  have eq : core u s * radius s^3 - rhs s =
      (u - demand s) * ((1+2*s)^2 * radius s^3) := by
    unfold core rhs demand background
    rw [show s+1/2 = (1+2*s)/2 by ring]
    field_simp
    ring
  rw [← sub_eq_zero (a := core u s * radius s^3),eq,mul_eq_zero,
    or_iff_left (by positivity),sub_eq_zero]

theorem guarded (h : Inside s) :
    u = demand s ↔ (poly u).eval s = 0 ∧ Guard u s := by
  rw [unsquared h,evaluate,sub_eq_zero,← radius_sq,← pow_mul,show 2*3 = 3*2 by decide,
    pow_mul,← mul_pow]
  have r := pow_pos (radius_pos s) 3
  constructor
  · intro e
    refine ⟨by rw [e],?_⟩
    unfold Guard
    rw [← e,← mul_assoc,← sq]
    exact mul_nonneg (sq_nonneg _) r.le
  rintro ⟨e,sign⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with eq|eq
  · exact eq
  have a : 0 ≤ core u s * radius s ^ 3 * rhs s :=
    (mul_nonneg sign r.le).trans_eq (by ring)
  rw [eq] at a ⊢
  have z : rhs s = 0 := by nlinarith [sq_nonneg (rhs s)]
  rw [z,neg_zero]

theorem certificate (h : Inside s) :
    (∃! w, Positive p (q u) (point s) w) ↔ (poly u).eval s = 0 ∧ Guard u s := by
  rw [PhysicalSheet.unique,physical h,guarded h]

def mirror : ℝ := (1+7/24)^2 * (1/(1-2*(7/24))^2 + 6*(7/24)/(25/24)^3)

theorem refusal : 0 < mirror ∧ Inside (-7/24) ∧ (poly mirror).eval (-7/24) = 0 ∧
    ¬∃ w, Positive p (q mirror) (point (-7/24)) w := by
  have h : Inside (-7/24) := by norm_num [Inside]
  refine ⟨by norm_num [mirror],h,by norm_num [evaluate,core,rhs,mirror],?_⟩
  rintro ⟨w,a⟩
  have g := ((guarded h).mp ((physical h).mp (PhysicalSheet.iff.mp a).1)).2
  norm_num [Guard,core,rhs,mirror] at g

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplaySheet
