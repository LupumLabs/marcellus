import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependRoute
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependLinear
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Rank

/-! # The corner rows along a rational deformation

Each dipole uses the actual derivative of the source jet. Nonzero radii at
the two ends suffice for the inverse powers of degree three, five and seven.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependRows

open Jet Dipole Rank DependLinear DependPath DependRoute Filter

set_option autoImplicit false
noncomputable section

variable {D A B X Y : ℝ → V}

theorem vector (h : Motion D) : Rational D :=
  (Rational.scalar h.fst).pair (Rational.scalar h.snd)

theorem product (h : Motion D) : Rational (fun t => outer (D t)) :=
  (Rational.scalar (h.fst.pow 2)).pair
    ((Rational.scalar (h.fst.mul h.snd)).pair (Rational.scalar (h.snd.pow 2)))

theorem mixed (h : Motion D) (w : V) : Rational (fun t => cross (D t) w) := by
  have a := Fraction.const w.1
  have b := Fraction.const w.2
  have two := Fraction.const 2
  exact (Rational.scalar ((two.mul h.fst).mul a)).pair
    ((Rational.scalar ((h.fst.mul b).add (h.snd.mul a))).pair
      (Rational.scalar ((two.mul h.snd).mul b)))

theorem inner (h : Motion D) (w : V) : Fraction (fun t => dot (D t) w) :=
  (h.fst.mul (Fraction.const _)).add (h.snd.mul (Fraction.const _))

theorem divide (h : Displacement D) {f : ℝ → ℝ} (a : Fraction f) (k : ℕ) :
    Fraction (fun t => f t / radius (D t) ^ k) :=
  a.div (h.dist.pow k) (h.away.mono (fun _ hn => pow_ne_zero _ hn))

theorem monopole (h : Displacement D) : Rational (fun t => atom (D t)) :=
  (Rational.smul (divide h (Fraction.const 1) 3) (vector h.toMotion)).pair
    (Rational.smul (divide h (Fraction.const 1) 5) (product h.toMotion))

theorem derivative (h : Displacement D) (w : V) : Rational (fun t => tangent (D t) w) := by
  have a := inner h.toMotion w
  exact ((Rational.smul (divide h (Fraction.const 1) 3) (Rational.const w)).sub
      (Rational.smul (divide h ((Fraction.const 3).mul a) 5) (vector h.toMotion))).pair
    ((Rational.smul (divide h (Fraction.const 1) 5) (mixed h.toMotion w)).sub
      (Rational.smul (divide h ((Fraction.const 5).mul a) 7) (product h.toMotion)))

theorem all (ax : Displacement (fun t => A t - X t))
    (ay : Displacement (fun t => A t - Y t)) (bx : Displacement (fun t => B t - X t))
    (by' : Displacement (fun t => B t - Y t)) (i : Fin 8) :
    Rational (fun t => rows (X t) (Y t) (A t) (B t) i) := by
  fin_cases i
  · exact (monopole ax).pair (monopole ay)
  · exact (monopole bx).pair (monopole by')
  · exact Rational.const (Far.uniform (1,0))
  · exact Rational.const (Far.uniform (0,1))
  · exact (derivative ax (1,0)).pair (derivative ay (1,0))
  · exact (derivative ax (0,1)).pair (derivative ay (0,1))
  · exact (derivative bx (1,0)).pair (derivative by' (1,0))
  exact (derivative bx (0,1)).pair (derivative by' (0,1))

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependRows
