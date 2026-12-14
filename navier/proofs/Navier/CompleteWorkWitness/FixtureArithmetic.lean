import Navier.Semantics.FreeSurfaceTriadScalingMoments

/-! Concrete regression arithmetic only. Keeping these closed kernel
calculations independent of the Aeneas environment bounds compiler memory. -/
namespace Navier.CompleteWorkWitness.FixtureArithmetic
open Navier.Semantics
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 4096

def h : ℕ:=2^48

def bilinear (p q : FreeSurfaceTriadScaling.Polynomial) : ℤ :=
  ∑ t,∑ d,∑ u,∑ e,p t d*q u e*(151200/FreeSurfaceTriadScaling.momentDenominator t d u e:ℕ)

def candidate (a : FreeSurfaceTriadScaling.Coeff) (D n d : ℕ) (i j : Fin 3) (m : Fin 6) : FreeSurfaceTriadScaling.Polynomial :=
  if (i=2 ∨ j=2) ∧ ¬(i=2 ∧ j=2) then FreeSurfaceTriadScaling.sineNum a D n d i j m
  else FreeSurfaceTriadScaling.cosineNum a D n d i j m

def trace (a : FreeSurfaceTriadScaling.Coeff) (D n d : ℕ) : ℤ :=
  ∑ m,FreeSurfaceTriadScaling.squareMomentNum (FreeSurfaceTriadScaling.cosineNum a D n d 2 2 m)

def denominator (D d : ℕ) : ℕ:=(FreeSurfaceTriadScaling.tensorDen D d)^2*d*(12*151200)*h^2

def upper (a : FreeSurfaceTriadScaling.Coeff) (D n d : ℕ) : ℕ :=
  (3*((FreeSurfaceTriadScaling.completeMomentNum a D n d).natAbs*n:ℤ)-trace a D n d*(n:ℤ)).toNat*h^2

def shear : FreeSurfaceTriadScaling.Coeff:=![1,0,0]
def interacting : FreeSurfaceTriadScaling.Coeff:=![10,10,0]

def test (i j : Fin 3) (m : Fin 6) (t : Fin 3) (d : Fin 5) : ℤ :=
  if m=0 ∧ t=1 ∧ (((i=0 ∧ j=1) ∨ (i=1 ∧ j=0)) ∧ d=1 ∨
      ((i=1 ∧ j=2) ∨ (i=2 ∧ j=1)) ∧ d=0) then h/2 else 0

def action : ℤ:=∑ m,∑ i,∑ j,bilinear (candidate shear 1 1 8 i j m) (test i j m)
def strain : ℤ:=∑ m,∑ i,∑ j,bilinear (test i j m) (test i j m)
def lower : ℕ:=(-(2*(h:ℤ)*action+(FreeSurfaceTriadScaling.tensorDen 1 8:ℤ)*strain)).toNat*
  FreeSurfaceTriadScaling.tensorDen 1 8*3

theorem shear_upper : (upper shear 1 1 8:ℚ)/(denominator 1 8:ℚ)=41/720 := by decide +kernel

theorem shear_lower : (lower:ℚ)/(denominator 1 8:ℚ)=1/144 := by decide +kernel

theorem nonlinear_upper : (upper interacting 100 1 10:ℚ)/(denominator 100 10:ℚ)=
    3265616527478917/340200000000000000 := by decide +kernel

end Navier.CompleteWorkWitness.FixtureArithmetic
