import Max.Hypotheses.Electrostatics.CommonCap

/-! # The last two real samples in the reflection argument

Analytic continuation is an input here. The scalar estimates use
2 cosh((τ-h)/2) ≤ 3, exp((τ-u)/2) ≥ 1 and tail and relative error
at most 1/8. The common exponential factor k must be retained.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.CommonCap

open Lean.Grind Std
open Lean.Grind.OrderedRing

set_option autoImplicit false

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- For a = A(h) and b = A(h/J), the two error bounds force
14a ≤ 75b. No estimate from above on k = exp(τ/2) is needed. -/
theorem sample_ratio {k a b : R} (hk : 1 ≤ k) (ha : 0 ≤ a)
    (large : 8*k*a ≤ 8*3 + (1+a)) (small : 8 ≤ 8*k*b + 1 + (1+b)) :
    14*a ≤ 75*b := by
  have := mul_le_mul_of_nonneg_right hk ha
  have := mul_le_mul_of_nonneg_left large (show 0 ≤ 8*k+1 by grind)
  have := mul_le_mul_of_nonneg_left small (show 0 ≤ 8*k-1 by grind)
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (show 0 < 8*k+1 by grind)).mp
  grind

/-- Pointwise comparison of the kernels on the active support suffices.
J = 11 already contradicts the two sample inequalities. -/
theorem incompatible_samples {l : List (Atom R)} (weights : ∀ p ∈ l, 0 ≤ p.weight)
    (f g : R → R → R) (pos : ∀ p ∈ l, 0 < p.weight → 0 ≤ f p.radius p.height)
    (comparison : ∀ p ∈ l, 0 < p.weight → 11*g p.radius p.height ≤ 2*f p.radius p.height)
    {k : R} (hk : 1 ≤ k)
    (large : 8*k*moment f l ≤ 8*3 + (1+moment f l))
    (small : 8 ≤ 8*k*moment g l + 1 + (1+moment g l)) : False := by
  have ha := (moment_nonneg weights pos).1
  have ratio := sample_ratio hk ha large small
  have compare := (moment_nonneg (f := fun s x => 2*f s x - 11*g s x) weights
    (fun p hp hw => by have := comparison p hp hw; grind)).1
  have eq : moment (fun s x => 2*f s x - 11*g s x) l = 2*moment f l - 11*moment g l := by
    clear weights pos comparison large small ha ratio compare
    induction l with
    | nil => simp only [moment]; grind
    | cons p l ih => simp only [moment]; grind
  rw [eq] at compare
  have zero : moment g l = 0 := by grind
  rw [zero] at small
  grind

/-- Sharpness only for the scalar relaxation. These numbers make no
claim about existence of an analytic transform or a positive completion. -/
theorem scalar_contact :
    let k : Rat := 1
    let a : Rat := 25/7
    let b : Rat := 2/3
    1 ≤ k ∧ 0 < a ∧ 0 < b ∧ 8*k*a = 8*3 + (1+a) ∧ 8 = 8*k*b + 1 + (1+b) ∧
      14*a = 75*b ∧ 10*b ≤ 2*a := by
  decide +kernel

/-- If the Gaussian comparison bounds the inner first row below by
(N−3)/6 times the outer mass, cancellation fails for N ≥ 10 even
when the outer heights may reach the north pole. -/
theorem gaussian_noncompletion {outer inner : List (Atom R)} {N : R}
    (large : 10 ≤ N) (weights : ∀ p ∈ outer, 0 ≤ p.weight)
    (support : ∀ p ∈ outer, 0 < p.weight → p.radius = 1 ∧ -1 ≤ p.height)
    (mass : 0 < moment (fun _ _ => 1) outer)
    (comparison : (N-3)*moment (fun _ _ => 1) outer ≤ 6*moment first inner) :
    0 < moment first outer + moment first inner := by
  have low := (moment_nonneg (f := fun s x => 1 + first s x) weights (by
    intro p hp hw
    obtain ⟨hs, hx⟩ := support p hp hw
    rw [first, hs]
    grind)).1
  have eq : moment (fun s x => 1 + first s x) outer =
      moment (fun _ _ => 1) outer + moment first outer := by
    clear weights support mass comparison low
    induction outer with
    | nil => simp only [moment]; grind
    | cons p l ih => simp only [moment]; grind
  have := mul_le_mul_of_nonneg_right large (Preorder.le_of_lt mass)
  grind

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.CommonCap
