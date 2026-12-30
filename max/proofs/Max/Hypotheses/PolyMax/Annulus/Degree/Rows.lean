import Max.Hypotheses.PolyMax.Annulus.Degree.Budget
import Max.Hypotheses.PolyMax.Bidegree.Complex.Extension

/-! # Real bidegrees of the complex force and distance rows -/

namespace Max.Hypotheses.PolyMax.Annulus.Lift

open Bidegree.Complexification
open Bidegree (level right left_mem right_mem constant)

set_option autoImplicit false

noncomputable section

variable {n : ℕ}

private abbrev Input (n : ℕ) := Bidegree.Point (Fin 3) (Fin n)

private theorem power {d : Bidegree.Degree} {f : Input n → ℝ} (hf : f ∈ level _ _ d) (k : ℕ) :
    (fun x => f x ^ k) ∈ level _ _ (k • d) := by
  rw [show (fun x => f x ^ k) = f^k by funext x; rw [Pi.pow_apply]]
  exact Bidegree.pow hf k

private theorem sum {ι : Type} [Fintype ι] {d : Bidegree.Degree}
    (f : ι → Input n → ℝ) (h : ∀ i, f i ∈ level _ _ d) :
    (fun x => ∑ i, f i x) ∈ level _ _ d := by
  rw [show (fun x => ∑ i, f i x) = ∑ i, f i by funext x; rw [Finset.sum_apply]]
  exact Submodule.sum_mem _ fun i _ => h i

private theorem product {a b d : Bidegree.Degree} {f g : Input n → ℝ}
    (hf : f ∈ level _ _ a) (hg : g ∈ level _ _ b) (eq : a+b = d) :
    (fun x => f x * g x) ∈ level _ _ d := by
  subst d
  exact Bidegree.mul hf hg

private theorem force (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin 3) :
    (fun x : Input n => ∑ i, q i * (x.2 i)^3 * (x.1 j - p i j)) ∈
      level (Fin 3) (Fin n) (1,3) := by
  refine sum (fun i x => q i * (x.2 i)^3 * (x.1 j - p i j)) fun i => ?_
  have e : (fun x : Input n => x.1 j - p i j) ∈ level _ _ (1,0) :=
    Submodule.sub_mem _ (left_mem j) (constant _ _)
  have u : (fun x : Input n => (x.2 i)^3) ∈ level _ _ (0,3) := by
    simpa only [show 3 • ((0,1) : Bidegree.Degree) = (0,3) by decide, right] using
      power (right_mem (α := Fin 3) i) 3
  have scaled : (fun x : Input n => q i * (x.2 i)^3) ∈ level _ _ (0,3) :=
    (level _ _ _).smul_mem (q i) u
  exact product scaled e (by decide)

private def constraint (p : Fin n → Space) (i : Fin n) (x : Input n) : ℝ :=
  (x.2 i)^2 * (∑ j, (x.1 j - p i j)^2) - 1

private theorem constraint_mem (p : Fin n → Space) (i : Fin n) :
    constraint p i ∈ level _ _ (2,2) := by
  have d : (fun x : Input n => ∑ j, (x.1 j - p i j)^2) ∈ level _ _ (2,0) := by
    refine sum (fun j x => (x.1 j - p i j)^2) fun j => ?_
    have e : (fun x : Input n => x.1 j - p i j) ∈ level _ _ (1,0) :=
      Submodule.sub_mem _ (left_mem j) (constant _ _)
    simpa only [show 2 • ((1,0) : Bidegree.Degree) = (2,0) by decide] using power e 2
  have u : (fun x : Input n => (x.2 i)^2) ∈ level _ _ (0,2) := by
    simpa only [show 2 • ((0,1) : Bidegree.Degree) = (0,2) by decide, right] using
      power (right_mem (α := Fin 3) i) 2
  exact (level _ _ (2,2)).sub_mem (product u d (by decide)) (constant 1 _)

private theorem real_constraint (p : Fin n → Space) (a : Fin n → ℂ) (i : Fin n) (x : Input n) :
    system p a (embed x) (.inr i) = constraint p i x := by
  simp only [system, embed, Sum.elim_inr, Sum.elim_inl, quad, Function.comp_apply, constraint,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one,
    Complex.ofReal_sum]

private theorem term (p : Fin n → Space) (a : Fin n → ℂ) (j : Fin 3) (x : Input n) :
    system p a (embed x) (.inl j) =
      ∑ i, a i * ((x.2 i : ℂ)^3) * ↑(x.1 j - p i j) := by
  simp only [system, embed, Sum.elim_inr, Sum.elim_inl, Complex.ofReal_sub]

theorem real_degree (p : Fin n → Space) (a : Fin n → ℂ) (j : Coord n) :
    (fun x => (system p a (embed x) j).re) ∈ level _ _ (degrees j) := by
  cases j with
  | inl j =>
    simp only [term, Complex.re_sum, ← Complex.ofReal_pow, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact force p (fun i => (a i).re) j
  | inr i =>
    simp only [real_constraint, Complex.ofReal_re]
    exact constraint_mem p i

theorem imag_degree (p : Fin n → Space) (a : Fin n → ℂ) (j : Coord n) :
    (fun x => (system p a (embed x) j).im) ∈ level _ _ (degrees j) := by
  cases j with
  | inl j =>
    simp only [term, Complex.im_sum, ← Complex.ofReal_pow, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, sub_zero]
    exact force p (fun i => (a i).im) j
  | inr i =>
    simp only [real_constraint, Complex.ofReal_im]
    exact constant _ _

end

end Max.Hypotheses.PolyMax.Annulus.Lift
