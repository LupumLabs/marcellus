import Max.Hypotheses.PolyMax.Scratch.Diagonal.Partial
import Max.Hypotheses.PolyMax.Scratch.Diagonal.Residual

/-! # Exact and hybrid certificates

With m exceptional labels we use the exact slope there and approximate
the other slopes independently. Rank costs only a single factor 2^m,
because the physical summands after the mean are rank one. Clearing on
all labels gives an explicit unconditional certificate with exponential
cost 2^n times a cubic polynomial. This bound alone does not improve the
known complex-degree estimate.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.Clearing

open Finset Electrostatics Coordinates Separation Secant Cayley
set_option autoImplicit false
noncomputable section

theorem scalar : Fits 3 (fun r s : ℝ => (|r|+|s|)*slope |r| |s|) := by
  let a (n : ℕ) (x : ℝ) := 1/|x|^n
  refine Separation.change (Separation.scale (1/2)
    (add (add (simple (a 1) (a 3)) (simple (a 2) (a 2))) (simple (a 3) (a 1))))
    fun r s => ?_
  by_cases hr : r = 0
  · simp [hr,a,Secant.slope]
  by_cases hs : s = 0
  · simp [hs,a,Secant.slope]
  have h := add_pos (abs_pos.mpr hr) (abs_pos.mpr hs)
  unfold a Secant.slope
  field_simp

variable {I J : Type*} [Fintype I] {p : I → Space} {q : I → ℝ}
  {E : Finset I} {L : I → List ℝ} {d : ℕ}

omit [Fintype I] in
theorem live (p : I → Space) (E : Finset I) (x : Roots.Domain p) :
    Partial.weight p E x.val x.val ≠ 0 :=
  prod_ne_zero_iff.mpr fun t _ => (add_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (x.property t)))
    (norm_pos_iff.mpr (sub_ne_zero.mpr (x.property t)))).ne'

theorem exact_budget (p : I → Space) (q : I → ℝ) :
    Roots.Certificate p q (Partial.budget (Fintype.card I) (Fintype.card I) 3) := by
  classical
  have h := Partial.fit p q (E := univ) (c := fun _ => slope) (d := 3)
    (fun t => by unfold Partial.radial; simpa only [mem_univ,if_true] using scalar) (by decide)
  rw [card_univ] at h
  let f := fun x : Roots.Domain p => x.val
  refine ⟨fun x y => Partial.weight p univ (f x) (f y),live p univ,
    Separation.change (precomp h f f) fun x y => ?_⟩
  rw [true_det]
  rfl

theorem uniform : Roots.Budget (fun n => Partial.budget n n 3) :=
  fun p q _ _ => exact_budget p q

theorem physical : Challenge.Bound (fun n => Partial.budget n n 3) :=
  Roots.physical uniform

variable [DecidableEq I]

def choose (E : Finset I) (L : I → List ℝ) (t : I) :=
  if t ∈ E then slope else coefficient (L t)

def mixed (p : I → Space) (q : I → ℝ) (E : Finset I) (L : I → List ℝ) :=
  assemble p q (choose E L)

theorem mixed_size (p : I → Space) (q : I → ℝ)
    (lengths : ∀ t ∉ E, (L t).length ≤ d) :
    Fits (Partial.budget (Fintype.card I) E.card (max 3 (2+d)))
      (fun x y => Partial.weight p E x y * (mixed p q E L x y).det) := by
  apply Partial.fit _ _ _ (by omega)
  intro t
  unfold Partial.radial
  by_cases h : t ∈ E
  · simp only [choose,if_pos h]
    exact enlarge scalar (le_max_left _ _)
  simp only [choose,if_neg h,one_mul]
  exact enlarge (precomp (coefficient_size (L t)) abs abs)
    ((Nat.add_le_add_left (lengths t h) 2).trans (le_max_right _ _))

def cost (p : I → Space) (q : I → ℝ) (E : Finset I) (L : I → List ℝ) (x y : Space) :=
  ∑ t, if t ∈ E then 0 else |q t| * Residual.unitCost (L t) ‖x-p t‖ ‖y-p t‖

def loss (p : I → Space) (q : I → ℝ) (E : Finset I) (L : I → List ℝ) (x y : Space) :=
  18 * cost p q E L x y *
    (Stability.size (assemble p q (fun _ => slope) x y) + cost p q E L x y)^2

theorem bound {x y : Space} (hx : ∀ t, x ≠ p t) (hy : ∀ t, y ≠ p t)
    (pos : ∀ t ∉ E, positive (L t)) (q : I → ℝ) :
    |(mixed p q E L x y).det - (B p q x y).det| ≤ loss p q E L x y := by
  rw [← true_det]
  apply Stability.perturb
  intro i j
  rw [mixed,assemble,assemble,Matrix.of_apply,Matrix.of_apply,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
  by_cases h : t ∈ E
  · simp [choose,h]
  rw [← mul_sub,abs_mul,choose,if_neg h,if_neg h]
  exact mul_le_mul_of_nonneg_left
    (Residual.atom_error (sub_ne_zero.mpr (hx t)) (sub_ne_zero.mpr (hy t)) (pos t h) i j)
    (abs_nonneg _)

/-- Only the labels outside E need approximation or length control.
The physical determinant at a root can have either sign. -/
theorem count [Fintype J] {z : J → Space} (inj : Function.Injective z)
    (roots : ∀ i, Equilibrium p q (z i))
    (pos : ∀ t ∉ E, positive (L t)) (lengths : ∀ t ∉ E, (L t).length ≤ d)
    (small : ∀ i j, ((Partial.budget (Fintype.card I) E.card (max 3 (2+d)) : ℝ) + 1) *
      (|Partial.weight p E (z i) (z j)| * loss p q E L (z i) (z j)) <
      |Partial.weight p E (z i) (z i) * (fderiv ℝ (field p q) (z i)).det|) :
    Fintype.card J ≤ Partial.budget (Fintype.card I) E.card (max 3 (2+d)) := by
  refine Approximate.count inj roots ⟨fun i j => Partial.weight p E (z i) (z j),_,
    precomp (mixed_size p q lengths) z z,?_⟩
  intro i j
  rw [← mul_sub,abs_mul]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (bound (roots i).1 (roots j).1 pos q) (abs_nonneg _))
    (by positivity)).trans_lt (small i j)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.Clearing
