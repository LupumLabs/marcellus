import Max.Hypotheses.PolyMax.Scratch.Diagonal.Stability

/-! # A computable approximation test on root clusters

For each pair of observations we sum the sitewise errors after the
Cayley shifts. The residual has a factor from each end, so a single
shift hitting either observed radius removes that site's error. The
estimate includes displacements and strengths with their physical
units. No separation between radii or between sites is required.

The open problem is to choose shifts with small total cost uniformly
on roots where the Jacobian determinant may be extremely small.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.Residual

open Finset Electrostatics Coordinates Secant Cayley

set_option autoImplicit false
noncomputable section

variable {a b : Space} {L : List ℝ}

/-- A bound for the error of every entry of one unit-strength summand. -/
def unitCost (L : List ℝ) (r s : ℝ) :=
  |remainder L r * remainder L s| * (r+s) / (2*r^2*s^2)

theorem atom_error (ha : a ≠ 0) (hb : b ≠ 0) (h : positive L) (i j : Index) :
    |entry (coefficient L) a b i j - entry slope a b i j| ≤ unitCost L ‖a‖ ‖b‖ := by
  have hr := norm_pos_iff.mpr ha
  have hs := norm_pos_iff.mpr hb
  have coord (k : Index) : |(a+b) k| ≤ ‖a‖+‖b‖ := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans (norm_add_le _ _)
  rw [entry,entry,sub_sub_sub_cancel_left,abs_sub_comm,← sub_mul,coefficient_error h hr hs,
    abs_mul,abs_mul,abs_div,abs_of_pos (by positivity : 0 < 2*‖a‖^2*‖b‖^2*(‖a‖+‖b‖))]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (coord i) (coord j)
    (abs_nonneg _) (by positivity)) (by positivity)).trans_eq ?_
  unfold unitCost
  field_simp

variable {I J : Type*} [Fintype I] {p : I → Space} {q : I → ℝ}
  {x y : Space} {shifts : I → List ℝ}

def cost (p : I → Space) (q : I → ℝ) (shifts : I → List ℝ) (x y : Space) :=
  ∑ t, |q t| * unitCost (shifts t) ‖x-p t‖ ‖y-p t‖

def loss (p : I → Space) (q : I → ℝ) (shifts : I → List ℝ) (x y : Space) :=
  18 * cost p q shifts x y *
    (Stability.size (assemble p q (fun _ => slope) x y) + cost p q shifts x y)^2

theorem bound (hx : ∀ t, x ≠ p t) (hy : ∀ t, y ≠ p t)
    (pos : ∀ t, positive (shifts t)) (q : I → ℝ) :
    |(trial p q shifts x y).det - (B p q x y).det| ≤ loss p q shifts x y := by
  rw [← true_det]
  apply Stability.perturb
  intro i j
  rw [trial,assemble,assemble,Matrix.of_apply,Matrix.of_apply,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left
    (atom_error (sub_ne_zero.mpr (hx t)) (sub_ne_zero.mpr (hy t)) (pos t) i j)
    (abs_nonneg _)

variable {z : J → Space} {d : ℕ}

theorem test (roots : ∀ i, Equilibrium p q (z i)) (pos : ∀ t, positive (shifts t))
    (lengths : ∀ t, (shifts t).length ≤ d)
    (small : ∀ i j, ((budget (Fintype.card I) d : ℝ) + 1) * loss p q shifts (z i) (z j) <
      |(fderiv ℝ (field p q) (z i)).det|) :
    Approximate.Within p q z (budget (Fintype.card I) d) := by
  refine ⟨fun _ _ => 1,_,Separation.precomp (trial_size p q lengths) z z,?_⟩
  intro i j
  rw [one_mul,one_mul]
  exact (mul_le_mul_of_nonneg_left (bound (roots i).1 (roots j).1 pos q)
    (by positivity)).trans_lt (small i j)

theorem count [Fintype J] (inj : Function.Injective z)
    (roots : ∀ i, Equilibrium p q (z i)) (pos : ∀ t, positive (shifts t))
    (lengths : ∀ t, (shifts t).length ≤ d)
    (small : ∀ i j, ((budget (Fintype.card I) d : ℝ) + 1) * loss p q shifts (z i) (z j) <
      |(fderiv ℝ (field p q) (z i)).det|) :
    Fintype.card J ≤ budget (Fintype.card I) d :=
  Approximate.count inj roots (test roots pos lengths small)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.Residual
