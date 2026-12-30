import Max.Hypotheses.PolyMax.Offplane.Split.Derivatives
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeSplitBallError

/-! # A rational validator for maxima with unknown coordinates

All sites, strengths and certificate entries are rational. The reference
distances at the proposed centre may have nonzero rational errors. The test
bounds both field components and verifies two principal minors after adding
a curvature margin and the sum of all Hessian errors to the diagonal.

An accepted disk contains a strict nondegenerate planar maximum in its
interior. Even among all equilibria on the closed planar disk it is unique.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeSplitBallCheck

open Challenge Electrostatics Offplane.Split Chart Derivatives Finset
open RidgeSplitBall RidgeSplitBallError
open scoped RealInnerProductSpace

set_option autoImplicit false

variable {n : ℕ} {p : Fin n → Point} {q : Fin n → ℚ}

/-- Rational certificate for a maximum in a prescribed disk. -/
structure Data (n : ℕ) where
  x : Point
  r : ℚ
  m : ℚ
  d : Fin n → ℚ
  t : Fin n → ℚ

variable {a : Data n}

def fieldSlack (q : Fin n → ℚ) (a : Data n) :=
  ∑ i, |q i| * (3 * a.t i / (a.d i - (a.t i + a.r)) ^ 3)

def hessianSlack (q : Fin n → ℚ) (a : Data n) :=
  ∑ i, |q i| * (30 * (a.t i + a.r) / (a.d i - (a.t i + a.r)) ^ 4)

/-- Squared-distance comparisons for all the error bars. -/
def distances (p : Fin n → Point) (a : Data n) : Prop :=
  ∀ i, 0 ≤ a.t i ∧ a.t i + a.r < a.d i ∧
    (a.d i - a.t i) ^ 2 ≤ squared a.x (p i) ∧ squared a.x (p i) ≤ (a.d i + a.t i) ^ 2

/-- The field test is strict. The Hessian still has the positive margin m
after the error term, so a weak determinant test suffices. -/
def valid (p : Fin n → Point) (q : Fin n → ℚ) (a : Data n) : Prop :=
  let D := a.m + hessianSlack q a
  0 < a.r ∧ 0 < a.m ∧ distances p a ∧
    |gx p q a.x a.d| + |gy p q a.x a.d| + fieldSlack q a < a.m * a.r ∧
    xx p q a.x a.d + D < 0 ∧
    xy p q a.x a.d ^ 2 ≤ (xx p q a.x a.d + D) * (yy p q a.x a.d + D)

noncomputable section

/-- The sign of each distance comparison is retained when passing to reals. -/
theorem fit (hr : 0 < a.r) (h : distances p a) :
    Fit (sites p) (embed a.x) (charges a.d) (charges a.t) a.r := by
  refine ⟨by exact_mod_cast hr,fun i => ?_,fun i => ?_⟩
  · unfold charges
    exact_mod_cast (h i).2.1
  obtain ⟨ht,gap,lo,hi⟩ := h i
  have z : dist (embed a.x) (sites p i) ^ 2 = (squared a.x (p i) : ℝ) := by
    rw [dist_eq_norm,norm_sq]
    simp [sites,embed,squared]
  unfold charges
  apply abs_le.mpr
  constructor
  · have le : (a.d i : ℝ) - a.t i ≤ dist (embed a.x) (sites p i) := by
      have pos : (a.t i : ℝ) < a.d i := by exact_mod_cast (by linarith : a.t i < a.d i)
      rw [← sq_le_sq₀ (sub_nonneg.mpr pos.le) dist_nonneg,z]
      exact_mod_cast lo
    linarith only [le]
  · have le : dist (embed a.x) (sites p i) ≤ (a.d i : ℝ) + a.t i := by
      have pos : (0 : ℝ) ≤ (a.d i : ℝ) + a.t i := by
        exact_mod_cast (by linarith : 0 ≤ a.d i + a.t i)
      rw [← sq_le_sq₀ dist_nonneg pos,z]
      exact_mod_cast hi
    linarith only [le]

private theorem force_eq (p : Fin n → Point) (q : Fin n → ℚ) (a : Data n) :
    force (sites p) (charges q) (embed a.x) (charges a.d) =
      -embed (gx p q a.x a.d,gy p q a.x a.d) := by
  have inner (u : Space) :
      ⟪force (sites p) (charges q) (embed a.x) (charges a.d),u⟫ =
      ⟪-embed (gx p q a.x a.d,gy p q a.x a.d),u⟫ := by
    rw [show -embed (gx p q a.x a.d,gy p q a.x a.d) =
        embed (0,0) - embed (gx p q a.x a.d,gy p q a.x a.d) from by
          rw [show embed (0,0) = 0 by ext i; fin_cases i <;> simp [embed],zero_sub],
      linear]
    simp only [force,sum_inner,real_inner_smul_left,sites,Function.comp_apply,linear,
      gx,gy,charges,dx,dy]
    push_cast
    simp only [zero_sub,← sum_neg_distrib,sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  exact ext_inner_right ℝ inner

private theorem force_le (p : Fin n → Point) (q : Fin n → ℚ) (a : Data n) :
    ‖force (sites p) (charges q) (embed a.x) (charges a.d)‖ ≤
      ((|gx p q a.x a.d| + |gy p q a.x a.d| : ℚ) : ℝ) := by
  rw [force_eq,norm_neg]
  push_cast
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),norm_sq]
  simp [embed]
  nlinarith [abs_mul_abs_self (gx p q a.x a.d : ℝ),
    abs_mul_abs_self (gy p q a.x a.d : ℝ),
    mul_nonneg (abs_nonneg (gx p q a.x a.d : ℝ)) (abs_nonneg (gy p q a.x a.d : ℝ))]

theorem form_eq (q : Fin n → ℚ) (h : Fit (sites p) (embed a.x)
    (charges a.d) (charges a.t) a.r) {u : Space} (hu : ⟪normal,u⟫ = 0) :
    form (sites p) (charges q) (embed a.x) (charges a.d) u =
      (xx p q a.x a.d : ℝ) * u 0 ^ 2 + (xy p q a.x a.d : ℝ) * (2 * u 0 * u 1) +
        (yy p q a.x a.d : ℝ) * u 1 ^ 2 := by
  rw [vertical] at hu
  simp only [form,sites,Function.comp_apply,linear,norm_sq,hu,zero_pow (by decide : 2 ≠ 0),
    add_zero,xx,xy,yy,charges,dx,dy]
  push_cast
  simp only [sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hd : 0 < (a.d i : ℝ) := h.positive i
  field_simp
  ring

private theorem binary {A B C D x y : ℝ} (first : A + D < 0)
    (det : B ^ 2 ≤ (A + D) * (C + D)) :
    A*x^2 + B*(2*x*y) + C*y^2 ≤ -D*(x^2+y^2) := by
  have pos := add_nonneg (sq_nonneg ((A+D)*x+B*y))
    (mul_nonneg (sub_nonneg.mpr det) (sq_nonneg y))
  apply le_of_mul_le_mul_left _ (neg_pos.mpr first)
  linarith only [pos]

/-- The kernel-checked rational comparisons certify a genuine maximum.
The uniqueness claim includes the boundary of the planar disk. -/
theorem sound (h : valid p q a) :
    (∃ Y, dist Y (embed a.x) < a.r ∧
      Peak.Maximum (sites p) (charges q) normal 0 Y) ∧
    (disk normal 0 (embed a.x) a.r ∩ equilibria (charges q) (sites p)).Subsingleton := by
  obtain ⟨hr,hm,hd,small,first,det⟩ := h
  have f := fit hr hd
  refine certify unit (fun i => flat (p i)) (flat a.x) f (m := a.m)
    (by exact_mod_cast hm) ?_ ?_
  · have eq : forceError (charges q) (charges a.d) (charges a.t) a.r =
        (fieldSlack q a : ℝ) := by
      simp only [forceError,charges,fieldSlack]
      push_cast
      rfl
    rw [eq]
    exact lt_of_le_of_lt (add_le_add_left (force_le p q a) _) (by exact_mod_cast small)
  · intro u hu
    have eq : formError (charges q) (charges a.d) (charges a.t) a.r =
        (hessianSlack q a : ℝ) := by
      simp only [formError,charges,hessianSlack]
      push_cast
      rfl
    rw [form_eq q f hu,eq,norm_sq,(vertical u).symm.trans hu,zero_pow (by decide : 2 ≠ 0),add_zero]
    exact binary (by exact_mod_cast first) (by exact_mod_cast det)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeSplitBallCheck
