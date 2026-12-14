import Mathlib.Data.Real.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A two-variable form paying for one square

The division-free weak test also handles rank loss. On the interior
the required budget is the charge divided by the determinant.
-/

namespace Mhd.Certificates
noncomputable section

/-- Compare (p x + q y)² to a multiple of a x² + 2 b x y + c y². -/
structure RankOneBudget where
  a : ℝ
  b : ℝ
  c : ℝ
  p : ℝ
  q : ℝ

namespace RankOneBudget

variable (A : RankOneBudget) {t : ℝ}

def det := A.a*A.c-A.b^2

def charge := A.c*A.p^2-2*A.b*A.p*A.q+A.a*A.q^2

def Covered (t : ℝ) : Prop :=
  A.p^2 ≤ t*A.a ∧ A.q^2 ≤ t*A.c ∧ A.charge ≤ t*A.det

def Interior (t : ℝ) : Prop :=
  0 < A.a ∧ 0 < A.det ∧ A.charge < t*A.det

def residual (t x y : ℝ) :=
  t*(A.a*x^2+2*A.b*x*y+A.c*y^2)-(A.p*x+A.q*y)^2

/-- The lifted inequality is affine in the entries and the budget. -/
def lift (t x y z : ℝ) :=
  A.a*x^2+2*A.b*x*y+A.c*y^2+2*(A.p*x+A.q*y)*z+t*z^2

private theorem nonneg_iff {a b c : ℝ} :
    (∀ x y : ℝ, 0 ≤ a*x^2+2*b*x*y+c*y^2) ↔ 0 ≤ a ∧ 0 ≤ c ∧ b^2 ≤ a*c := by
  constructor
  · intro h
    have hd := discrim_le_zero (a := a) (b := 2*b) (c := c) (fun x => by
      simpa only [one_pow,mul_one,sq] using h x 1)
    unfold discrim at hd
    exact ⟨by simpa using h 1 0,by simpa using h 0 1,by linarith only [hd]⟩
  rintro ⟨ha,hc,hb⟩ x y
  rcases ha.eq_or_lt with h|h
  · have e : b = 0 := by
      rw [← h,zero_mul] at hb
      exact sq_eq_zero_iff.mp (le_antisymm hb (sq_nonneg _))
    rw [← h,e]
    simpa using mul_nonneg hc (sq_nonneg y)
  apply nonneg_of_mul_nonneg_right _ h
  linarith only [sq_nonneg (a*x+b*y),mul_le_mul_of_nonneg_right hb (sq_nonneg y)]

private theorem pos_iff {a b c : ℝ} :
    (∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → 0 < a*x^2+2*b*x*y+c*y^2) ↔ 0 < a ∧ b^2 < a*c := by
  constructor
  · intro h
    have ha : 0 < a := by simpa using h 1 0 (.inl one_ne_zero)
    refine ⟨ha,lt_of_mul_lt_mul_left ?_ ha.le⟩
    linarith only [h (-b) a (.inr ha.ne')]
  rintro ⟨ha,hb⟩ x y h
  by_cases hy : y = 0
  · have hx := h.resolve_right (not_not.mpr hy)
    simpa [hy] using mul_pos ha (sq_pos_of_ne_zero hx)
  apply pos_of_mul_pos_right _ ha.le
  linarith only [sq_nonneg (a*x+b*y),mul_lt_mul_of_pos_right hb (sq_pos_of_ne_zero hy)]

private theorem expand (t x y : ℝ) :
    A.residual t x y = (t*A.a-A.p^2)*x^2+2*(t*A.b-A.p*A.q)*x*y+(t*A.c-A.q^2)*y^2 := by
  unfold residual
  ring

private theorem determinant (t : ℝ) :
    (t*A.a-A.p^2)*(t*A.c-A.q^2)-(t*A.b-A.p*A.q)^2 = t*(t*A.det-A.charge) := by
  unfold det charge
  ring

theorem covered_iff (ht : 0 < t) : A.Covered t ↔ ∀ x y, 0 ≤ A.residual t x y := by
  simp only [expand,nonneg_iff,Covered,sub_nonneg]
  rw [← sub_nonneg (b := (t*A.b-A.p*A.q)^2),determinant,mul_nonneg_iff_of_pos_left ht,
    sub_nonneg]

theorem interior_iff (ht : 0 < t) :
    A.Interior t ↔ ∀ x y, x ≠ 0 ∨ y ≠ 0 → 0 < A.residual t x y := by
  simp only [expand,pos_iff,Interior]
  rw [← sub_pos (b := (t*A.b-A.p*A.q)^2),determinant,mul_pos_iff_of_pos_left ht,
    sub_pos (b := A.charge)]
  constructor
  · rintro ⟨ha,hd,hc⟩
    refine ⟨pos_of_mul_pos_right (a := A.det) ?_ hd.le,hc⟩
    have h := mul_lt_mul_of_pos_left hc ha
    unfold det charge at *
    linarith only [h,sq_nonneg (A.a*A.q-A.b*A.p)]
  rintro ⟨hp,hc⟩
  have ha : 0 < A.a := pos_of_mul_pos_right (by linarith only [hp,sq_nonneg A.p]) ht.le
  refine ⟨ha,pos_of_mul_pos_right (a := t*A.a-A.p^2) ?_ hp.le,hc⟩
  have h := mul_lt_mul_of_pos_left hc ha
  unfold det charge at *
  linarith only [h,sq_nonneg (A.a*A.q-A.b*A.p)]

/-- Exact threshold on forms admitting a positive budget. Keeping the
diagonal ratios handles a singular base with a nonzero charge vector. -/
def price := max (A.p^2/A.a) (max (A.q^2/A.c) (A.charge/A.det))

private theorem ratio {x y r : ℝ} (hy : 0 ≤ y) (h : x ≤ r*y) (ht : 0 ≤ t) :
    x ≤ t*y ↔ x/y ≤ t := by
  rcases hy.eq_or_lt with e|e
  · rw [← e,mul_zero] at h
    simp [← e,h,ht]
  exact (div_le_iff₀ e).symm

theorem price_iff {r : ℝ} (hr : 0 < r) (h : A.Covered r) (ht : 0 < t) :
    A.Covered t ↔ A.price ≤ t := by
  have hf : ∀ x y, 0 ≤ A.a*x^2+2*A.b*x*y+A.c*y^2 := by
    intro x y
    apply nonneg_of_mul_nonneg_right _ hr
    exact (sq_nonneg _).trans (sub_nonneg.mp ((A.covered_iff hr).mp h x y))
  obtain ⟨ha,hc,hd⟩ := nonneg_iff.mp hf
  rw [Covered,price,max_le_iff,max_le_iff,ratio ha h.1 ht.le,ratio hc h.2.1 ht.le,
    ratio (show 0 ≤ A.det from sub_nonneg.mpr hd) h.2.2 ht.le]

theorem interior_price (ht : 0 < t) :
    A.Interior t ↔ 0 < A.a ∧ 0 < A.det ∧ A.price < t := by
  rw [price,max_lt_iff,max_lt_iff]
  constructor
  · intro h
    have hq := (A.interior_iff ht).mp h
    have hp := hq 1 0 (.inl one_ne_zero)
    have hv := hq 0 1 (.inr one_ne_zero)
    simp [residual] at hp hv
    have hc : 0 < A.c := pos_of_mul_pos_right (by linarith only [hv,sq_nonneg A.q]) ht.le
    exact ⟨h.1,h.2.1,(div_lt_iff₀ h.1).mpr hp,
      (div_lt_iff₀ hc).mpr hv,(div_lt_iff₀ h.2.1).mpr h.2.2⟩
  rintro ⟨ha,hd,_,_,hq⟩
  exact ⟨ha,hd,(div_lt_iff₀ hd).mp hq⟩

theorem Interior.covered {A : RankOneBudget} (h : A.Interior t) (ht : 0 < t) : A.Covered t := by
  rw [A.covered_iff ht]
  intro x y
  by_cases e : x ≠ 0 ∨ y ≠ 0
  · exact ((A.interior_iff ht).mp h x y e).le
  push Not at e
  simp [residual,e.1,e.2]

private theorem square (t x y z : ℝ) :
    t*A.lift t x y z = A.residual t x y + (A.p*x+A.q*y+t*z)^2 := by
  unfold lift residual
  ring

private theorem minimum (ht : 0 < t) (x y : ℝ) :
    t*A.lift t x y (-(A.p*x+A.q*y)/t) = A.residual t x y := by
  rw [square,mul_div_cancel₀ _ ht.ne',add_neg_cancel]
  ring

theorem covered_iff_lift (ht : 0 < t) : A.Covered t ↔ ∀ x y z, 0 ≤ A.lift t x y z := by
  rw [covered_iff _ ht]
  constructor
  · intro h x y z
    apply nonneg_of_mul_nonneg_right _ ht
    rw [square]
    exact add_nonneg (h x y) (sq_nonneg _)
  intro h x y
  rw [← minimum _ ht]
  exact mul_nonneg ht.le (h _ _ _)

theorem interior_iff_lift (ht : 0 < t) :
    A.Interior t ↔ ∀ x y z, x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 → 0 < A.lift t x y z := by
  rw [interior_iff _ ht]
  constructor
  · intro h x y z hn
    by_cases hxy : x ≠ 0 ∨ y ≠ 0
    · apply pos_of_mul_pos_right _ ht.le
      rw [square]
      exact add_pos_of_pos_of_nonneg (h x y hxy) (sq_nonneg _)
    push Not at hxy
    simp [hxy.1,hxy.2] at hn
    simpa [lift,hxy.1,hxy.2] using mul_pos ht (sq_pos_of_ne_zero hn)
  intro h x y hxy
  rw [← minimum _ ht]
  exact mul_pos ht (h _ _ _ (or_assoc.mp (.inl hxy)))

end RankOneBudget
end
end Mhd.Certificates
