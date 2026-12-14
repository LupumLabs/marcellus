import Mhd.Kyp.Hall.Locality.ContactFullForm

/-!
# The two harmonic states force four further equations

In the extra six entries of a symmetric offset, the harmonic tests kill
two entries by squares. Mixed tests kill two more. The two survivors
are the squared terms in the complementary coordinates.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact
noncomputable section

open FirstMode

def compressed (s t k y e α β : ℝ) : Prop :=
  NonnegPair (first s k e-α^2) (α*(s*y-1-e)+β*(1-e)) (second s t k y e-β^2)

variable {s t k y e a b m n α β : ℝ}

private theorem vanish_extra (hs : 0 < s)
    (h : ∀ X Y R Z, 0 ≤ first s k e*R^2 + second s t k y e*Z^2 +
      shape s t y e a b m n α β X Y R Z) : a = 0 ∧ b = 0 ∧ m = 0 ∧ n = 0 := by
  unfold shape at h
  have hm : m = 0 := by
    apply sq_eq_zero_iff.mp
    linarith only [h 1 0 0 0,sq_nonneg m]
  have hn : n = 0 := by
    apply sq_eq_zero_iff.mp
    linarith only [h 0 1 0 0,sq_nonneg n]
  subst m n
  have ha : a = 0 := by
    have hd := discrim_le_zero (a := (0:ℝ)) (b := -2*s*a)
      (c := second s t k y e-β^2) fun x => by linarith only [h x 0 0 1]
    unfold discrim at hd
    have hz : -2*s*a = 0 := sq_eq_zero_iff.mp (by linarith only [hd,sq_nonneg (-2*s*a)])
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) hs.ne')
  subst a
  exact ⟨rfl,by linarith only [h 1 1 0 0,h 1 (-1) 0 0],rfl,rfl⟩

theorem kernel (hs : 0 < s) :
    (∀ X Y R Z, 0 ≤ first s k e*R^2 + second s t k y e*Z^2 +
      shape s t y e a b m n α β X Y R Z) ↔
    a = 0 ∧ b = 0 ∧ m = 0 ∧ n = 0 ∧ compressed s t k y e α β := by
  have he (X Y R Z : ℝ) :
      first s k e*R^2 + second s t k y e*Z^2 + shape s t y e 0 0 0 0 α β X Y R Z =
        (first s k e-α^2)*R^2 + 2*(α*(s*y-1-e)+β*(1-e))*R*Z +
          (second s t k y e-β^2)*Z^2 := by
    unfold shape
    ring
  constructor
  · intro h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := vanish_extra hs h
    refine ⟨rfl,rfl,rfl,rfl,pair_iff.mp ?_⟩
    intro R Z
    rw [Modal.pair,← he 0 0 R Z]
    exact h _ _ _ _
  rintro ⟨rfl,rfl,rfl,rfl,h⟩ X Y R Z
  rw [he]
  exact pair_iff.mpr h R Z

end
end Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact
