import Mhd.Kyp.Hall.Locality.ContactBlocks

/-!
# Constructive storage at harmonic contact

The tilted minimum of the quartic produces a balanced witness with two
strictly positive complementary diagonals. The resulting storage entries
are rational functions of the contact parameters.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Envelope
noncomputable section

open FirstMode

variable {s l t g k : ℝ}

namespace Contact

def unit (s l : ℝ) := 8*l*s/15

theorem unit_pos (hs : 0 < s) (hl : 0 < l) : 0 < unit s l := by
  unfold unit
  positivity

private theorem pair_scale {d : ℝ} (hd : 0 < d) (a b c : ℝ) :
    NonnegPair (d*a) (d*b) (d*c) ↔ NonnegPair a b c := by
  unfold NonnegPair
  rw [mul_pow,show d*a*(d*c) = d^2*(a*c) by ring,
    mul_le_mul_iff_right₀ (sq_pos_of_pos hd),mul_nonneg_iff_of_pos_left hd,
    mul_nonneg_iff_of_pos_left hd]

theorem unscale (hs : 0 < s) (hl : 0 < l) (hg : g = scale s l)
    (u p w e : ℝ) :
    Feasible s l (unit s l*u) (unit s l*p) (unit s l*w) (unit s l*e) ↔
      valid s (2/(7*g)) u p w e := by
  have hd : 0 < 16*(l*s)^2/15 := by positivity
  rw [hg,Feasible,valid]
  unfold unit scale first
  symm
  apply and_congr <;> rw [← pair_scale hd] <;> apply Iff.of_eq <;> congr 1 <;> field_simp <;> ring

/-- Both complementary diagonal tests are strict at the balanced point. -/
theorem interior (hs : 0 < s) (hguard : 4/(4+s^2) < g)
    (ht : -s/2+s/(7*g) < t) (hq : 0 < 1-s*t)
    (hp : quartic s t g = 0) (hd : slope s t g = 0) :
    let k := 2/(7*g)
    0 < first s k (balance s t k) ∧
      0 < second s t k (mix s t k) (balance s t k) := by
  have hg : 0 < g := lt_trans (by positivity) hguard
  have hk : 0 < 2/(7*g) := by positivity
  have hden : 0 < den s t (2/(7*g)) := by
    unfold den
    have : 0 < 2-s*t := by linarith
    positivity
  obtain ⟨hf,hf'⟩ := root hg hp hd
  apply balanced hs hk _ _ hden hf hf'
  · field_simp at hguard ⊢
    linarith
  · field_simp at ht ⊢
    linarith only [ht]

theorem lift (hs : 0 < s) (hl : 0 < l) (hg : g = scale s l) (hq : 0 < 1-s*t)
    (hp : quartic s t g = 0) (hd : slope s t g = 0) {e : ℝ}
    (h₁ : 0 ≤ first s (2/(7*g)) e)
    (h₂ : 0 ≤ second s t (2/(7*g)) (mix s t (2/(7*g))) e) :
    let k := 2/(7*g)
    let y := mix s t k
    Feasible s l (unit s l*edge01 s t k y e) (unit s l*edge02 s t y e)
      (unit s l*edge13 s t y e) (unit s l*e) := by
  have hg' : 0 < g := hg.symm ▸ scale_pos hs hl
  have hden : 0 < den s t (2/(7*g)) := by
    unfold den
    have : 0 < 2-s*t := by linarith
    positivity
  obtain ⟨hf,hf'⟩ := root hg' hp hd
  exact (unscale hs hl hg _ _ _ _).mpr (valid_of_diagonals hden hf hf' rfl h₁ h₂)

end Contact

/-- The two branch guards select a contact with an explicit feasible lift. -/
theorem contact_lift (hs : 0 < s) (hl : 0 < l) (hg : g = scale s l)
    (hguard : 4/(4+s^2) < g) (ht : -s/2+s/(7*g) < t) (hq : 0 < 1-s*t)
    (hp : quartic s t g = 0) (hd : slope s t g = 0) :
    ∃ u p w v, FirstMode.Feasible s l u p w v := by
  obtain ⟨h₁,h₂⟩ := Contact.interior hs hguard ht hq hp hd
  exact ⟨_,_,_,_,Contact.lift hs hl hg hq hp hd h₁.le h₂.le⟩

end
end Mhd.Kyp.Hall.Model.Cycle.Envelope
