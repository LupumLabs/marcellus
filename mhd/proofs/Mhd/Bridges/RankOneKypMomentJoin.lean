import Mhd.Bridges.RankOneKypMomentAffine

/-! Exact restriction and endpoint sharing for the homogeneous transverse cubic. -/

namespace Mhd.RankOneKypMomentCover.Affine

open Mhd.Generated.RankOneKypMomentCover.moment_cover.kernel
open Mhd.Certificates.PositiveDefinite

-- Three times the symmetric trilinear form with two arguments equal.
private noncomputable def polar (f : Fin 4 → ℝ) (a b c d : ℝ) : ℝ :=
  a^2 * (3*c*f 0 + d*f 1) + 2*a*b * (c*f 1 + d*f 2) + b^2 * (c*f 2 + 3*d*f 3)

private theorem change (f g : Fin 4 → ℝ) (a b c d : ℝ)
    (h : ∀ u v, cubic g u v = cubic f (a*u+c*v) (b*u+d*v)) :
    3*g 0 = polar f a b a b ∧ g 1 = polar f a b c d ∧
    g 2 = polar f c d a b ∧ 3*g 3 = polar f c d c d := by
  have values := And.intro (h 1 0) (And.intro (h 0 1) (And.intro (h 1 1) (h 1 (-1))))
  simp [cubic, Fin.sum_univ_four] at values
  unfold polar
  exact ⟨by linarith only [values], by linarith only [values],
    by linarith only [values], by linarith only [values]⟩

private theorem polar_pos (f : Fin 4 → ℝ) (hf : ∀ j, 0 < f j) {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hab : a+b = 1) (hcd : c+d = 1) : 0 < polar f a b c d := by
  have h₀ := hf 0
  have h₁ := hf 1
  have h₂ := hf 2
  have h₃ := hf 3
  unfold polar
  rcases ha.eq_or_lt with h|h
  · have hb' : 0 < b := by linarith
    rcases hc.eq_or_lt with k|k
    · have hd' : 0 < d := by linarith
      positivity
    · positivity
  · rcases hc.eq_or_lt with k|k
    · have hd' : 0 < d := by linarith
      positivity
    · positivity

variable {ρ s t : Span} {A B : Bernstein.Form} {i : Fin 7}

/-- The child must be contained in a single parent. Containment in a union
of certified pieces would only give positivity of the field. -/
theorem restrict (hs : s.lo.val < s.hi.val)
    (hl : s.lo.val ≤ t.lo.val) (ht : t.lo.val ≤ t.hi.val) (hr : t.hi.val ≤ s.hi.val)
    (h : ∀ j, check (coeff ⟨ρ,s⟩ A B i j) = true) :
    ∀ j, check (coeff ⟨ρ,t⟩ A B i j) = true := by
  intro j
  apply check_iff.mpr
  intro x hx
  have hw : 0 < (s.hi.val : ℝ) - s.lo.val := sub_pos.mpr (by exact_mod_cast hs)
  let p (z : ℕ) := ((z : ℝ) - s.lo.val) / (s.hi.val - s.lo.val)
  have unit (z : ℕ) (lo : s.lo.val ≤ z) (hi : z ≤ s.hi.val) : 0 ≤ 1-p z ∧ 0 ≤ p z := by
    have h₁ : (s.lo.val : ℝ) ≤ z := by exact_mod_cast lo
    have h₂ : (z : ℝ) ≤ s.hi.val := by exact_mod_cast hi
    exact ⟨sub_nonneg.mpr ((div_le_iff₀ hw).mpr (by linarith)),
      div_nonneg (sub_nonneg.mpr h₁) hw.le⟩
  let f := fun j => quad (coeff ⟨ρ,s⟩ A B i j) x
  let g := fun j => quad (coeff ⟨ρ,t⟩ A B i j) x
  have hfg := change f g (1-p t.lo.val) (p t.lo.val) (1-p t.hi.val) (p t.hi.val)
    (fun u v => transverse_congr ρ t s A B i x (by ring) (by
      unfold p
      field_simp
      ring))
  obtain ⟨ha,hb⟩ := unit _ hl (ht.trans hr)
  obtain ⟨hc,hd⟩ := unit _ (hl.trans ht) hr
  have pos := @polar_pos f (fun k => quad_pos (h k) x hx)
  change 0 < g j
  fin_cases j <;> simp
  · linarith only [hfg.1, pos ha hb ha hb (by ring) (by ring)]
  · exact hfg.2.1.symm ▸ pos ha hb hc hd (by ring) (by ring)
  · exact hfg.2.2.1.symm ▸ pos hc hd ha hb (by ring) (by ring)
  · linarith only [hfg.2.2.2, pos hc hd hc hd (by ring) (by ring)]

/-- Adjacent interior checks recover both copies of their common endpoint.
For unnormalized coefficients the weighted sum has an extra factor of three. -/
theorem join {l m r : Aeneas.Std.U32} (hl : l.val < m.val) (hr : m.val < r.val)
    (h₂ : check (coeff ⟨ρ,⟨l,m⟩⟩ A B i 2) = true)
    (h₁ : check (coeff ⟨ρ,⟨m,r⟩⟩ A B i 1) = true) :
    check (coeff ⟨ρ,⟨l,m⟩⟩ A B i 3) = true ∧
    check (coeff ⟨ρ,⟨m,r⟩⟩ A B i 0) = true := by
  have both (x : Fin 8 → ℝ) (hx : x ≠ 0) := by
    let f := fun j => quad (coeff ⟨ρ,⟨m,r⟩⟩ A B i j) x
    let g := fun j => quad (coeff ⟨ρ,⟨l,m⟩⟩ A B i j) x
    let w := ((m.val : ℝ) - l.val) / (r.val - m.val)
    have hv : 0 < (r.val : ℝ) - m.val := sub_pos.mpr (by exact_mod_cast hr)
    have hw : 0 < w := div_pos (sub_pos.mpr (by exact_mod_cast hl)) hv
    have hfg := (change f g (1+w) (-w) 1 0
      (fun u v => transverse_congr ρ ⟨l,m⟩ ⟨m,r⟩ A B i x (by ring) (by
        dsimp [w]
        field_simp
        ring))).2.2
    simp only [polar, one_pow, mul_one, one_mul, zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_mul, add_zero] at hfg
    have hpos : 0 < 3*(1+w)*f 0 := by
      linarith only [hfg.1, show 0 < g 2 from quad_pos h₂ x hx,
        mul_pos hw (show 0 < f 1 from quad_pos h₁ x hx)]
    have hf : 0 < f 0 := pos_of_mul_pos_right hpos (by positivity)
    exact And.intro (show 0 < g 3 by linarith only [hfg.2, hf]) hf
  exact ⟨check_iff.mpr fun x hx => (both x hx).1, check_iff.mpr fun x hx => (both x hx).2⟩

end Mhd.RankOneKypMomentCover.Affine
