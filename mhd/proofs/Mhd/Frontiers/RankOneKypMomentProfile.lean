import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integrate derivative bounds down a single transverse column.
The derivative may be negative on entire strips. -/

namespace Mhd.RankOneKypMomentRigidity.Profile

open Set

noncomputable section

/-- The derivative enclosure is needed only along the specified segment. -/
def Slope (f : ℝ → ℝ) (a b m : ℝ) :=
  ∀ x ∈ Icc a b, ∃ d, HasDerivAt f d x ∧ m ≤ d

theorem Slope.bound {f : ℝ → ℝ} {a b m x : ℝ} (h : Slope f a b m)
    (hx : x ∈ Icc a b) : m*(x-a) ≤ f x - f a := by
  refine (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv ?_ ?_ ?_
    a ⟨le_rfl, hx.1.trans hx.2⟩ x hx hx.1
  · intro y hy
    obtain ⟨_, hd, _⟩ := h y hy
    exact hd.continuousAt.continuousWithinAt
  · intro y hy
    obtain ⟨_, hd, _⟩ := h y (interior_subset hy)
    exact hd.differentiableAt.differentiableWithinAt
  · intro y hy
    obtain ⟨_, hd, hm⟩ := h y (interior_subset hy)
    exact hd.deriv.symm ▸ hm

/-- Integrate the curvature on either side of the stationary point. -/
theorem axis {f g : ℝ → ℝ} {a k s : ℝ} (hs : s ∈ Icc (-a) a)
    (h₀ : f 0 = 0) (hg : g 0 = 0)
    (df : ∀ x ∈ Icc (-a) a, HasDerivAt f (g x) x)
    (curvature : Slope g (-a) a (2*k)) : k*s^2 ≤ f s := by
  have ha := hs.1.trans hs.2
  have dquad (x : ℝ) := ((hasDerivAt_id' x).pow 2).const_mul k
  rcases le_total 0 s with h|h
  · have slope : Slope (fun x => f x - k*x^2) 0 s 0 := by
      intro x hx
      have dx := df x ⟨by linarith [hx.1], hx.2.trans hs.2⟩
      refine ⟨_, dx.sub (dquad x), ?_⟩
      have up : Slope g 0 a (2*k) := fun y hy =>
        curvature y ⟨by linarith [hy.1], hy.2⟩
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      linarith only [up.bound (x := x) ⟨hx.1, hx.2.trans hs.2⟩, hg]
    simpa [h₀, sub_nonneg] using slope.bound (x := s) ⟨h, le_rfl⟩
  · have slope : Slope (fun x => k*x^2 - f x) s 0 0 := by
      intro x hx
      have dx := df x ⟨hs.1.trans hx.1, by linarith [hx.2]⟩
      refine ⟨_, (dquad x).sub dx, ?_⟩
      have down : Slope g x 0 (2*k) := fun y hy =>
        curvature y ⟨hs.1.trans (hx.1.trans hy.1), by linarith [hy.2]⟩
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      linarith only [down.bound (x := 0) ⟨hx.2, le_rfl⟩, hg]
    simpa [h₀, sub_nonpos] using slope.bound (x := 0) ⟨h, le_rfl⟩

/-- The prefix records accumulated lower bounds, independent of the queried
point. Checking the remaining margin at both ends controls a partial strip. -/
theorem column {f : ℝ → ℝ} {w reserve target : ℝ} {n : ℕ} {d : ℕ → ℝ}
    (hw : 0 ≤ w)
    (slopes : ∀ i < n, Slope f (i*w) ((i+1:ℕ)*w) (d i))
    (prefixes : ∀ i ≤ n, target*(i*w) ≤ reserve + (∑ k ∈ Finset.range i, d k)*w) :
    ∀ x ∈ Icc 0 (n*w), target*x ≤ reserve + f x - f 0 := by
  have at_grid (i : ℕ) (hi : i ≤ n) : (∑ k ∈ Finset.range i, d k)*w ≤ f (i*w) - f 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Finset.sum_range_succ]
      have hs := (slopes i hi).bound (x := (i+1:ℕ)*w)
        ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hw, le_rfl⟩
      push_cast at hs ⊢
      linarith only [hs, ih (Nat.le_of_succ_le hi)]
  intro x hx
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, mem_Icc] at hx
    have hr := prefixes 0 le_rfl
    rw [le_antisymm hx.2 hx.1]
    simpa using hr
  | succ n ih =>
    rcases le_total x (n*w) with h|h
    · exact ih (fun i hi => slopes i (Nat.lt_succ_of_lt hi))
        (fun i hi => prefixes i (Nat.le.step hi)) (fun i hi => at_grid i (Nat.le.step hi)) ⟨hx.1,h⟩
    have hs := (slopes n (Nat.lt_succ_self _)).bound ⟨h, hx.2⟩
    have h₀ := at_grid n (Nat.le_succ _)
    rcases le_total target (d n) with h'|h'
    · linarith only [h₀, hs, prefixes n (Nat.le_succ _),
        mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr h)]
    · have he := prefixes (n+1) le_rfl
      rw [Finset.sum_range_succ] at he
      have hlast := mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr hx.2)
      push_cast at he hlast
      linarith only [h₀, hs, he, hlast]

/-- The 24-strip rule uses the minimum transverse displacement squared in
this column, never the worst derivative from another column. -/
theorem large {σ : ℝ → ℝ → ℝ} {r s d u : ℝ} {b : ℕ → ℝ}
    (hr : r ∈ Icc (0:ℝ) (3/500)) (hd : 0 ≤ d) (hu : u ≤ s^2)
    (axis : 0.45*s^2 ≤ σ 0 0)
    (slopes : ∀ i : ℕ, i < 24 → Slope (fun x => σ x 0) (i*(1/4000)) ((i+1:ℕ)*(1/4000)) (b i))
    (prefixes : ∀ i : ℕ, i ≤ 24 → 0.01*(i*(1/4000:ℝ)) ≤
      0.05*u + (∑ k ∈ Finset.range i, b k)*(1/4000))
    (price : Slope (σ r) 0 d (-0.014)) :
    0.01*r + 0.40*s^2 - 0.014*d ≤ σ r d := by
  have h := column (by norm_num) slopes prefixes r (by norm_num at hr ⊢; exact hr)
  linarith only [axis, hu, h, price.bound (x := d) ⟨hd, le_rfl⟩]

theorem small {σ : ℝ → ℝ → ℝ} {r s d : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d)
    (axis : 0.50*s^2 ≤ σ 0 0)
    (ratio : Slope (fun x => σ x 0) 0 r 0.08)
    (price : Slope (σ r) 0 d (-0.013)) :
    0.08*r + 0.50*s^2 - 0.013*d ≤ σ r d := by
  have h := ratio.bound (x := r) ⟨hr, le_rfl⟩
  linarith only [axis, h, price.bound (x := d) ⟨hd, le_rfl⟩]

end
end Mhd.RankOneKypMomentRigidity.Profile
