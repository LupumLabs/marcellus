import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStableDilation
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisUnique

/-! # Uniqueness on an open family around bisected data

Suppose the two marked strengths are equal and strictly negative, every
other site is on the perpendicular bisector, and there is a genuine maximum.
A distinct weak point could be made strict by dilation while the original
maximum persists nearby. Both points would then be strict maxima of a
bisected configuration, contradicting global uniqueness.

For distinct sites, all strengths nonzero and nonzero total charge, this
proves exactly one maximum on every sufficiently close configuration
in the fixed plane. Both positions and strengths may vary independently.
No symmetry is required of the perturbed configurations.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStableUnique

open Electrostatics Challenge Filter Topology Finset Ridge DefectBasic RidgeAxisFrame
  RidgeAxis RidgeStableLocal RidgeStableUpper RidgeStableWindow RidgeStableDilation
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i l : Fin n}
  {v X Y : Space} {b : ℝ}

/-- Existence of a genuine maximum forces positive unmarked weight at
every point off the sites. No assumption about the number of sites is needed. -/
theorem active (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (left : q i ≤ 0)
    (right : q l ≤ 0) (pos : ∀ j, j ≠ i → j ≠ l → 0 ≤ q j)
    (hx : Maximum p q v b X) (off : ∀ j, Y ≠ p j) : 0 < load p q i l Y := by
  have live : ∃ j, 0 < q j := by
    by_contra! nonpos
    have val := RidgeLevel.positive hv level pos hx
    exact val.not_ge (sum_nonpos fun j _ => div_nonpos_of_nonpos_of_nonneg (nonpos j)
      dist_nonneg)
  obtain ⟨k,hk⟩ := live
  have ki : k ≠ i := fun eq => hk.not_ge (eq.symm ▸ left)
  have kl : k ≠ l := fun eq => hk.not_ge (eq.symm ▸ right)
  refine sum_pos' (fun j hj => ?_) ⟨k,mem_rest.mpr ⟨ki,kl⟩,?_⟩
  · obtain ⟨ji,jl⟩ := mem_rest.mp hj
    exact div_nonneg (pos j ji jl) (pow_nonneg dist_nonneg _)
  exact div_pos hk (pow_pos (dist_pos.mpr (off k)) _)

/-- A true maximum precludes every other weak point. This holds without
injectivity of the sites or any constraint on the total charge. -/
theorem excludes (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (distinct : p i ≠ p l)
    (same : q l = q i) (neg : q i < 0) (pos : ∀ j, j ≠ i → j ≠ l → 0 ≤ q j)
    (sites : Bisected p i l) (hx : Maximum p q v b X) (hy : Weak p q v b Y) : Y = X := by
  obtain ⟨e,he,tangent,perp⟩ := Offplane.Twin.exists_perp v (p l - p i)
  have f : Frame p i l v e b :=
    ⟨hv,level,distinct,tangent,(real_inner_comm _ _).trans perp,he⟩
  let A := axes f
  have hit := RidgeStableCenter.center A same neg
    (fun j hj => pos j (mem_rest.mp hj).1 (mem_rest.mp hj).2) sites hy
  suffices ∀ y, Weak p q v b (A.axis y) → A.axis y = X by
    exact hit.symm.trans (this _ (hit.symm ▸ hy))
  intro y h
  by_contra ne
  have mass := active hv level neg.le (same.trans_le neg.le) pos hx (mem_iff.mp h.eq).1
  obtain ⟨g,base,cont,good,_⟩ := branch hv level hx
  have away : ∀ᶠ d in 𝓝 (p,q), g d ≠ A.axis y := cont.eventually_ne (base.trans_ne (Ne.symm ne))
  obtain ⟨t,ht,⟨old,miss⟩,new⟩ := realize A same neg sites mass h (good.and away)
  have flat := plane level h.plane i l t
  have first := old flat
  have uniq := RidgeAxisUnique.unique hv flat
    (i := i) (l := l) (q := scaled q i l t)
    (by simpa [moved,mem_rest] using distinct)
    (by simp [scaled,mem_rest,same])
    (by simpa [scaled,mem_rest] using neg.le)
    (fun j ji jl => by
      simpa [scaled,mem_rest,ji,jl] using mul_nonneg (sq_nonneg t) (pos j ji jl))
    (bisected A sites y t)
  exact miss (uniq first new)

/-- Local constancy of the maximum count at one, in the full space of planar
positions and strengths. The equalities involving the marks and bisector are
assumed at the base data alone. -/
theorem stable (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (total : ∑ j, q j ≠ 0) (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (il : i ≠ l) (same : q l = q i) (neg : q i < 0)
    (pos : ∀ j, j ≠ i → j ≠ l → 0 ≤ q j) (sites : Bisected p i l)
    (hx : Maximum p q v b X) :
    ∀ᶠ d in 𝓝 (p,q), (∀ j, ⟪v, d.1 j⟫ = b) → ∃! y, Maximum d.1 d.2 v b y :=
  exactly_one hp hq total hv level hx fun _ hy =>
    excludes hv level (hp.ne il) same neg pos sites hx hy

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStableUnique
