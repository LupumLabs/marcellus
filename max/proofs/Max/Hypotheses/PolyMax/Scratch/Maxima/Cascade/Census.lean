import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Inertia

/-! # The coplanar lower bounds for all m

Count an off-plane pair once by recording reciprocal distances from
the two negative sites. For m positive sites the construction gives
at least 2m−1 distinct pairs of coordinates and at least 3m−2 distinct
ambient points. The latter includes both sides of the plane. All these
points have nonpositive mass and the physical Hessian has index two.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Census

open Challenge Offplane Scale Types Frame Retain Growth Iteration Coordinates Split
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n r s m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l j : Fin n}
variable {u w v : Space} {P Q T : Space → Prop}

theorem join (first : Plenty r P) (second : Plenty s Q) (sep : ∀ x, P x → Q x → False)
    (a : ∀ x, P x → T x) (b : ∀ x, Q x → T x) : Plenty (r+s) T := by
  obtain ⟨X,ix,hx⟩ := first
  obtain ⟨Y,iy,hy⟩ := second
  have inj : Function.Injective (Sum.elim X Y) :=
    Sum.elim_injective.mpr ⟨ix,iy,fun i j eq => sep _ (hx i) (eq.symm ▸ hy j)⟩
  refine ⟨_,inj.comp finSumFinEquiv.symm.injective,?_⟩
  intro i
  simp only [Function.comp_apply]
  cases finSumFinEquiv.symm i with
  | inl i => exact a _ (hx i)
  | inr i => exact b _ (hy i)

theorem chosen (h : Layout p q u w v k l j) (g : Stock p q v w r) :
    Plenty (r+1+r) (Selected p q v) := by
  refine join g.top g.plus ?_ ?_ (fun _ z => ⟨z.2,.inr z.1⟩)
  · exact fun _ x y => y.1.ne' x.2.plane
  intro x m
  have test := (maximum_iff h.axes.third h.flat).mp m.2
  exact ⟨of_maximum h.axes.third h.flat m.2,.inl test.2.1⟩

theorem points (h : Layout p q u w v k l j) (g : Stock p q v w r) :
    Plenty (r+1+r+r) (Crest p q) := by
  refine join (chosen h g) g.minus ?_ (fun _ x => x.1) (fun _ y => y.2)
  intro x a b
  have neg : ⟪v,x⟫ < 0 := by simpa using b.1
  rcases a.2 with low | pos
  · exact neg.ne (in_plane h.flat (mem_iff.mp a.1.1.1) low)
  exact neg.not_gt pos

/-- No multiplicity is credited to a single pair of inverse distances. -/
theorem records (h : Layout p q u w v k l j) (g : Stock p q v w r) :
    (↑(r+1+r) : ℕ∞) ≤ (Coordinates.pair p k l '' {x | Crest p q x}).encard := by
  have lower := Planar.count (chosen h g)
  rw [← (Coordinates.injective h).encard_image] at lower
  exact lower.trans (Set.encard_mono (Set.image_mono fun _ a => a.1))

/-- A configuration with true crests at the desired lower bound. -/
theorem lower (hm : 0 < m) (h : Axes u w v) :
    ∃ (p : Fin (m+2) → Space) (q : Fin (m+2) → ℝ) (k l j : Fin (m+2)),
      Layout p q u w v k l j ∧ {i | 0 < q i}.encard = m ∧
      (m : ℕ∞) ≤ {x | 0 < ⟪w,x - p k⟫ ∧ Peak.Maximum p q v 0 x}.encard ∧
      (↑(2*m-1) : ℕ∞) ≤ (Coordinates.pair p k l '' {x | Crest p q x}).encard ∧
      (↑(3*m-2) : ℕ∞) ≤ {x | Crest p q x}.encard := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨p,q,k,l,j,layout,g⟩ := every h r
  refine ⟨p,q,k,l,j,layout,(Planar.sites layout (r := r) rfl).1,Planar.maximum layout g,?_,?_⟩
  · rw [show 2*r.succ-1 = r+1+r by omega]
    exact records layout g
  rw [show 3*r.succ-2 = r+1+r+r by omega]
  exact Planar.count (points layout g)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Census
