import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayDual

/-! # A genuine three-maximum exclusion on the perpendicular bisector

Assume exactly one near positive source, on the bisector of the marks.
On that bisector there is at most one strict-side maximum below the pole
and at most one above it. Any pair would have to straddle the pole and
satisfy both a height and a gradient-coefficient restriction.

The far positive sites are unrestricted throughout the closed far side,
including the marked axis. They need not be bisected or paired. The two
marked strengths can differ. The result counts only the maxima equidistant
from the marks. General one-near S2 remains open.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayCount

open Challenge Ridge RidgeFar RidgeAxisFrame RidgeRayField RidgeRayDualMark RidgeRayDual Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i l k : Fin n} {v e : Space}
  {b x y : ℝ} (A : Axes p i l v e b)

/-- Two bisector maxima must straddle the pole. The lower height is strictly
less than half the marked half-distance and the gradient coefficient is negative. -/
theorem straddle (s : Single p q i l k v e b) (equidistant : dist (p k) (p i) = dist (p k) (p l))
    (hx : 0 < x) (xy : x < y) (h : Maximum p q v b (A.axis x))
    (h' : Maximum p q v b (A.axis y)) :
    x < A.z k ∧ A.z k < y ∧ 2 * x < A.L ∧ scale (x / y) (ratio A x y) < 0 := by
  have hit := A.site k equidistant
  have lower : x < A.z k := by
    rcases lt_trichotomy x (A.z k) with lt | eq | gt
    · exact lt
    · exact ((mem_iff.mp h.1).1 k ((congrArg A.axis eq).trans hit)).elim
    exact (RidgeRayUpper.axial A s equidistant gt xy h h'.1).elim
  have upper : A.z k < y := by
    rcases lt_trichotomy (A.z k) y with lt | eq | gt
    · exact lt
    · exact ((mem_iff.mp h'.1).1 k ((congrArg A.axis eq.symm).trans hit)).elim
    exact (below A s hx xy gt equidistant h h').elim
  have zero : B A k = 0 := by rw [B,hit,dist_self,zero_pow (by decide : 2 ≠ 0)]
  have small (t : ℝ) : B A k ≤ 2 * (t - A.z k) ^ 2 := by rw [zero]; positivity
  refine ⟨lower,upper,lt_of_not_ge ?_,lt_of_not_ge ?_⟩
  · exact fun high => (RidgeRay.outside_cone A s hx xy high lower.le upper.le h h').not_ge
      (small x)
  exact fun nonneg => middle A s hx xy lower upper nonneg (small x) (small y) h h'

/-- Maxima in the strict side which are equidistant from the marks. -/
def peaks (p : Fin n → Space) (q : Fin n → ℝ) (i l : Fin n) (v e : Space) (b : ℝ) :=
  {X ∈ side p i e | Maximum p q v b X ∧ dist X (p i) = dist X (p l)}

private theorem same_part (s : Single p q i l k v e b)
    (equidistant : dist (p k) (p i) = dist (p k) (p l))
    {X Y : Space} (hx : X ∈ peaks p q i l v e b) (hy : Y ∈ peaks p q i l v e b)
    (part : A.height X < A.z k ↔ A.height Y < A.z k) : X = Y := by
  have ex := A.on_axis hx.2.1.2.1 (A.offset_zero hx.2.2)
  have ey := A.on_axis hy.2.1.2.1 (A.offset_zero hy.2.2)
  have mx : Maximum p q v b (A.axis (A.height X)) := by rw [ex]; exact hx.2.1
  have my : Maximum p q v b (A.axis (A.height Y)) := by rw [ey]; exact hy.2.1
  rcases lt_trichotomy (A.height X) (A.height Y) with lt | eq | gt
  · have st := straddle A s equidistant ((A.mem_side X).mp hx.1) lt mx my
    exact (st.2.1.not_gt (part.mp st.1)).elim
  · exact ex.symm.trans ((congrArg A.axis eq).trans ey)
  have st := straddle A s equidistant ((A.mem_side Y).mp hy.1) gt my mx
  exact (st.2.1.not_gt (part.mpr st.1)).elim

/-- A genuine one-near S2 bound for all maxima on the bisector ray. -/
theorem count (s : Single p q i l k v e b) (equidistant : dist (p k) (p i) = dist (p k) (p l)) :
    (peaks p q i l v e b).encard ≤ 2 := by
  let A := axes s.toFrame
  let P := peaks p q i l v e b
  let L := {X ∈ P | A.height X < A.z k}
  let H := {X ∈ P | ¬A.height X < A.z k}
  have lo : L.Subsingleton := fun _ hx _ hy =>
    same_part A s equidistant hx.1 hy.1 (iff_of_true hx.2 hy.2)
  have hi : H.Subsingleton := fun _ hx _ hy =>
    same_part A s equidistant hx.1 hy.1 (iff_of_false hx.2 hy.2)
  have sub : P ⊆ L ∪ H := fun X hx => by
    by_cases t : A.height X < A.z k
    · exact .inl ⟨hx,t⟩
    exact .inr ⟨hx,t⟩
  refine (encard_mono sub).trans ((encard_union_le _ _).trans ?_)
  exact (add_le_add (encard_le_one_iff_subsingleton.mpr lo)
    (encard_le_one_iff_subsingleton.mpr hi)).trans_eq (by norm_num)

/-- Every one-near violation with a bisected pole needs a genuinely
off-bisector maximum. -/
theorem displaced (s : Single p q i l k v e b)
    (equidistant : dist (p k) (p i) = dist (p k) (p l))
    (bad : 2 < {X ∈ side p i e | Maximum p q v b X}.encard) :
    ∃ X ∈ side p i e, Maximum p q v b X ∧ dist X (p i) ≠ dist X (p l) := by
  by_contra! all
  exact bad.not_ge ((encard_mono (show {X ∈ side p i e | Maximum p q v b X} ⊆
    peaks p q i l v e b from fun X h => ⟨h.1,h.2,all X h.1 h.2⟩)).trans (count s equidistant))

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayCount
