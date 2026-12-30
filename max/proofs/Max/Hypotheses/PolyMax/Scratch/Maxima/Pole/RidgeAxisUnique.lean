import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisDelete
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisCount
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeLevel

/-! # Global uniqueness for equal marks and bisected positive sites

The deletion argument strengthens the one-per-gap result to one maximum on
the whole ray. Together with opposite-side exclusion and the test on the marked
line this yields at most one maximum in the entire plane. In particular the
global inequality M ≤ m is strict for m ≥ 2 in this class.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisUnique

open Challenge Electrostatics DefectBasic Ridge RidgeFar RidgeAxisFrame RidgeAxis
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i l : Fin n}
  {v e X Y : Space} {b x y : ℝ}

/-- Two maxima on a single bisector ray are impossible, even when the
marked strengths are unequal and some unmarked strengths vanish. -/
theorem ray (A : Axes p i l v e b) (neg : q i + q l ≤ 0)
    (pos : ∀ j, j ≠ i → j ≠ l → 0 ≤ q j) (sites : Bisected p i l)
    (hx : 0 < x) (xy : x < y)
    (h : Maximum p q v b (A.axis x)) (h' : Maximum p q v b (A.axis y)) : False := by
  obtain ⟨ax, ex, ux⟩ := RidgeAxisField.crossing A (fun _ => sites.rest) hx h
  obtain ⟨ay, ey, uy⟩ := RidgeAxisField.crossing A (fun _ => sites.rest) (hx.trans xy) h'
  exact RidgeAxisDelete.unique (pow_pos A.pos 2)
    (fun j hj => pos j (mem_rest.mp hj).1 (mem_rest.mp hj).2) hx xy ax ay
    ((neg_nonneg.mpr neg).trans_eq ex.symm) (ex.trans ey.symm) ux uy

/-- Strict-side uniqueness for any number of near and far positive labels. -/
theorem one_side (f : Frame p i l v e b) (same : q l = q i) (neg : q i ≤ 0)
    (pos : ∀ j, j ≠ i → j ≠ l → 0 ≤ q j) (sites : Bisected p i l) :
    {X ∈ side p i e | Maximum p q v b X}.Subsingleton := by
  let A := axes f
  have hit (X) (up : X ∈ side p i e) (h : Maximum p q v b X) : A.axis (A.height X) = X :=
    RidgeAxisCenter.center A same neg (fun j hj => pos j (mem_rest.mp hj).1 (mem_rest.mp hj).2)
      (fun _ => sites.rest) up h
  rintro X ⟨up, hx⟩ Y ⟨above, hy⟩
  have first := hit X up hx
  have second := hit Y above hy
  have hneg := add_nonpos neg (same.trans_le neg)
  have cx : Maximum p q v b (A.axis (A.height X)) := by rwa [first]
  have cy : Maximum p q v b (A.axis (A.height Y)) := by rwa [second]
  rcases lt_trichotomy (A.height X) (A.height Y) with lt | eq | gt
  · exact (ray A hneg pos sites ((A.mem_side X).mp up) lt cx cy).elim
  · exact first.symm.trans ((congrArg A.axis eq).trans second)
  exact (ray A hneg pos sites ((A.mem_side Y).mp above) gt cy cx).elim

private theorem off (f : Frame p i l v e b) (pos : ∀ j, j ≠ i → j ≠ l → 0 ≤ q j)
    (h : Maximum p q v b X) : ⟪e, X - p i⟫ ≠ 0 := by
  intro eq
  have left : RidgeLevel.proj p X e i = 0 := by
    rw [RidgeLevel.proj, real_inner_comm, eq, zero_div]
  have right : RidgeLevel.proj p X e l = 0 := by
    rw [RidgeLevel.proj, real_inner_comm, ← sub_sub_sub_cancel_right X (p l) (p i),
      inner_sub_right, eq, f.perp, sub_self, zero_div]
  have le := RidgeLevel.lower pos h f.tangent f.nonzero left right
  have mass := ((Offplane.crest_iff f.unit f.level h.2.1 (mem_iff.mp h.1).1).mp h.2.2).1
  have hp := neg_pos.mpr (mul_neg_of_neg_of_pos mass (pow_pos (norm_pos_iff.mpr f.nonzero) 2))
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul] at le
  exact le.not_ge hp.le

private theorem reverse (f : Frame p i l v e b) : Frame p i l v (-e) b :=
  ⟨f.unit, f.level, f.distinct, by rw [inner_neg_right, f.tangent, neg_zero],
    by rw [inner_neg_left, f.perp, neg_zero], neg_ne_zero.mpr f.nonzero⟩

private theorem opposite (f : Frame p i l v e b) (same : q l = q i) (neg : q i ≤ 0)
    (pos : ∀ j, j ≠ i → j ≠ l → 0 ≤ q j) (sites : Bisected p i l)
    (hx : Maximum p q v b X) (hy : Maximum p q v b Y)
    (up : 0 < ⟪e, X - p i⟫) (dn : ⟪e, Y - p i⟫ < 0) : False := by
  have equi {w Z : Space} (g : Frame p i l v w b) (s : Z ∈ side p i w)
      (h : Maximum p q v b Z) : dist Z (p i) = dist Z (p l) := by
    let A := axes g
    have hit := RidgeAxisCenter.center A same neg
      (fun j hj => pos j (mem_rest.mp hj).1 (mem_rest.mp hj).2) (fun _ => sites.rest) s h
    obtain ⟨left, right⟩ := A.mark_dist (A.height Z)
    rw [hit] at left right
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (left.trans right.symm)
  have below : Y ∈ side p i (-e) := by
    change 0 < ⟪-e, Y - p i⟫
    rwa [inner_neg_left, neg_pos]
  exact RidgeAxisOpposite.excludes f neg (same.trans_le neg) pos sites hx.2.1 hy.2.1 up dn
    (equi f up hx) (equi (reverse f) below hy) hx.1 hy.1 hx.2.2 hy.2.2

/-- Global uniqueness. All unmarked sites are on the perpendicular bisector.
No injectivity, genericity or strict sign hypotheses are needed. -/
theorem unique (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (distinct : p i ≠ p l)
    (same : q l = q i) (neg : q i ≤ 0) (pos : ∀ j, j ≠ i → j ≠ l → 0 ≤ q j)
    (sites : Bisected p i l) : {X | Maximum p q v b X}.Subsingleton := by
  obtain ⟨e, he, tangent, perp⟩ := Offplane.Twin.exists_perp v (p l - p i)
  have f : Frame p i l v e b :=
    ⟨hv, level, distinct, tangent, (real_inner_comm _ _).trans perp, he⟩
  have below (Z : Space) (h : ⟪e, Z - p i⟫ < 0) : Z ∈ side p i (-e) := by
    change 0 < ⟪-e, Z - p i⟫
    rwa [inner_neg_left, neg_pos]
  intro X hx Y hy
  rcases lt_or_gt_of_ne (off f pos hx) with dn | up <;>
    rcases lt_or_gt_of_ne (off f pos hy) with dn' | up'
  · exact one_side (reverse f) same neg pos sites ⟨below _ dn, hx⟩ ⟨below _ dn', hy⟩
  · exact (opposite f same neg pos sites hy hx up' dn).elim
  · exact (opposite f same neg pos sites hx hy up dn').elim
  exact one_side f same neg pos sites ⟨up, hx⟩ ⟨up', hy⟩

/-- Strict global bound when at least two positive labels are present. -/
theorem strict {m : ℕ} {p : Fin (m + 2) → Space} {q : Fin (m + 2) → ℝ}
    {i l : Fin (m + 2)} (hm : 2 ≤ m)
    (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (distinct : p i ≠ p l)
    (same : q l = q i) (neg : q i < 0) (pos : ∀ j, j ≠ i → j ≠ l → 0 < q j)
    (sites : Bisected p i l) : {X | Maximum p q v b X}.encard < m := by
  have le := Set.encard_le_one_iff_subsingleton.mpr
    (unique hv level distinct same neg.le (fun j hi hl => (pos j hi hl).le) sites)
  exact le.trans_lt (by exact_mod_cast (show 1 < m from hm))

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisUnique
