import Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Count

/-! # Flow P7 for nondegenerate in-plane maxima

`p7` proves `S1 → S2 → M`. A nonempty side has at least one opposite positive site.
Thus the extra one in S2 is paid for even if some sites lie on the axis. S2 by itself
gives a bound of m + 2 and a sharper bound accounting for the axial sites. T1 implies
the desired estimate for configurations with every positive site on one open side.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Assembly

open Statement Geometry Count
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v e : Space} {b : ℝ} {k l : Fin n}

/-- Under the side bound for e alone, the count on this side cannot exceed the full
positive count. In fact, axial sites need not be charged against this bound. -/
theorem side_le (f : Frame p k l v b e) (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j)
    (bound : (above (maxima p q v b) (p k) e).encard ≤ (sources p q (p k) e).encard + 1) :
    (above (maxima p q v b) (p k) e).encard + (axial p q (p k) e).encard ≤
      (positive q).encard := by
  rw [source_count p q (p k) e]
  apply add_le_add_left
  rcases Set.eq_empty_or_nonempty (above (maxima p q v b) (p k) e) with empty | some
  · rw [empty, Set.encard_empty]
    exact bot_le
  exact bound.trans (add_le_add_right (Set.one_le_encard_iff_nonempty.mpr
    (opposite_source f pos some)) _)

/-- The P7 estimate for a single configuration under the two side bounds and the
exclusion of opposite-side maxima. It retains the full correction for axial sites. -/
theorem p7_at (f : Frame p k l v b e) (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j)
    (apart : NoOpposite (maxima p q v b) (p k) e)
    (up : (above (maxima p q v b) (p k) e).encard ≤ (sources p q (p k) e).encard + 1)
    (dn : (above (maxima p q v b) (p k) (-e)).encard ≤ (sources p q (p k) (-e)).encard + 1) :
    (maxima p q v b).encard + (axial p q (p k) e).encard ≤ (positive q).encard := by
  rcases single_side f pos apart with hu | hd
  · rw [hu]
    exact side_le f pos up
  have flip : axial p q (p k) (-e) = axial p q (p k) e := by
    ext j
    simp [axial, inner_neg_left]
  rw [hd, ← flip]
  exact side_le (reverse f) pos dn

/-- Flow P7. The two global side conjectures together imply M ≤ m. -/
theorem p7 (h1 : S1) (h2 : S2) : M := by
  intro n p q k l v b inj hq hv level
  obtain ⟨e, f⟩ := exists_frame hv level (inj.ne hq.ne)
  exact le_self_add.trans (p7_at f hq.pos (h1 inj hq f) (h2 inj hq f) (h2 inj hq (reverse f)))

/-- P7 in the m + 2 site parameterization. -/
theorem p7_for_m (h1 : S1) (h2 : S2) {m : ℕ} {p : Fin (m + 2) → Space}
    {q : Fin (m + 2) → ℝ} {k l : Fin (m + 2)} (inj : Function.Injective p)
    (hq : TwoNegative q k l) (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) :
    (maxima p q v b).encard ≤ m :=
  (p7 h1 h2 inj hq hv level).trans_eq (positive_count_eq hq)

/-- With S2 only, the sum of the maximum count and the axial positive count is at most
m + 2. Two or more axial positive sites therefore suffice to remove the extra two. -/
theorem s2_axial (h2 : S2) (inj : Function.Injective p) (hq : TwoNegative q k l)
    (f : Frame p k l v b e) :
    (maxima p q v b).encard + (axial p q (p k) e).encard ≤ (positive q).encard + 2 := by
  rw [maxima_count f hq.pos, source_count p q (p k) e]
  refine (add_le_add_left (add_le_add (h2 inj hq f) (h2 inj hq (reverse f))) _).trans_eq ?_
  rw [show (2 : ℕ∞) = 1 + 1 by norm_num]
  ac_rfl

/-- The second assertion of P7. S2 by itself implies M ≤ m + 2. -/
theorem s2_only (h2 : S2) (inj : Function.Injective p) (hq : TwoNegative q k l)
    (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) :
    (maxima p q v b).encard ≤ (positive q).encard + 2 := by
  obtain ⟨e, f⟩ := exists_frame hv level (inj.ne hq.ne)
  exact le_self_add.trans (s2_axial h2 inj hq f)

/-- With at least two positive sites on the axis, S2 suffices for M ≤ m. -/
theorem s2_two_axial (h2 : S2) (inj : Function.Injective p) (hq : TwoNegative q k l)
    (f : Frame p k l v b e) (many : 2 ≤ (axial p q (p k) e).encard) :
    (maxima p q v b).encard ≤ (positive q).encard := by
  have le : (maxima p q v b).encard + 2 ≤ (positive q).encard + 2 :=
    (add_le_add_right many _).trans (s2_axial h2 inj hq f)
  exact (ENat.addLECancellable_of_ne_top (by norm_num : (2 : ℕ∞) ≠ ⊤))
    (by rwa [add_comm, add_comm (positive q).encard] at le)

/-- The one-sided library contract suffices for M ≤ m with all positive sites below.
When none exists T1 does not apply, and the side identities settle this case. -/
theorem one_sided (ht : T1) (f : Frame p k l v b e) (hq : TwoNegative q k l)
    (below : ∀ j, j ≠ k → j ≠ l → ⟪e, p j - p k⟫ < 0) :
    (maxima p q v b).encard ≤ (positive q).encard := by
  rcases Set.eq_empty_or_nonempty (positive q) with empty | some
  · simp [empty_of_no_positive f hq empty, empty]
  refine le_trans (Set.encard_le_one_iff_subsingleton.mpr ?_)
    (Set.one_le_encard_iff_nonempty.mpr some)
  obtain ⟨j, hj⟩ := some
  intro x hx y hy
  exact ht f.unit f.level f.distinct f.tangent f.perp f.nonzero hq.left.le hq.right.le
    hq.pos below ⟨j, (positive_iff hq).mp hj⟩ (maxima_subset f.unit f.level hx)
    (maxima_subset f.unit f.level hy)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Assembly
