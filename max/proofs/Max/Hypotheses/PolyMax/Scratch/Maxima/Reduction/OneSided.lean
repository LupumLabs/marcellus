import Max.Hypotheses.PolyMax.Offplane.Side.Count
import Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Assembly
import Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Local

/-! # Applying the one-sided library theorem to actual planar maxima

The statement from the reduction follows directly from the library. Its third-label
hypothesis matters. With no positive labels the separate axial exclusion applies.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.OneSided

open Statement Geometry Count
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v e : Space} {b : ℝ} {k l : Fin n}

/-- The exact contract in the reduction, discharged without any side conjecture. -/
theorem t1 : T1 := by
  intro n p q v e b k l hv level kl hve perp e0 hk hl pos below other
  exact Offplane.Side.crest_any hv level kl hve perp e0 hk hl pos below other

/-- In the one-sided case the maximum count is at most the positive site count,
including the zero-positive case. -/
theorem count (f : Frame p k l v b e) (hq : TwoNegative q k l)
    (below : ∀ j, j ≠ k → j ≠ l → ⟪e, p j - p k⟫ < 0) :
    (maxima p q v b).encard ≤ (positive q).encard :=
  Assembly.one_sided t1 f hq below

/-- Direct uniqueness for the actual local maximum predicate on the plane,
including the case with no other sites. -/
theorem local_unique (f : Frame p k l v b e) (hq : TwoNegative q k l)
    (below : ∀ j, j ≠ k → j ≠ l → ⟪e, p j - p k⟫ < 0) :
    {x | Local.NondegenerateMax p q v b x}.Subsingleton := by
  have eq : {x | Local.NondegenerateMax p q v b x} = maxima p q v b :=
    Set.ext fun _ => (Local.mem_iff_nondegenerateMax f.level).symm
  rw [eq]
  rcases Set.eq_empty_or_nonempty (positive q) with empty | ⟨j, hj⟩
  · rw [empty_of_no_positive f hq empty]
    exact Set.subsingleton_empty
  intro x hx y hy
  exact t1 f.unit f.level f.distinct f.tangent f.perp f.nonzero hq.left.le hq.right.le
    hq.pos below ⟨j, (positive_iff hq).mp hj⟩ (maxima_subset f.unit f.level hx)
    (maxima_subset f.unit f.level hy)

/-- With at most one positive charge the inequality holds in every containing plane.
The lone positive site can be above, below or on the marked line. -/
theorem at_most_one_positive (f : Frame p k l v b e) (hq : TwoNegative q k l)
    (few : (positive q).encard ≤ 1) :
    (maxima p q v b).encard ≤ (positive q).encard := by
  have uniq := Set.encard_le_one_iff_subsingleton.mp few
  rcases Set.eq_empty_or_nonempty (positive q) with empty | ⟨i, hi⟩
  · simp [empty_of_no_positive f hq empty]
  have same (j : Fin n) (jk : j ≠ k) (jl : j ≠ l) : j = i :=
    uniq ((positive_iff hq).mpr ⟨jk, jl⟩) hi
  rcases lt_trichotomy ⟪e, p i - p k⟫ 0 with lo | eq | up
  · exact count f hq fun j jk jl => by rwa [same j jk jl]
  · have allZero : ∀ j ∈ positive q, ⟪e, p j - p k⟫ = 0 :=
      fun _ hj => by rwa [uniq hj hi]
    simp [empty_of_axial f hq.pos allZero]
  exact count (reverse f) hq fun j jk jl => by
    rw [same j jk jl, inner_neg_left]
    exact neg_neg_of_pos up

/-- Unconditional m = 1 instance with the standard site parameterization. -/
theorem three {p : Fin 3 → Space} {q : Fin 3 → ℝ} {k l : Fin 3}
    (hq : TwoNegative q k l) (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (kl : p k ≠ p l) : (maxima p q v b).encard ≤ 1 := by
  obtain ⟨_, f⟩ := exists_frame hv level kl
  have h : (positive q).encard ≤ 1 := by
    rw [positive_count_eq (m := 1) hq]
    simp
  exact (at_most_one_positive f hq h).trans h

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.OneSided
