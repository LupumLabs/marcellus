import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Actual

/-! # An explicit certificate at reflected pairs

When the two marked sites are on the perpendicular bisector of x and y, a single
linear form is nonnegative on every physical plane source. Its zero set, away from x
and y, is exactly the bisector. Coincident observation points must be excluded.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Mirror

open Electrostatics Challenge Jet Cone Limits Exclusion Actual Module
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {x y a b : V}

/-- The gradient difference along x−y and equal weights on the two traces. -/
def test (x y : V) : Dual ℝ Two where
  toFun J := 2 * dot (x - y) (J.1.1 - J.2.1) +
    dot (x - y) (x - y) * (tr J.1.2 + tr J.2.2)
  map_add' J K := by simp [dot, tr_apply]; ring
  map_smul' c J := by simp [dot, tr_apply]; ring

/-- The output on a single source factors as the difference of squared distances
times the opposite difference of inverse cubes. -/
theorem factor {p : V} (px : p ≠ x) (py : p ≠ y) :
    test x y (source x y p) =
      (radius (p - y) ^ 2 - radius (p - x) ^ 2) *
        (1 / radius (p - x) ^ 3 - 1 / radius (p - y) ^ 3) := by
  change 2 * dot (x - y) ((atom (p - x)).1 - (atom (p - y)).1) +
    dot (x - y) (x - y) * (tr (atom (p - x)).2 + tr (atom (p - y)).2) = _
  rw [tr_atom (sub_ne_zero.mpr px), tr_atom (sub_ne_zero.mpr py), radius_sq, radius_sq]
  simp only [dot, atom, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem ordered {r s : ℝ} (hr : 0 < r) (lt : r < s) :
    0 < (s ^ 2 - r ^ 2) * (1 / r ^ 3 - 1 / s ^ 3) :=
  mul_pos (sub_pos.mpr (pow_lt_pow_left₀ lt hr.le (by decide)))
    (sub_pos.mpr (one_div_lt_one_div_of_lt (pow_pos hr _) (pow_lt_pow_left₀ lt hr.le (by decide))))

/-- Strict positivity away from the bisector. -/
theorem strict_off {p : V} (px : p ≠ x) (py : p ≠ y)
    (h : radius (p - x) ≠ radius (p - y)) : 0 < test x y (source x y p) := by
  rw [factor px py]
  rcases h.lt_or_gt with lt | gt
  · exact ordered (radius_pos (sub_ne_zero.mpr px)) lt
  convert! ordered (radius_pos (sub_ne_zero.mpr py)) gt using 1
  ring

/-- The continuum test holds, including all sources on the bisector. -/
theorem nonnegative (x y : V) : Nonnegative x y (test x y) := by
  intro p px py
  by_cases h : radius (p - x) = radius (p - y)
  · rw [factor px py, h, sub_self, zero_mul]
  exact (strict_off px py h).le

/-- The form is nonzero as soon as the two test points are distinct. -/
theorem nonzero (xy : x ≠ y) : test x y ≠ 0 := by
  intro h
  have e := LinearMap.congr_fun h (((0 : V), outer (1, 0)), 0)
  have hp := (sq_pos_of_pos (radius_pos (sub_ne_zero.mpr xy))).ne'
  rw [radius_sq] at hp
  apply hp
  simpa [test, dot, outer, tr_apply, ← sq] using e

/-- The complete certificate holds for both marked sites on the bisector. -/
theorem certificate (xy : x ≠ y)
    (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x) (by' : b ≠ y)
    (ha : radius (a - x) = radius (a - y)) (hb : radius (b - x) = radius (b - y)) :
    Certificate x y a b (test x y) := by
  refine ⟨nonzero xy, ?_, ?_, fun p px py _ _ => nonnegative x y p px py⟩
  · rw [factor ax ay, ha, sub_self, zero_mul]
  rw [factor bx by', hb, sub_self, zero_mul]

/-- Unconditional rejection of two dominant jets reflected across the marked line. -/
theorem no_mirror {n : ℕ} {p : Fin n → V} {q : Fin n → ℝ} (xy : x ≠ y)
    (nx : ∀ j, p j ≠ x) (ny : ∀ j, p j ≠ y)
    (hq : ∀ j, q j < 0 → radius (p j - x) = radius (p j - y))
    (hx : Dominant (load p x q)) (hy : Dominant (load p y q)) : False := by
  have h := nonnegative x y
  refine exclude (admissible xy h) (active xy h (nonzero xy))
    (Cone.sum_nonneg (p := p) (q := q) ?_) hx hy
  intro j
  rcases le_or_gt 0 (q j) with pos | neg
  · exact mul_nonneg pos (h _ (nx j) (ny j))
  rw [factor (nx j) (ny j), hq j neg, sub_self, zero_mul, mul_zero]

/-- In the library plane, if every negative site has equal distances to two crests,
then those crests coincide. The number of negative sites is unrestricted. -/
theorem eq_of_equidistant {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    {v x y : Space} {b : ℝ} (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (hx : ⟪v, x⟫ = b) (hy : ⟪v, y⟫ = b)
    (eq : ∀ j, q j < 0 → dist x (p j) = dist y (p j))
    (ex : x ∈ equilibria q p) (ey : y ∈ equilibria q p)
    (dx : ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 → iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0)
    (dy : ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 → iteratedFDeriv ℝ 2 (potential q p) y ![u, u] < 0) :
    x = y := by
  by_contra ne
  obtain ⟨B⟩ := axes hv
  refine no_mirror (coord_ne B hx hy ne) ?_ ?_ ?_
    (dominant_of_max (max_of_crest B level hx ex dx))
    (dominant_of_max (max_of_crest B level hy ey dy))
  · exact fun j => coord_ne B (level j) hx ((mem_iff.mp ex).1 j).symm
  · exact fun j => coord_ne B (level j) hy ((mem_iff.mp ey).1 j).symm
  intro j hj
  rw [Function.comp_apply, dist_coord B hx (level j), dist_coord B hy (level j), eq j hj]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Mirror
