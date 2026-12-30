import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Mirror
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Ratio

/-! # A certificate for straddling observations on the perpendicular bisector

At each observation separately the two negative sites have equal distances. The distances
may differ between observations. We adjust the mirror test with two traces and a single
directional square. This gives a certificate for every such pair without a rank assumption.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Bisector

open Electrostatics Challenge Jet Cone Limits Exclusion Actual Ratio Module
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {x y a b p : V} {v W : ℝ}

/-- Squared separation of the observation points. -/
def apart (x y : V) : ℝ := radius (x - y) ^ 2

/-- Pairing at prescribed target ratio v and normalized squared separation W. -/
def test (x y : V) (v W : ℝ) : Dual ℝ Two where
  toFun J := Mirror.test x y J + alpha (apart x y) v W * tr J.1.2 +
    beta (apart x y) v W * tr J.2.2 + 4 * gamma v W * quad (x - y) J.1.2
  map_add' J K := by simp; ring
  map_smul' c J := by simp; ring

/-- The scalar formula exactly evaluates the linear form on a physical source. -/
theorem evaluated (px : p ≠ x) (py : p ≠ y) (v W : ℝ) :
    radius (p - x) ^ 3 * test x y v W (source x y p) =
      value (apart x y) v W (radius (p - x)) (radius (p - y)) := by
  have he : 2 * dot (x - y) (p - x) = radius (p - y) ^ 2 - radius (p - x) ^ 2 - apart x y := by
    simp only [apart, radius_sq, dot, Prod.fst_sub, Prod.snd_sub]
    ring
  have hm : 4 * quad (x - y) (atom (p - x)).2 =
      (radius (p - y) ^ 2 - radius (p - x) ^ 2 - apart x y) ^ 2 / radius (p - x) ^ 5 := by
    rw [atom, map_smul, smul_eq_mul, quad_outer, ← he]
    unfold dot
    ring
  have hr := radius_pos (sub_ne_zero.mpr px)
  have hs := radius_pos (sub_ne_zero.mpr py)
  change radius (p - x) ^ 3 * (Mirror.test x y (source x y p) +
    alpha _ _ _ * tr (atom (p - x)).2 + beta _ _ _ * tr (atom (p - y)).2 +
    4 * gamma _ _ * quad (x - y) (atom (p - x)).2) = _
  rw [Mirror.factor px py, tr_atom (sub_ne_zero.mpr px), tr_atom (sub_ne_zero.mpr py),
    mul_comm 4 (gamma v W), mul_assoc (gamma v W) 4, hm, value]
  field_simp
  ring

theorem apart_pos (xy : x ≠ y) : 0 < apart x y := pow_pos (radius_pos (sub_ne_zero.mpr xy)) _

/-- The sign holds at every point of the plane away from the two observations. -/
theorem nonnegative (xy : x ≠ y) (hv : 0 < v) (v1 : v < 1) (hW : 1 < W) :
    Nonnegative x y (test x y v W) := by
  intro p px py
  have hr := radius_pos (sub_ne_zero.mpr px)
  have hs := radius_pos (sub_ne_zero.mpr py)
  exact nonneg_of_mul_nonneg_right ((evaluated px py v W).symm ▸
    Ratio.nonnegative (apart_pos xy) hv v1 hW hr hs) (pow_pos hr 3)

/-- The second matrix test is strictly positive on the horizontal rank-one matrix. -/
theorem nonzero (xy : x ≠ y) (hv : 0 < v) (v1 : v < 1) (hW : 1 < W) :
    test x y v W ≠ 0 := by
  have hp := add_pos (apart_pos xy) (beta_pos (apart_pos xy) hv v1 hW)
  intro h
  have eq := LinearMap.congr_fun h (0, ((0 : V), outer (1, 0)))
  apply hp.ne
  simpa [test, Mirror.test, outer, tr_apply, dot, apart, radius_sq, ← sq] using eq.symm

/-- Tightness at every source with the prescribed pair of distances. -/
theorem tight (px : p ≠ x) (py : p ≠ y)
    (lt : radius (p - x) < radius (p - y))
    (gap : radius (p - y) ^ 2 - radius (p - x) ^ 2 < apart x y) :
    test x y (radius (p - x) / radius (p - y))
      (apart x y / (radius (p - y) ^ 2 - radius (p - x) ^ 2)) (source x y p) = 0 := by
  have hr := radius_pos (sub_ne_zero.mpr px)
  exact (mul_eq_zero.mp ((evaluated px py _ _).trans (Ratio.zero hr lt gap))).resolve_left
    (pow_ne_zero 3 hr.ne')

/-- A certificate for a common target pair of distances. The observations here are
ordered with the closer one first. -/
theorem prescribed (xy : x ≠ y) (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x) (by' : b ≠ y)
    (ex : radius (a - x) = radius (b - x)) (ey : radius (a - y) = radius (b - y))
    (lt : radius (a - x) < radius (a - y))
    (gap : radius (a - y) ^ 2 - radius (a - x) ^ 2 < apart x y) :
    ∃ L, Certificate x y a b L := by
  have hr := radius_pos (sub_ne_zero.mpr ax)
  have hs := hr.trans lt
  have hv := div_pos hr hs
  have v1 := (div_lt_one hs).mpr lt
  have hW := (one_lt_div (sub_pos.mpr (pow_lt_pow_left₀ lt hr.le (by decide : 2 ≠ 0)))).mpr gap
  refine ⟨_, nonzero xy hv v1 hW, (tight ax ay lt gap).le, ?_,
    fun p px py _ _ => nonnegative xy hv v1 hW p px py⟩
  rw [ex, ey] at lt gap ⊢
  exact (tight bx by' lt gap).le

private theorem parallel {n d w : V} (hw : w ≠ 0) (hn : dot n w = 0) (hd : dot d w = 0) :
    n.1 * d.2 - n.2 * d.1 = 0 := by
  unfold dot at hn hd
  by_cases he : w.1 = 0
  · have h : w.2 ≠ 0 := fun e => hw (Prod.ext he e)
    apply (mul_eq_zero.mp (show (n.1 * d.2 - n.2 * d.1) * w.2 = 0 from
      by linear_combination n.1 * hd - d.1 * hn)).resolve_right h
  apply (mul_eq_zero.mp (show (n.1 * d.2 - n.2 * d.1) * w.1 = 0 from
    by linear_combination d.2 * hn - n.2 * hd)).resolve_right he

/-- Opposite observations on the perpendicular bisector have squared separation
strictly larger than the difference of their squared target distances. -/
theorem gap_lt (ab : a ≠ b) (opp : Opposite a b x y)
    (ex : radius (a - x) = radius (b - x)) (ey : radius (a - y) = radius (b - y)) :
    radius (a - y) ^ 2 - radius (a - x) ^ 2 < apart x y := by
  obtain ⟨n, hn, up, dn⟩ := opp
  have hd : dot (x - y) (b - a) = 0 := by
    have e₁ := congrArg (fun r : ℝ => r ^ 2) ex
    have e₂ := congrArg (fun r : ℝ => r ^ 2) ey
    simp only [radius_sq, Prod.fst_sub, Prod.snd_sub, dot] at e₁ e₂ ⊢
    linear_combination (e₁ - e₂) / 2
  have nd : 0 < dot n (x - y) := by
    simp only [dot, Prod.fst_sub, Prod.snd_sub] at up dn ⊢
    linarith
  have xy : x ≠ y := by rintro rfl; simp [dot] at nd
  have hp := parallel (sub_ne_zero.mpr ab.symm) hn hd
  have he : dot n (x - y) * dot (x - y) (x - a) = dot n (x - a) * apart x y := by
    simp only [dot, apart, radius_sq]
    linear_combination ((x - y).1 * (x - a).2 - (x - y).2 * (x - a).1) * hp
  have pos := pos_of_mul_pos_right (he.trans_gt (mul_pos up (apart_pos xy))) nd.le
  simp only [dot, apart, radius_sq, Prod.fst_sub, Prod.snd_sub] at pos ⊢
  linarith

private theorem reversed (opp : Opposite a b x y) : Opposite a b y x := by
  obtain ⟨n, hz, hu, hd⟩ := opp
  have neg (z : V) : dot (-n) z = -dot n z := by simp [dot]; ring
  exact ⟨-n, (neg _).trans (neg_eq_zero.mpr hz), (neg_pos.mpr hd).trans_eq (neg _).symm,
    (neg _).trans_lt (neg_neg_of_pos hu)⟩

private theorem flipped {L : Dual ℝ Two} (c : Certificate y x a b L) :
    Certificate x y a b (flip L) := by
  refine ⟨?_, c.left, c.right, fun p px py pa pb => c.other p py px pa pb⟩
  intro h
  apply c.ne
  apply LinearMap.ext
  intro J
  exact LinearMap.congr_fun h (J.2, J.1)

/-- All straddling pairs on the perpendicular bisector admit certificates. -/
theorem separates (ab : a ≠ b) (opp : Opposite a b x y)
    (ex : radius (a - x) = radius (b - x)) (ey : radius (a - y) = radius (b - y)) :
    ∃ L, Certificate x y a b L := by
  obtain ⟨xy, ax, ay, bx, by'⟩ := distinct opp
  rcases lt_trichotomy (radius (a - x)) (radius (a - y)) with lt | eq | gt
  · exact prescribed xy ax ay bx by' ex ey lt (gap_lt ab opp ex ey)
  · exact ⟨_, Mirror.certificate xy ax ay bx by' eq (ex.symm.trans (eq.trans ey))⟩
  obtain ⟨L, c⟩ := prescribed xy.symm ay ax by' bx ey ex gt (gap_lt ab (reversed opp) ey ex)
  exact ⟨_, flipped c⟩

/-- Unconditional exclusion of dominant critical pairs on the perpendicular bisector.
No restriction is made on the signs of labels at the two marked positions. -/
theorem no_dominant_pair {n : ℕ} {p : Fin n → V} {q : Fin n → ℝ}
    (ab : a ≠ b) (opp : Opposite a b x y)
    (ex : radius (a - x) = radius (b - x)) (ey : radius (a - y) = radius (b - y))
    (nx : ∀ j, p j ≠ x) (ny : ∀ j, p j ≠ y)
    (hq : ∀ j, p j ≠ a → p j ≠ b → 0 ≤ q j)
    (hx : Dominant (load p x q)) (hy : Dominant (load p y q)) : False := by
  obtain ⟨L, c⟩ := separates ab opp ex ey
  obtain ⟨xy, ax, ay, bx, by'⟩ := distinct opp
  exact Exclusion.no_dominant c xy ax ay bx by' nx ny hq hx hy

/-- Physical S1 on the perpendicular bisector. The two distances from x to the marks
agree. The same holds at y, but the distance at x need not equal that at y. -/
theorem no_opposite_crest {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    {v x y e : Space} {b : ℝ} {k l : Fin n}
    (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (pos : ∀ j, j ≠ k → j ≠ l → 0 ≤ q j) (perp : ⟪e, p l - p k⟫ = 0)
    (hx : ⟪v, x⟫ = b) (hy : ⟪v, y⟫ = b)
    (up : 0 < ⟪e, x - p k⟫) (dn : ⟪e, y - p k⟫ < 0)
    (rx : dist x (p k) = dist x (p l)) (ry : dist y (p k) = dist y (p l))
    (ex : x ∈ equilibria q p) (ey : y ∈ equilibria q p)
    (dx : ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 → iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0)
    (dy : ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 → iteratedFDeriv ℝ 2 (potential q p) y ![u, u] < 0) :
    False := by
  obtain ⟨B⟩ := axes hv
  refine no_dominant_pair (coord_ne B (level k) (level l) kl)
    (project_opposite B level hx hy perp up dn) ?_ ?_ ?_ ?_ ?_
    (dominant_of_max (max_of_crest B level hx ex dx))
    (dominant_of_max (max_of_crest B level hy ey dy))
  · rw [dist_coord B hx (level k), dist_coord B hx (level l), rx]
  · rw [dist_coord B hy (level k), dist_coord B hy (level l), ry]
  · exact fun j => coord_ne B (level j) hx ((mem_iff.mp ex).1 j).symm
  · exact fun j => coord_ne B (level j) hy ((mem_iff.mp ey).1 j).symm
  exact fun j h₁ h₂ => pos j (fun e => h₁ (congrArg (coord B ∘ p) e))
    (fun e => h₂ (congrArg (coord B ∘ p) e))

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Bisector
