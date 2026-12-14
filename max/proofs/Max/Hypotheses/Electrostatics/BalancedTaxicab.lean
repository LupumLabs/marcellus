import Max.Hypotheses.Electrostatics.BalancedHeight
import Mathlib.Analysis.Convex.Deriv

/-! # Exact obstruction to fixed-direction convexity -/

namespace Max.Hypotheses.Electrostatics.Balanced

open Filter Topology

set_option autoImplicit false

noncomputable section

variable {a b c : ℝ}

theorem Graph.reflect (h : Graph a b c) : Graph a (-b) c := by
  rw [graph_iff] at h ⊢
  refine ⟨h.1, by simpa using h.2.1, ?_⟩
  have he := h.2.2
  simp [J, coords, sub_eq_add_neg] at he ⊢
  linarith

theorem Graph.swap (h : Graph a b c) : Graph b a (1 - c) := by
  rw [graph_iff] at h ⊢
  refine ⟨h.2.1, by simpa using h.1, ?_⟩
  have he := h.2.2
  simp [J, coords] at he ⊢
  linarith

theorem Graph.curvature_reflect (h : Graph a b c) (x y : ℝ) :
    curvature a (-b) x y = curvature a b x (-y) := by
  have he : slice a (-b) x y =ᶠ[𝓝 0] slice a b x (-y) := by
    filter_upwards [(h.smooth x (-y)).2] with t ht
    have hh := ht.reflect.height_eq
    rwa [show -(b + t * -y) = -b + t * y by ring] at hh
  exact he.deriv.deriv_eq

theorem Graph.curvature_swap (h : Graph a b c) (x y : ℝ) :
    curvature b a x y = -curvature a b y x := by
  have he : slice b a x y =ᶠ[𝓝 0] fun t => 1 - slice a b y x t := by
    filter_upwards [(h.smooth y x).2] with t ht
    exact ht.swap.height_eq
  unfold curvature
  rw [he.deriv.deriv_eq]
  simp

theorem center_curvature (x y : ℝ) : curvature 0 0 x y = 5 / 2 * (x ^ 2 - y ^ 2) := by
  rw [(center.derivatives x y).2]
  have hw := w_pos (by norm_num : (0 : ℝ) < 1 / 4)
  rw [center_coords]
  simp [total, lift, slope, second, -one_div]
  rw [← w_mul (by norm_num : (0 : ℝ) < 1 / 4)]
  field_simp
  ring

namespace Taxicab

def A : ℝ := 32175 / 33349
def B : ℝ := 76 / 33349
def C : ℝ := 32625 / 33349
def scale : ℝ := 32400 / 33349

theorem scale_pos : 0 < scale := by norm_num [scale]

private theorem power {n : ℝ} (hn : 0 < n) (k : ℕ) :
    (scale / n ^ 2) ^ (-(k : ℝ) / 2) = scale ^ (-(k : ℝ) / 2) * n ^ k := by
  rw [Real.div_rpow scale_pos.le (sq_nonneg _), ← Real.rpow_natCast_mul hn.le,
    show (↑(2 : ℕ) : ℝ) * (-(k : ℝ) / 2) = -k by push_cast; ring,
    Real.rpow_neg hn.le, Real.rpow_natCast, div_inv_eq_mul]

theorem coordinates : coords A B C =
    ![scale / 1 ^ 2, scale / 12 ^ 2, scale / 9 ^ 2, scale / 10 ^ 2] := by
  ext i
  fin_cases i <;> norm_num [coords, A, B, C, scale]

private theorem powers (k : ℕ) : (fun i => coords A B C i ^ (-(k : ℝ) / 2)) =
    fun i => scale ^ (-(k : ℝ) / 2) * (![1, 12, 9, 10] i : ℝ) ^ k := by
  rw [coordinates]
  ext i
  fin_cases i
  · exact power (n := 1) (by norm_num) _
  · exact power (n := 12) (by norm_num) _
  · exact power (n := 9) (by norm_num) _
  · exact power (n := 10) (by norm_num) _

theorem graph : Graph A B C := by
  rw [graph_iff]
  refine ⟨by norm_num [A, C], by norm_num [B, C], ?_⟩
  have h (i) := congrFun (powers 3) i
  push_cast at h
  rw [J, h, h, h, h]
  simp
  ring

private theorem weights (i : Fin 4) :
    u (coords A B C i) = u scale * (![1, 12, 9, 10] i : ℝ) ^ 5 := by
  simpa only [Nat.cast_ofNat, u] using congrFun (powers 5) i

theorem sum_weights : total (coords A B C) = 407882 * u scale := by
  simp [total, weights]
  ring

theorem first_ratio (x y : ℝ) :
    slope (coords A B C) x y = (248831 * x - 40951 * y) / 407882 := by
  have hu := u_pos scale_pos
  simp [slope, sum_weights, weights]
  field_simp
  ring

/-- The two diagonal coefficients are both strictly negative. -/
def numerator (x y : ℝ) : ℝ :=
  -8869536167758632 * x ^ 2 - 290951705024448336 * x * y - 2249828386889557032 * y ^ 2

theorem second_value (x y : ℝ) :
    second (coords A B C) (lift x y (slope (coords A B C) x y)) =
      15 / 16 * w scale * numerator x y / 407882 ^ 2 := by
  have hw (i : Fin 4) : w (coords A B C i) = w scale * (![1, 12, 9, 10] i : ℝ) ^ 7 := by
    simpa only [Nat.cast_ofNat, w] using congrFun (powers 7) i
  rw [first_ratio]
  simp [lift, second, hw, numerator]
  ring

theorem curvature_eq (x y : ℝ) :
    curvature A B x y = 5 * numerator x y / (4 * scale * 407882 ^ 3) := by
  have hw := w_pos scale_pos
  have hs := scale_pos
  rw [(graph.derivatives x y).2, second_value, sum_weights, ← w_mul scale_pos]
  field_simp
  ring

theorem curvature_a :
    curvature A B 1 0 = -1369398896567512123 / 8143008094239956160 := by
  rw [curvature_eq]
  norm_num [numerator, scale]

end Taxicab

/-- Reflection cancels the mixed term. One of two points works in every direction. -/
theorem negative_direction (x y : ℝ) (hxy : x ≠ 0 ∨ y ≠ 0) :
    ∃ a b c, Graph a b c ∧ curvature a b x y < 0 := by
  open Taxicab in
    have hn : numerator x y + numerator x (-y) < 0 := by
      unfold numerator
      rcases hxy with hx | hy
      · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y]
      · nlinarith [sq_pos_of_ne_zero hy, sq_nonneg x]
    have hp : 0 < 4 * scale * 407882 ^ 3 := by
      have := scale_pos
      positivity
    by_cases h : numerator x y < 0
    · refine ⟨A, B, C, graph, ?_⟩
      rw [curvature_eq]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) h) hp
    · refine ⟨A, -B, C, graph.reflect, ?_⟩
      rw [graph.curvature_reflect, curvature_eq]
      exact div_neg_of_neg_of_pos (by linarith) hp

theorem positive_direction (x y : ℝ) (hxy : x ≠ 0 ∨ y ≠ 0) :
    ∃ a b c, Graph a b c ∧ 0 < curvature a b x y := by
  obtain ⟨a, b, c, h, hn⟩ := negative_direction y x hxy.symm
  refine ⟨b, a, 1 - c, h.swap, ?_⟩
  rw [h.curvature_swap]
  exact neg_pos.mpr hn

theorem Graph.not_convex {x y : ℝ} (h : Graph a b c) (hn : curvature a b x y < 0)
    {S : Set ℝ} (hS : S ∈ 𝓝 0) : ¬ ConvexOn ℝ S (slice a b x y) := by
  intro hc
  have hd := (h.smooth x y).1.eventually (by norm_num)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hS hd)
  have hm := (hc.subset (Set.Subset.trans hb Set.inter_subset_left)
    (convex_ball _ _)).monotoneOn_deriv fun t ht =>
      (show ContDiffAt ℝ 2 (slice a b x y) t from (hb ht).2).differentiableAt (by norm_num)
  have hnn := hm.derivWithin_nonneg (x := 0)
  rw [derivWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr)] at hnn
  exact hn.not_ge hnn

theorem not_convex_a :
    ¬ ConvexOn ℝ {t : ℝ | |Taxicab.A + t| + |Taxicab.B| < 1}
      (fun t => height (Taxicab.A + t) Taxicab.B) := by
  have hn := Taxicab.graph.not_convex (x := 1) (y := 0)
    (by rw [Taxicab.curvature_a]; norm_num)
    (S := {t : ℝ | |Taxicab.A + t| + |Taxicab.B| < 1})
  have hs : {t : ℝ | |Taxicab.A + t| + |Taxicab.B| < 1} ∈ 𝓝 0 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds
      (by norm_num [Taxicab.A, Taxicab.B])
  have he := hn hs
  unfold slice at he
  simpa using he

end
end Max.Hypotheses.Electrostatics.Balanced
