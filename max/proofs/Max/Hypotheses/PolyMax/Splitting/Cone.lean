import Max.Hypotheses.PolyMax.Splitting.Angular

/-! # Truncated cones over the transverse disk

The two signs of the spatial scale give disjoint cones away from the
vertex. Compactness includes the vertex, so only positive displacement
magnitudes are tested for interiority later.
-/

namespace Max.Hypotheses.PolyMax.PowerSection

open Filter Topology Set Metric

set_option autoImplicit false
noncomputable section

variable {H : Space → Space} {b : Space} (s : PowerSection H b)
  {x : Space} {u t d R : ℝ} {z : ℂ}

def height (x y : Space) : ℝ := (s.chart.symm (y - x)).1

@[simp] theorem height_self (x : Space) : s.height x x = 0 := by simp [height]

@[simp] theorem height_point (x : Space) (t : ℝ) (z : ℂ) :
    s.height x (s.point x t z) = t := by
  simp [height, point, ← map_smul]

theorem point_ne (x : Space) (ht : t ≠ 0) (z : ℂ) : s.point x t z ≠ x := by
  intro h
  exact ht (by simpa using congrArg (s.height x) h)

/-- The scale runs from zero to `u * d`, with either orientation. -/
def cone (x : Space) (u d R : ℝ) : Set Space :=
  (fun w : ℝ × ℂ => s.point x (u * w.1) w.2) '' (Icc 0 d ×ˢ closedBall 0 R)

theorem cone_compact (x : Space) (u d R : ℝ) : IsCompact (s.cone x u d R) := by
  refine (isCompact_Icc.prod (isCompact_closedBall _ _)).image ?_
  unfold point
  fun_prop

theorem cone_mem_nhds (x : Space) (hu : u ≠ 0) (ht : t ∈ Ioo 0 d) (hz : z ∈ ball 0 R) :
    s.cone x u d R ∈ 𝓝 (s.point x (u*t) z) := by
  let w (y : Space) := s.chart.symm (y - x)
  let a := s.point x (u*t) z
  have hw : w a = (u*t, (u*t) • z) := by
    simp [w, a, point, ← map_smul]
  have ne := mul_ne_zero hu ht.1.ne'
  have n : (w a).1 ≠ 0 := hw.symm ▸ ne
  have c : ContinuousAt w a := by unfold w; fun_prop
  have scale : (w a).1 / u ∈ Ioo 0 d := by simpa [hw,hu] using ht
  have angle : ((w a).1)⁻¹ • (w a).2 ∈ ball (0 : ℂ) R := by
    rw [hw]
    exact (inv_smul_smul₀ ne z).symm ▸ hz
  filter_upwards [(c.fst.div_const u).eventually (isOpen_Ioo.eventually_mem scale),
    ((c.fst.inv₀ n).smul c.snd).eventually (isOpen_ball.eventually_mem angle),
    c.fst.eventually_ne n] with y h₁ h₂ hy
  refine ⟨((w y).1 / u, ((w y).1)⁻¹ • (w y).2),
    ⟨Ioo_subset_Icc_self h₁,ball_subset_closedBall h₂⟩,?_⟩
  dsimp only [point]
  rw [mul_div_cancel₀ _ hu, ← map_smul]
  have he : (w y).1 • ((1 : ℝ), ((w y).1)⁻¹ • (w y).2) = w y :=
    Prod.ext (mul_one _) (smul_inv_smul₀ hy _)
  rw [he]
  simp [w]

theorem eventually_on_disk {P : Space → Prop} (u R : ℝ) (h : ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ closedBall (0 : ℂ) R, P (s.point x (u * t) z) := by
  refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun z _ => ?_
  have hc : Continuous (fun w : ℝ × ℂ => s.point x (u * w.1) w.2) := by
    unfold point
    fun_prop
  exact (hc.tendsto (0,z)).eventually (by simpa using h)

end
end Max.Hypotheses.PolyMax.PowerSection
