import Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Rim

/-! # From a physical maximum to genuine spherical sections

At a planar maximum of positive ordinate the osculating section has radius zero.
Along the branch of regular profile maxima, lowering its intercept produces positive
squared height to first order. The continued maxima therefore become genuine constrained
maxima on every sufficiently small upper hemisphere about the original point.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Birth

open Chart Plane Cell Section Filter Topology Set Challenge

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l : Fin n}
  {x z : Param} {t a b r : ℝ} {w : ℝ → Param} {X : Space}

/-- The intercept that cuts out radius r about x. -/
def level (x : Param) (r : ℝ) : ℝ := C x - r ^ 2 / (2 * x.2)

/-- The open upper hemisphere. Its equator is excluded. -/
def hemisphere (x : Param) (r : ℝ) : Set Space :=
  {X | 0 < X 2 ∧ dist X (snap x) = r}

theorem contact (hy : 0 < x.2) : Rim.Q (A x) (B x) (C x) x = 0 := by
  unfold Rim.Q A B C
  rw [Circle.circ_osc _ _ _ hy.ne']
  simp

theorem sphere (hy : 0 < x.2) (hr : 0 ≤ r) :
    upper (A x) (B x) (level x r) = hemisphere x r := by
  ext Y
  change 0 < Y 2 ∧ _ = 0 ↔ 0 < Y 2 ∧ dist Y (snap x) = r
  rw [← sq_eq_sq₀ dist_nonneg hr, EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs]
  unfold A B level C Circle.oscA Circle.oscB Circle.oscC
  change 0 < Y 2 ∧ _ = 0 ↔ 0 < Y 2 ∧
    (Y 0 - x.1) ^ 2 + (Y 1 - x.2) ^ 2 + (Y 2 - 0) ^ 2 = r ^ 2
  field_simp
  exact and_congr_right fun _ => by constructor <;> intro e <;> linarith

theorem lower (hy : 0 < x.2) (hr : 0 < r) : level x r < C x := by
  exact sub_lt_self _ (by positivity)

theorem approach (hy : 0 < x.2) : Tendsto (level x) (𝓝[>] 0) (𝓝[<] (C x)) := by
  have h : ContinuousAt (level x) 0 := by unfold level; fun_prop
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa [level] using (h.continuousWithinAt (s := Ioi 0)).tendsto
  filter_upwards [self_mem_nhdsWithin] with r hr using lower hy hr

theorem initial (hp : Marks p k l) (hx : snap x ∉ range p) (hy : 0 < x.2)
    (mx : Local.NondegenerateLocalMax (Contact.physical p q) x) :
    Sweep.Peak p q k l (A x) (B x) (C x) (u x) :=
  ⟨Rim.regular hp.plane hx hy (contact hy),
    Cell.surface_max hp hx hy (Contact.osculating_maximum hp.plane hx hy mx)⟩

/-- Squared height equals squared radius minus squared horizontal displacement. -/
theorem height (hy : 0 < x.2) (t : ℝ) (z : Param) :
    arg (A x) (B x) t z = 2 * x.2 * (C x - t) -
      Contact.normSq ((sx z, sy (A x) (B x) t z) - x) := by
  simp only [arg, sy, A, B, C, Circle.oscA, Circle.oscB, Circle.oscC,
    Contact.normSq, Prod.fst_sub, Prod.snd_sub]
  field_simp
  ring

/-- The first derivative of squared height is independent of the branch velocity. -/
theorem height_deriv (hy : 0 < x.2) (hw : w (C x) = u x)
    (hd : DifferentiableAt ℝ w (C x)) :
    HasDerivAt (fun t => arg (A x) (B x) t (w t)) (-(2 * x.2)) (C x) := by
  let g (t : ℝ) : Param := (sx (w t), sy (A x) (B x) t (w t))
  have gx : g (C x) = x := by simp [g, hw, sx_u, Rim.sy_eq, contact hy]
  have hp := u_pos hy
  rw [← hw] at hp
  have dx := ((smooth_sx hp.1 hp.2).differentiableAt (by decide)).comp (C x) hd
  have ds := ((smooth_sw hp.1 hp.2).differentiableAt (by decide)).comp (C x) hd
  have dg : DifferentiableAt ℝ g (C x) :=
    dx.prodMk ((ds.const_mul (A x) |>.add (dx.const_mul (B x))).add differentiableAt_id)
  have e := Contact.distance_deriv dg.hasDerivAt x
  simp only [gx, sub_self, Contact.dot, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero,
    mul_zero] at e
  simp only [height hy]
  exact ((((hasDerivAt_id' (C x)).const_sub (C x)).const_mul (2 * x.2)).sub e).congr_deriv
    (by ring)

private theorem left_positive {g : ℝ → ℝ} {c d : ℝ}
    (h : HasDerivAt g d c) (hc : g c = 0) (hd : d < 0) :
    ∀ᶠ t in 𝓝[<] c, 0 < g t := by
  have lim : Tendsto (slope g c) (𝓝[<] c) (𝓝 d) :=
    h.tendsto_slope.mono_left (nhdsWithin_mono c fun _ ht => (mem_Iio.mp ht).ne)
  filter_upwards [lim.eventually (gt_mem_nhds hd), self_mem_nhdsWithin] with t hs ht
  change t < c at ht
  change slope g c t < 0 at hs
  rw [slope_def_field, hc, sub_zero, div_neg_iff] at hs
  exact hs.elim (fun h => h.1) (fun h => (not_lt.mpr ht.le (sub_pos.mp h.2)).elim)

theorem enters (hy : 0 < x.2) (hw : w (C x) = u x)
    (hd : DifferentiableAt ℝ w (C x)) :
    ∀ᶠ t in 𝓝[<] (C x), w t ∈ domain (A x) (B x) t := by
  have e : arg (A x) (B x) (C x) (w (C x)) = 0 := by
    simp [hw, Rim.arg_eq, contact hy]
  have pos := left_positive (height_deriv hy hw hd) e (by linarith)
  have near : ∀ᶠ t in 𝓝 (C x), w t ∈ region :=
    hd.continuousAt.eventually (region_open.eventually_mem (hw.symm ▸ u_mem hy))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds near, pos] with t h g
  exact ⟨h.1, h.2.1, g⟩

theorem lift_peak (hp : Marks p k l) (hz : z ∈ domain a b t)
    (mz : Sweep.Peak p q k l a b t z) :
    Maximum (potential q p) a b t (lift a b t z) := by
  have h := lift_mem hz
  apply (max_iff h).mpr
  refine Cone.nondegenerate_congr ?_ (germ hp q h).symm
  rw [coord_lift hz]
  exact mz.2

/-- The continued branch lies on the physical side of the rim for all small radii. -/
theorem start (hp : Marks p k l) (hx : snap x ∉ range p) (hy : 0 < x.2)
    (mx : Local.NondegenerateLocalMax (Contact.physical p q) x) :
    ∃ w : ℝ → Param, w (C x) = u x ∧ ContDiffAt ℝ 1 w (C x) ∧
      (∀ᶠ t in 𝓝 (C x), Sweep.Peak p q k l (A x) (B x) t (w t)) ∧
      ∀ᶠ t in 𝓝[<] (C x), Maximum (potential q p) (A x) (B x) t
        (lift (A x) (B x) t (w t)) := by
  obtain ⟨w, hw, hd, h⟩ := Sweep.branch (initial hp hx hy mx)
  refine ⟨w, hw, hd, h, ?_⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h,
    enters hy hw (hd.differentiableAt one_ne_zero)] with t m e using lift_peak hp e m

/-- Every sufficiently small upper hemisphere has exactly one local maximum,
which is intrinsically nondegenerate. -/
theorem small (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (hx : snap x ∉ range p) (hy : 0 < x.2)
    (mx : Local.NondegenerateLocalMax (Contact.physical p q) x) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ X, Maximum (potential q p) (A x) (B x) (level x r) X ∧
      ∀ Y ∈ hemisphere x r, IsLocalMaxOn (potential q p) (hemisphere x r) Y ↔ Y = X := by
  obtain ⟨w, _, _, _, h⟩ := start hp hx hy mx
  filter_upwards [(approach hy).eventually h, self_mem_nhdsWithin] with r hr hpos
  refine ⟨_, hr, ?_⟩
  rw [← sphere hy (le_of_lt hpos)]
  intro Y hY
  exact ⟨fun m => (Section.unique hp hq hr hY m).symm, fun e => e.symm ▸ hr.2.1⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Birth
