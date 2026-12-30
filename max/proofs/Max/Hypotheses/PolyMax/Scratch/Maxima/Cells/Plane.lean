import Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Section

/-! # The planar chart and the Hessian at a critical point

Restricting the potential to the site plane gives a function of (x,y). On y > 0 the
inverse distances to the marks are regular coordinates. Pulling a critical point back
along an immersion preserves a strictly negative Hessian. This supplies the missing
change of coordinates when the upper spatial section has collapsed to a point.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Plane

open Chart Filter Topology

set_option autoImplicit false
noncomputable section

section Composition

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {x : E} {f : E → G} {g : G → ℝ}

/-- Hessian chain rule at a critical point, with both slots kept explicit. -/
theorem hess_comp (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g (f x))
    (crit : fderiv ℝ g (f x) = 0) (v w : E) :
    Local.hess (g ∘ f) x v w =
      Local.hess g (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) := by
  have df := (hf.differentiableAt (by decide)).hasFDerivAt
  have d₂f := ((hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt
  have d₂g := ((hg.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt
  have D := (d₂g.comp x df).clm_comp d₂f
  have e : fderiv ℝ (g ∘ f) =ᶠ[𝓝 x]
      fun y => (fderiv ℝ g (f y)).comp (fderiv ℝ f y) := by
    filter_upwards [hf.eventually (by decide),
      hf.continuousAt.eventually (hg.eventually (by decide))] with y hy hy'
    exact fderiv_comp y (hy'.differentiableAt (by decide)) (hy.differentiableAt (by decide))
  unfold Local.hess
  rw [(D.congr_of_eventuallyEq e).fderiv]
  simp [crit]

/-- Transport nondegeneracy to an immersed parametrization. -/
theorem max_comp (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g (f x))
    (inj : Function.Injective (fderiv ℝ f x)) (mx : Local.NondegenerateLocalMax g (f x)) :
    Local.NondegenerateLocalMax (g ∘ f) x := by
  refine ⟨mx.1.comp_continuous hf.continuousAt, fun v hv => ⟨v, ?_⟩⟩
  rw [iteratedFDeriv_two_apply]
  change Local.hess (g ∘ f) x v v ≠ 0
  rw [hess_comp hf hg mx.1.fderiv_eq_zero]
  exact (Local.hess_neg hg mx _ (fun e => hv (inj (e.trans (map_zero _).symm)))).ne

end Composition

/-- The actual inclusion into the site plane. -/
def snap (z : Param) : Space := !₂[z.1, z.2, 0]

/-- The in-plane projection. -/
def flat (X : Space) : Param := (X 0, X 1)

/-- The chart of the upper half-plane. -/
def u (z : Param) : Param := (TwoSided.uA z.1 z.2, TwoSided.uB z.1 z.2)

/-- Squared in-plane height reconstructed from inverse distances. -/
def heightSq (w : Param) : ℝ := sw w - sx w ^ 2

/-- Inverse of u on its open domain. -/
def point (w : Param) : Param := (sx w, Real.sqrt (heightSq w))

def region : Set Param := {w | 0 < w.1 ∧ 0 < w.2 ∧ 0 < heightSq w}

variable {z w : Param}

theorem smooth_snap (z : Param) : ContDiffAt ℝ 2 snap z := by
  apply contDiffAt_euclidean.mpr
  intro i
  fin_cases i
  · exact contDiffAt_fst
  · exact contDiffAt_snd
  · exact contDiffAt_const

theorem smooth_flat (X : Space) : ContDiffAt ℝ 2 flat X :=
  (contDiffAt_piLp_apply 2).prodMk (contDiffAt_piLp_apply 2)

theorem planar_max_iff {V : Space → ℝ} (z : Param) :
    IsLocalMaxOn V {X | X 2 = 0} (snap z) ↔ IsLocalMax (V ∘ snap) z := by
  have e : ∀ X : Space, X 2 = 0 → snap (flat X) = X := by
    intro X h
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact h.symm
  constructor
  · intro h
    have hn := eventually_nhdsWithin_iff.mp h
    filter_upwards [(smooth_snap z).continuousAt.eventually hn] with y hy using hy rfl
  · intro h
    apply eventually_nhdsWithin_iff.mpr
    have hm : IsLocalMax (V ∘ snap) (flat (snap z)) := h
    filter_upwards [hm.comp_continuous (smooth_flat (snap z)).continuousAt] with Y hY hY'
    simpa only [Function.comp_apply, e Y hY', e (snap z) rfl] using hY

theorem coord_snap (z : Param) : coord (snap z) = u z := by
  simp [coord, snap, TwoSided.vA, TwoSided.vB, u, TwoSided.uA, TwoSided.uB]

theorem u_pos (hz : 0 < z.2) : 0 < (u z).1 ∧ 0 < (u z).2 :=
  ⟨TwoSided.uA_pos _ hz, TwoSided.uB_pos _ hz⟩

theorem sx_u (z : Param) : sx (u z) = z.1 := by
  rw [← coord_snap, sx_coord]
  rfl

theorem sw_u (z : Param) : sw (u z) = z.1 ^ 2 + z.2 ^ 2 := by
  rw [← coord_snap, sw_coord]
  simp [snap]

theorem heightSq_u (z : Param) : heightSq (u z) = z.2 ^ 2 := by
  rw [heightSq, sx_u, sw_u]
  ring

theorem u_mem (hz : 0 < z.2) : u z ∈ region :=
  ⟨(u_pos hz).1, (u_pos hz).2, by rw [heightSq_u]; exact pow_pos hz _⟩

theorem point_u (hz : 0 < z.2) : point (u z) = z := by
  rw [point, sx_u, heightSq_u, Real.sqrt_sq hz.le]

theorem u_inj (hz : 0 < z.2) (hw : 0 < w.2) (e : u z = u w) : z = w :=
  (point_u hz).symm.trans ((congrArg point e).trans (point_u hw))

theorem u_point (hw : w ∈ region) : u (point w) = w := by
  have ra : (sx w + 1) ^ 2 + heightSq w = (w.1⁻¹) ^ 2 := by
    unfold heightSq sw sx
    ring
  have rb : (sx w - 1) ^ 2 + heightSq w = (w.2⁻¹) ^ 2 := by
    unfold heightSq sw sx
    ring
  simp only [u, point, TwoSided.uA, TwoSided.uB, Real.sq_sqrt hw.2.2.le, ra, rb,
    Real.sqrt_sq (inv_pos.mpr hw.1).le, Real.sqrt_sq (inv_pos.mpr hw.2.1).le, inv_inv]

theorem smooth_u (hz : 0 < z.2) : ContDiffAt ℝ 2 u z := by
  apply ContDiffAt.prodMk
  · exact ((((contDiffAt_fst.add contDiffAt_const).pow 2).add
      (contDiffAt_snd.pow 2)).sqrt (by dsimp; positivity)).inv (by dsimp; positivity)
  · exact ((((contDiffAt_fst.sub contDiffAt_const).pow 2).add
      (contDiffAt_snd.pow 2)).sqrt (by dsimp; positivity)).inv (by dsimp; positivity)

theorem smooth_point (hw : w ∈ region) : ContDiffAt ℝ 2 point w :=
  (smooth_sx hw.1 hw.2.1).prodMk
    (((smooth_sw hw.1 hw.2.1).sub ((smooth_sx hw.1 hw.2.1).pow 2)).sqrt hw.2.2.ne')

theorem region_open : IsOpen region := by
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  have hs : ContDiffAt ℝ 2 heightSq w :=
    (smooth_sw hw.1 hw.2.1).sub ((smooth_sx hw.1 hw.2.1).pow 2)
  have ha := continuous_fst.continuousAt.eventually (lt_mem_nhds hw.1)
  have hb := continuous_snd.continuousAt.eventually (lt_mem_nhds hw.2.1)
  have hc := hs.continuousAt.eventually (lt_mem_nhds hw.2.2)
  filter_upwards [ha, hb, hc] with t a b c using ⟨a, b, c⟩

theorem deriv_point_inj (hw : w ∈ region) : Function.Injective (fderiv ℝ point w) := by
  have e : (u ∘ point) =ᶠ[𝓝 w] id := by
    filter_upwards [region_open.mem_nhds hw] with t ht using u_point ht
  have d := e.fderiv_eq (𝕜 := ℝ)
  have hp : 0 < (point w).2 := Real.sqrt_pos.mpr hw.2.2
  rw [fderiv_comp w ((smooth_u hp).differentiableAt (by decide))
    ((smooth_point hw).differentiableAt (by decide)), fderiv_id] at d
  apply Function.LeftInverse.injective (g := fderiv ℝ u (point w))
  intro v
  exact congrArg (fun L : Param →L[ℝ] Param => L v) d

/-- An ordinary planar nondegenerate maximum remains nondegenerate in inverse distances. -/
theorem in_chart {f G : Param → ℝ} (hz : 0 < z.2) (hs : ContDiffAt ℝ 2 f z)
    (mx : Local.NondegenerateLocalMax f z) (e : f = G ∘ u) :
    Local.NondegenerateLocalMax G (u z) := by
  have hs' : ContDiffAt ℝ 2 f (point (u z)) := by rwa [point_u hz]
  have mx' : Local.NondegenerateLocalMax f (point (u z)) := by rwa [point_u hz]
  apply Cone.nondegenerate_congr
    (max_comp (smooth_point (u_mem hz)) hs' (deriv_point_inj (u_mem hz)) mx')
  filter_upwards [region_open.mem_nhds (u_mem hz)] with t ht
  simp only [e, Function.comp_apply, u_point ht]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Plane
