import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.Ridge
import Max.Hypotheses.PolyMax.Lone.Minimum

/-! # The actual local maximum on a circle

At a candidate equilibrium the charged potential has zero ambient gradient and
differs from the background by a constant on the circle. Its Hessian on a tangent
direction therefore gives the second variation along the circle. We use normalized
chords to obtain strict local maximality, and differentiable circle paths in every
tangent direction for the converse.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeCircle

open Electrostatics Challenge Filter Topology Function Ridge NormedSpace Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k : Fin n} {v x z : Space}
  {b : ℝ}

/-- The circle about c in the plane at the radius of x. -/
def circle (v : Space) (b : ℝ) (c x : Space) :=
  {y : Space | ⟪v, y⟫ = b ∧ dist y c = dist x c}

/-- A nondegenerate maximum of the background on the actual circle. The second
variation is nonzero in every nonzero circle tangent. In a plane the tangent
space of the circle is one-dimensional. -/
def CircleMaximum (p : Fin n → Space) (q : Fin n → ℝ) (k : Fin n) (v : Space) (b : ℝ)
    (x : Space) : Prop :=
  (∀ j, x ≠ p j) ∧ ⟪v, x⟫ = b ∧
    IsLocalMaxOn (potential (update q k 0) p) (circle v b (p k) x) x ∧
    ∀ z : Space, ⟪v, z⟫ = 0 → ⟪x - p k, z⟫ = 0 → z ≠ 0 →
      iteratedFDeriv ℝ 2 (potential (update q k (charge p q k x)) p) x ![z, z] ≠ 0

/-- Uniform angular negativity on a compact cone of directions close to the tangent. -/
private theorem tangent_cone (away : ∀ j, x ≠ p j)
    (neg : ∀ z : Space, ⟪v, z⟫ = 0 → ⟪x - p k, z⟫ = 0 → z ≠ 0 →
      iteratedFDeriv ℝ 2 (potential q p) x ![z, z] < 0) :
    ∃ ε > 0, ∀ z : Space, ‖z‖ = 1 → ⟪v, z⟫ = 0 → |⟪x - p k, z⟫| ≤ ε →
      iteratedFDeriv ℝ 2 (potential q p) x ![z, z] < 0 := by
  let K := Metric.sphere (0 : Space) 1 ∩ {u | ⟪v, u⟫ = 0}
  have compact : IsCompact K :=
    (isCompact_sphere _ _).inter_right (isClosed_eq (by fun_prop) continuous_const)
  have unif : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ z ∈ K, |⟪x - p k, z⟫| ≤ ε →
      iteratedFDeriv ℝ 2 (potential q p) x ![z, z] < 0 := by
    apply compact.eventually_forall_of_forall_eventually
    intro u hu
    by_cases ht : ⟪x - p k, u⟫ = 0
    · have ne : u ≠ 0 := by
        have hn : ‖u‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hu.1
        exact norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
      have hn := neg u hu.2 ht ne
      rw [hessian_apply away] at hn
      have hc : Continuous (fun y : ℝ × Space => -⟪fderiv ℝ (field p q) x y.2, y.2⟫) := by
        fun_prop
      filter_upwards [(hc.tendsto (0, u)).eventually (gt_mem_nhds hn)] with w hw _
      rwa [hessian_apply away]
    · have hc : Continuous (fun y : ℝ × Space => |⟪x - p k, y.2⟫| - y.1) := by fun_prop
      have hp : 0 < |⟪x - p k, u⟫| - 0 := by simpa using abs_pos.mpr ht
      filter_upwards [(hc.tendsto (0, u)).eventually (lt_mem_nhds hp)] with w hw h
      exact ((sub_pos.mp hw).not_ge h).elim
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hp, hε⟩ := (hpos.and
    (unif.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))).exists
  exact ⟨ε, hp, fun u hu hv => hε u ⟨by rw [Metric.mem_sphere, dist_zero_right, hu], hv⟩⟩

private theorem chord {c y : Space} (same : dist y c = dist x c) (ne : y ≠ x) :
    ⟪x - c, normalize (y - x)⟫ = -(‖y - x‖ / 2) := by
  have e : ‖x - c + (y - x)‖ = ‖x - c‖ := by
    rw [show x - c + (y - x) = y - c by abel, ← dist_eq_norm, ← dist_eq_norm, same]
  have sq := congrArg (fun t => t ^ 2) e
  simp only [norm_add_sq_real] at sq
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne)
  rw [NormedSpace.normalize, real_inner_smul_right]
  field_simp
  linarith

/-- Strict maximality on the actual circle of every ridge point. -/
theorem strict_max (level : ∀ j, ⟪v, p j⟫ = b) (h : Point p q k v b x) :
    ∀ᶠ y in 𝓝 x, y ∈ circle v b (p k) x → y ≠ x →
      potential (update q k 0) p y < potential (update q k 0) p x := by
  let Q := update q k (charge p q k x)
  have eq := (point_iff level).mp h
  obtain ⟨ε, hp, cone⟩ := tangent_cone h.1 eq.2.2
  let K := Metric.sphere (0 : Space) 1 ∩ {u | ⟪v, u⟫ = 0} ∩ {u | |⟪x - p k, u⟫| ≤ ε}
  have compact : IsCompact K :=
    ((isCompact_sphere _ _).inter_right (isClosed_eq (by fun_prop) continuous_const)).inter_right
      (isClosed_le (by fun_prop) continuous_const)
  have up (u) (hu : u ∈ K) : 0 < Mountain.Local.curvature (-potential Q p) x u := by
    have hn : ‖u‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hu.1.1
    have ht := iteratedFDeriv_two_apply (𝕜 := ℝ) (-potential Q p) x ![u, u]
    rw [iteratedFDeriv_neg, Pi.neg_apply, ContinuousMultilinearMap.neg_apply] at ht
    exact (neg_pos.mpr (cone u hn hu.1.2 hu.2)).trans_eq ht
  have crit : fderiv ℝ (potential Q p) x = 0 := by
    rw [fderiv_kelvin_potential h.1, show field p Q x = 0 from (mem_iff.mp eq.1).2,
      map_zero, neg_zero]
  obtain ⟨r, hr, rays⟩ := Mountain.Local.rays Filter.univ_mem
    (Lone.smooth (q := Q) h.1).neg compact (Or.inr up)
  filter_upwards [Metric.ball_mem_nhds x hr, Metric.ball_mem_nhds x hp] with y hy hy' cy ne
  have diff := sub_ne_zero.mpr ne
  have len := norm_pos_iff.mpr diff
  have mem : normalize (y - x) ∈ K := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right, norm_normalize diff]
    · change ⟪v, normalize (y - x)⟫ = 0
      rw [NormedSpace.normalize, real_inner_smul_right, inner_sub_right, cy.1, h.2.1,
        sub_self, mul_zero]
    · change |⟪x - p k, normalize (y - x)⟫| ≤ ε
      rw [chord cy.2 ne, abs_neg, abs_of_pos (by positivity)]
      have e : ‖y - x‖ < ε := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hy'
      linarith
  have step : ‖y - x‖ ∈ Ioc (0 : ℝ) r :=
    ⟨len, (dist_eq_norm y x).symm.le.trans (Metric.mem_ball.mp hy).le⟩
  have slope : 0 ≤ fderiv ℝ (-potential Q p) x (normalize (y - x)) := by
    rw [fderiv_neg, crit, neg_zero]
    exact le_rfl
  have hlt := (rays.self_of_nhds _ mem).2 slope _ step
  rw [norm_smul_normalize, add_sub_cancel] at hlt
  have d : potential Q p y < potential Q p x := neg_lt_neg_iff.mp hlt
  rw [potential_change p q k (charge p q k x) 0 y,
    potential_change p q k (charge p q k x) 0 x, cy.2] at d
  exact lt_of_add_lt_add_right d

private theorem circle_path {c : Space} (away : x ≠ c) (plane : ⟪v, x⟫ = b)
    (center : ⟪v, c⟫ = b) (hz : ⟪v, z⟫ = 0) (ht : ⟪x - c, z⟫ = 0) :
    ∃ V : ℝ → Space, V 0 = z ∧ DifferentiableAt ℝ V 0 ∧
      ∀ t : ℝ, x + t • V t ∈ circle v b c x := by
  let w := x - c
  let a := ‖z‖ ^ 2 / (4 * ‖w‖ ^ 2)
  let D (t : ℝ) := 1 + a * t ^ 2
  let V (t : ℝ) := (D t)⁻¹ • (z - (2 * a * t) • w)
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr away)
  have ha : 0 ≤ a := by unfold a; positivity
  have hd (t : ℝ) : 0 < D t := by unfold D; positivity
  have flat : ⟪v, w⟫ = 0 := by rw [show w = x - c from rfl, inner_sub_right, plane,
    center, sub_self]
  have hw : ⟪z, w⟫ = 0 := by rw [real_inner_comm]; exact ht
  have hw' : ⟪w, z⟫ = 0 := ht
  refine ⟨V, by simp [V, D], ?_, ?_⟩
  · have hD : DifferentiableAt ℝ D 0 := by unfold D; fun_prop
    exact (hD.inv (hd 0).ne').smul (by fun_prop)
  · intro t
    refine ⟨?_, ?_⟩
    · simp only [V, inner_add_right, real_inner_smul_right, inner_sub_right, plane,
        flat, hz, mul_zero, sub_zero, add_zero]
    · rw [dist_eq_norm, dist_eq_norm, show x + t • V t - c = w + t • V t by
        unfold w
        abel]
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      change ‖w + t • V t‖ ^ 2 = ‖w‖ ^ 2
      rw [norm_add_sq_real]
      simp only [V, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_sq_real,
        inner_sub_right, real_inner_smul_right, hw, hw', real_inner_self_eq_norm_sq]
      have hd' := (hd t).ne'
      field_simp
      unfold D a
      field_simp
      ring

/-- On a circle the local maximum condition implies angular stationarity even if
the constrained Hessian vanishes. -/
theorem angular_of_local (level : ∀ j, ⟪v, p j⟫ = b) (plane : ⟪v, x⟫ = b)
    (away : ∀ j, x ≠ p j)
    (hm : IsLocalMaxOn (potential (update q k 0) p) (circle v b (p k) x) x) :
    Angular p q k v x := by
  intro z hv ht
  obtain ⟨V, hV, hd, path⟩ := circle_path (away k) plane (level k) hv ht
  let g (t : ℝ) := x + t • V t
  have origin : g 0 = x := by simp [g]
  have dg : HasDerivAt g z 0 := by
    simpa [g, hV] using ((hasDerivAt_id' (0 : ℝ)).smul hd.hasDerivAt).const_add x
  have localMax : IsLocalMax (potential (update q k 0) p ∘ g) 0 := by
    change ∀ᶠ t in 𝓝 0, potential (update q k 0) p (g t) ≤ potential (update q k 0) p (g 0)
    have h : Tendsto g (𝓝 0) (𝓝 x) := origin ▸ dg.continuousAt
    rw [origin]
    filter_upwards [h.eventually (eventually_nhdsWithin_iff.mp hm)] with t ht
    exact ht (path t)
  have hs := ((Lone.smooth (q := update q k 0) away).differentiableAt (by decide))
  have eq := localMax.hasDerivAt_eq_zero (hs.hasFDerivAt.comp_hasDerivAt_of_eq 0 dg origin.symm)
  rw [fderiv_kelvin_potential away] at eq
  exact neg_eq_zero.mp eq

private theorem second_nonpos (he : x ∈ equilibria q p)
    (hm : IsLocalMaxOn (potential q p) (circle v b (p k) x) x)
    (V : ℝ → Space) (hd : DifferentiableAt ℝ V 0)
    (path : ∀ t : ℝ, x + t • V t ∈ circle v b (p k) x) :
    iteratedFDeriv ℝ 2 (potential q p) x ![V 0, V 0] ≤ 0 := by
  by_contra! up
  have away := (mem_iff.mp he).1
  have hF : fderiv ℝ (potential q p) x = 0 := by
    rw [fderiv_kelvin_potential away, (mem_iff.mp he).2, map_zero, neg_zero]
  have hc : Continuous (fun u => -⟪fderiv ℝ (field p q) x u, u⟫) := by fun_prop
  rw [hessian_apply away] at up
  obtain ⟨ε, hp, sub⟩ := Metric.mem_nhds_iff.mp ((hc.tendsto (V 0)).eventually (lt_mem_nhds up))
  let K := Metric.closedBall (V 0) (ε / 2)
  have pos : 0 < ε / 2 := half_pos hp
  have raise (u) (hu : u ∈ K) : 0 < Mountain.Local.curvature (potential q p) x u := by
    have hi : u ∈ Metric.ball (V 0) ε :=
      Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hu).trans_lt (half_lt_self hp))
    have e := iteratedFDeriv_two_apply (𝕜 := ℝ) (potential q p) x ![u, u]
    rw [hessian_apply away] at e
    exact (show 0 < -⟪fderiv ℝ (field p q) x u, u⟫ from sub hi).trans_eq e
  obtain ⟨r, hr, rays⟩ := Mountain.Local.rays Filter.univ_mem (Lone.smooth away)
    (isCompact_closedBall _ _) (Or.inr raise)
  have hV : ∀ᶠ t in 𝓝 (0 : ℝ), V t ∈ K :=
    hd.continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds _ pos)
  have hg : Tendsto (fun t => x + t • V t) (𝓝 (0 : ℝ)) (𝓝 x) := by
    have cont : ContinuousAt (fun t : ℝ => x + t • V t) 0 := by
      have := hd.continuousAt
      fun_prop
    simpa [ContinuousAt] using cont
  have cmp := hg.eventually (eventually_nhdsWithin_iff.mp hm)
  obtain ⟨t, ht, hv, hp⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT hr)).and
    ((hV.and cmp).filter_mono nhdsWithin_le_nhds)).exists
  exact ((rays.self_of_nhds _ hv).2 (by rw [hF]; exact le_rfl) _ ht).not_ge (hp (path t))

/-- The derivative test for ridge points and the actual nondegenerate circle maximum
condition are equivalent. -/
theorem point_iff_circleMaximum (level : ∀ j, ⟪v, p j⟫ = b) :
    Point p q k v b x ↔ CircleMaximum p q k v b x := by
  constructor
  · intro h
    refine ⟨h.1, h.2.1, ?_, fun z hv ht ne =>
      (((point_iff level).mp h).2.2 z hv ht ne).ne⟩
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [strict_max level h] with y hy cy
    rcases eq_or_ne y x with rfl | ne
    · exact le_rfl
    exact (hy cy ne).le
  · rintro ⟨away, plane, hm, reg⟩
    have he := equilibrium level plane away (angular_of_local level plane away hm)
    have hm' : IsLocalMaxOn (potential (update q k (charge p q k x)) p)
        (circle v b (p k) x) x := by
      refine eventually_nhdsWithin_iff.mpr ?_
      filter_upwards [eventually_nhdsWithin_iff.mp hm] with y hy cy
      rw [potential_change p q k (charge p q k x) 0 y,
        potential_change p q k (charge p q k x) 0 x, cy.2]
      exact add_le_add_left (hy cy) _
    apply (point_iff level).mpr
    refine ⟨he, plane, ?_⟩
    intro z hv ht ne
    obtain ⟨V, hV, hd, path⟩ := circle_path (away k) plane (level k) hv ht
    apply lt_of_le_of_ne _ (reg z hv ht ne)
    rw [← hV]
    exact second_nonpos he hm' V hd path

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeCircle
