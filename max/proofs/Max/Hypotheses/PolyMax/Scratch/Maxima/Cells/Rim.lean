import Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Compare
import Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Sweep

/-! # Contact on a boundary circle

For a section through x, the corresponding profile in inverse-distance coordinates has
the same value as the physical planar potential at x. Its derivative differs by the
vertical moment times the derivative of the circle function. This proves the pencil
identity for any two rim points. The calculation takes place in the open chart of the
continued profile, with no differentiability assertion at a square root of zero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Rim

open Chart Plane Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l : Fin n}
  {A B t : ℝ} {x z : Param}

/-- Section equation evaluated in the site plane. -/
def Q (A B t : ℝ) (x : Param) : ℝ := Circle.circ A B t x.1 x.2

/-- Section equation in inverse distances. -/
def pull (A B t : ℝ) : Param → ℝ := Q A B t ∘ point

/-- The intercept adjustment that puts a planar point exactly on the section. -/
def move (A B t : ℝ) (w : Param) : Envelope.State := (t - pull A B t w, w)

theorem sy_eq (A B t : ℝ) (x : Param) : sy A B t (u x) = x.2 + Q A B t x := by
  rw [sy, sw_u, sx_u]
  unfold Q Circle.circ
  ring

theorem arg_eq (A B t : ℝ) (x : Param) :
    arg A B t (u x) = -Q A B t x * (2 * x.2 + Q A B t x) := by
  rw [arg, sx_u, sw_u, sy_eq]
  ring

theorem in_lens (A B t : ℝ) (hy : 0 < x.2) :
    u x ∈ domain A B t ↔ -2 * x.2 < Q A B t x ∧ Q A B t x < 0 := by
  have p := u_pos hy
  change (0 < (u x).1 ∧ 0 < (u x).2 ∧ 0 < arg A B t (u x)) ↔ _
  rw [arg_eq, and_iff_right p.1, and_iff_right p.2, mul_pos_iff]
  constructor
  · rintro (⟨a, b⟩ | ⟨a, b⟩) <;> constructor <;> linarith
  rintro ⟨a, b⟩
  exact Or.inl ⟨neg_pos.mpr b, by linarith⟩

theorem pull_u (A B t : ℝ) (hy : 0 < x.2) : pull A B t (u x) = Q A B t x := by
  rw [pull, Function.comp_apply, point_u hy]

theorem pull_smooth (A B t : ℝ) (hy : 0 < x.2) :
    ContDiffAt ℝ 2 (pull A B t) (u x) := by
  have hs : ContDiffAt ℝ 2 (Q A B t) (point (u x)) := by unfold Q Circle.circ; fun_prop
  exact hs.comp _ (smooth_point (u_mem hy))

theorem on_circle (hQ : Q A B t x = 0) (p : Fin n → Space) (i : Fin n) :
    Variation.rad p A B i (t, u x) = Contact.normSq (x - flat (p i)) := by
  simp only [Variation.rad, Section.ca, Section.cb, Section.cc, u, TwoSided.L_circle]
  rw [Circle.rad_on_circle _ _ hQ]
  rfl

theorem regular (hp : ∀ i, p i 2 = 0) (hx : snap x ∉ Set.range p) (hy : 0 < x.2)
    (hQ : Q A B t x = 0) : Variation.Regular p A B (t, u x) := by
  refine ⟨(u_pos hy).1, (u_pos hy).2, fun i => ?_⟩
  change 0 < Variation.rad p A B i (t, u x)
  have h := Contact.regular_at hp hx 0 i
  rwa [on_circle hQ, ← Contact.rad_base _ _ (0 : ℝ)]

theorem atom_eq (hp : ∀ i, p i 2 = 0) (hQ : Q A B t x = 0) (i : Fin n) :
    Variation.atom p A B i (t, u x) = (dist (snap x) (p i))⁻¹ := by
  rw [Variation.atom, on_circle hQ, Section.planar_dist _ _ (hp i)]
  simp [Contact.normSq, flat, snap]

theorem profile_eq (hp : Section.Marks p k l) (q : Fin n → ℝ) (hQ : Q A B t x = 0) :
    Section.profile p q k l A B t (u x) = Contact.physical p q x := by
  have e (i : Fin n) :
      Wall.phi (Section.ca p A B i) (Section.cb p A B i) (Section.cc p A t i)
        (u x).1 (u x).2 = (dist (snap x) (p i))⁻¹ := atom_eq hp.plane hQ i
  unfold Section.profile Cone.value Contact.physical Challenge.potential
    Electrostatics.Kelvin.potential
  simp only [Function.comp_apply, e, Section.weight, sub_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, div_eq_mul_inv,
    Section.mark_left hp, Section.mark_right hp, coord_snap]
  ring

theorem flux_eq (hp : Section.Marks p k l) (q : Fin n → ℝ) (hQ : Q A B t x = 0) :
    Variation.flux p q k l A B t (u x) = Contact.moment p q x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, Variation.height_weight hp, Variation.atom, on_circle hQ]
  rfl

theorem move_germ (hp : Section.Marks p k l) (q : Fin n → ℝ) (hy : 0 < x.2) (A B t : ℝ) :
    Compare.chartValue p q =ᶠ[𝓝 (u x)] Variation.family p q k l A B ∘ move A B t := by
  filter_upwards [region_open.mem_nhds (u_mem hy)] with w hw
  have eq : Q A B (t - pull A B t w) (point w) = 0 := by
    unfold pull Q Circle.circ
    simp only [Function.comp_apply]
    ring
  simpa only [Compare.chartValue, Function.comp_apply, Variation.family, move, u_point hw]
    using (profile_eq hp q eq).symm

/-- The physical differential equals the section differential minus the vertical
moment times the differential of the circle function. -/
theorem differential (hp : Section.Marks p k l) (q : Fin n → ℝ) (hx : snap x ∉ Set.range p)
    (hy : 0 < x.2) (hQ : Q A B t x = 0) (v : Param) :
    fderiv ℝ (Compare.chartValue p q) (u x) v =
      fderiv ℝ (Section.profile p q k l A B t) (u x) v -
        Contact.moment p q x * fderiv ℝ (pull A B t) (u x) v := by
  have h := regular hp.plane hx hy hQ
  have hs := Variation.smooth q k l h
  have mov : move A B t (u x) = (t, u x) := by
    rw [move, pull_u A B t hy, hQ, sub_zero]
  have hd : DifferentiableAt ℝ (Variation.family p q k l A B) (move A B t (u x)) := by
    rw [mov]
    exact hs.differentiableAt (by decide)
  have D := ((hasFDerivAt_const (𝕜 := ℝ) t (u x)).sub
    ((pull_smooth A B t hy).differentiableAt (by decide)).hasFDerivAt).prodMk
      (hasFDerivAt_id (u x))
  have he : fderiv ℝ (Compare.chartValue p q) (u x) =
      (fderiv ℝ (Variation.family p q k l A B) (move A B t (u x))).comp
        ((0 - fderiv ℝ (pull A B t) (u x)).prod (ContinuousLinearMap.id ℝ Param)) :=
    (move_germ hp q hy A B t).fderiv_eq.trans (hd.hasFDerivAt.comp (u x) D).fderiv
  have hr : fderiv ℝ (Variation.family p q k l A B) (t, u x) Envelope.axis =
      Contact.moment p q x := (Variation.rate_eq q k l h).trans (flux_eq hp q hQ)
  let d := fderiv ℝ (pull A B t) (u x) v
  have vec : (-d, v) = (0, v) - d • Envelope.axis := by simp [Envelope.axis]
  rw [he, mov, ContinuousLinearMap.comp_apply]
  simp only [ContinuousLinearMap.prod_apply, zero_sub, neg_apply,
    ContinuousLinearMap.id_apply]
  rw [vec, map_sub, map_smul, hr, Envelope.vertical hs, smul_eq_mul, mul_comm]
  rfl

/-- C6, the pencil identity for any member of the pencil through the two points. -/
theorem identity (hp : Section.Marks p k l) (q : Fin n → ℝ) (hx : snap x ∉ Set.range p)
    (hy : 0 < x.2) (hz : 0 < z.2) (hQ : Q A B t x = 0) (hR : Q A B t z = 0) :
    Gap.gap (Compare.chartValue p q) (u x) (u z) =
      Gap.gap (Section.profile p q k l A B t) (u x) (u z) -
        Contact.moment p q x * fderiv ℝ (pull A B t) (u x) (u z - u x) := by
  rw [Gap.gap, Gap.gap, differential hp q hx hy hQ, profile_eq hp q hQ, profile_eq hp q hR,
    Compare.chart_value p q hy, Compare.chart_value p q hz]
  ring

theorem bound (hp : Section.Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (hx : snap x ∉ Set.range p) (hw : snap z ∉ Set.range p)
    (hy : 0 < x.2) (hz : 0 < z.2) (hQ : Q A B t x = 0) (hR : Q A B t z = 0) :
    Gap.lower (Section.weight q k l) (Section.ca p A B) (Section.cb p A B)
        (Section.cc p A t) (u x) (u z) -
      Contact.moment p q x * fderiv ℝ (pull A B t) (u x) (u z - u x) ≤
        Gap.gap (Compare.chartValue p q) (u x) (u z) := by
  rw [identity hp q hx hy hz hQ hR]
  exact sub_le_sub (Gap.quantitative (Section.weights_nonneg hp hq) (-q k) (-q l)
    (regular hp.plane hx hy hQ) (regular hp.plane hw hz hR)) le_rfl

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Rim
