import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayZero

/-! # A transverse singularity needs only a local inverse chart

At a critical position x suppose that a rank-one update to the field
derivative with image along the chosen direction makes it invertible.
The perturbed map is an injective coordinate chart near x. Every regular
component approaching x meets every sufficiently small sphere in the new
coordinates, inside that chart. There is no simple-fold assumption.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTransverse

open Electrostatics Level RayChart RayEnd Set Filter Topology Metric
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v : unitInterval → Space}
  {a : locus p q v} {t : unitInterval} {x c : Space}

/-- Transversality to the target line in direction c, including at higher-order contacts. -/
def Transverse (p : Fin n → Space) (q : Fin n → ℝ) (c x : Space) : Prop :=
  ∃ L : Space →L[ℝ] ℝ,
    Function.Bijective (fderiv ℝ (field p q) x + L.smulRight c : Space →L[ℝ] Space)

def shift (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (L : Space →L[ℝ] ℝ)
    (x : Space) := field p q x + L x • c

theorem chart (off : ∀ i, x ≠ p i) (trans : Transverse p q c x) :
    ∃ (L : Space →L[ℝ] ℝ) (e : OpenPartialHomeomorph Space Space),
      x ∈ e.source ∧ ∀ y, e y = shift p q c L y := by
  obtain ⟨L,h⟩ := trans
  let u := ContinuousLinearMap.isUnit_iff_bijective.mpr h
  let d := ContinuousLinearEquiv.ofUnit u.unit
  have diff : HasStrictFDerivAt (shift p q c L) (d : Space →L[ℝ] Space) x := by
    rw [show (d : Space →L[ℝ] Space) = _ from u.unit_spec,fderiv_field off]
    exact (hasStrictFDerivAt_field off).add (L.hasStrictFDerivAt.smul_const c)
  exact ⟨L,diff.toOpenPartialHomeomorph _,diff.mem_toOpenPartialHomeomorph_source,fun _ => rfl⟩

def gauge (e : OpenPartialHomeomorph Space Space) (x : Space) (r : ℝ) (y : Space) :=
  max (dist (e y) (e x)) (dist y x - r)

variable {e : OpenPartialHomeomorph Space Space} {L : Space →L[ℝ] ℝ}

theorem window (hx : x ∈ e.source) :
    ∃ r : ℝ, 0 < r ∧ (∀ y, dist y x ≤ r → y ∈ e.source) ∧
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ y, gauge e x r y = u →
      y ∈ e.source ∧ dist (e y) (e x) = u := by
  obtain ⟨R,pos,sub⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds hx)
  have half := half_pos pos
  have near : ∀ᶠ z in 𝓝 (e x), dist (e.symm z) x < R/2 :=
    ((e.symm.continuousAt (e.map_source hx)).dist continuousAt_const).eventually
      (gt_mem_nhds (by rw [e.left_inv hx,dist_self]; exact half))
  obtain ⟨d,dp,small⟩ := Metric.eventually_nhds_iff.mp near
  refine ⟨R/2,half,fun _ h => sub (mem_ball.mpr (h.trans_lt (half_lt_self pos))),?_⟩
  filter_upwards [(gt_mem_nhds half).filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds dp).filter_mono nhdsWithin_le_nhds] with u h₁ h₂ y eq
  have a : dist y x - R/2 ≤ u := (le_max_right _ _).trans_eq eq
  have b : dist (e y) (e x) ≤ u := (le_max_left _ _).trans_eq eq
  have inside : y ∈ e.source := sub (mem_ball.mpr (by linarith [show u < R/2 from h₁]))
  have low := small (b.trans_lt h₂)
  rw [e.left_inv inside] at low
  exact ⟨inside,(max_eq_left ((sub_nonpos.mpr low.le).trans dist_nonneg)).symm.trans eq⟩

theorem small (cv : Continuous v) (hit : Reaches a t x)
    (form : ∀ y, e y = shift p q c L y) {r : ℝ} (pos : 0 < r) {u : ℝ} (hu : 0 < u) :
    ∃ b ∈ connectedComponent a, gauge e x r (point b) < u := by
  let f (z : unitInterval × Space) := max
    (dist (v z.1 + L z.2 • c) (e x)) (dist z.2 x - r)
  have cf : Continuous f := by unfold f; fun_prop
  have base : f (t,x) = 0 := by
    simp only [f,form x,shift,hit.2.1,dist_self,zero_sub,max_eq_left (neg_nonpos.mpr pos.le)]
  have near := (cf.continuousAt (x := (t,x))).eventually (gt_mem_nhds (base.trans_lt hu))
  obtain ⟨_,⟨b,hb,rfl⟩,low⟩ := ((mem_closure_iff_frequently.mp hit.2.2).and_eventually near).exists
  refine ⟨_,hb,?_⟩
  rw [gauge,form (point b),shift,(reg b).value]
  exact low

theorem cross (cv : Continuous v) (hit : Reaches a t x) (hx : x ∈ e.source)
    (form : ∀ y, e y = shift p q c L y) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∃ b ∈ connectedComponent a,
      point b ∈ e.source ∧ dist (e (point b)) (e x) = u := by
  obtain ⟨r,pos,inside,good⟩ := window hx
  have nz : 0 < dist (point a) x := dist_pos.mpr (by
    intro eq
    have ne := live a
    unfold volume at ne
    rw [eq] at ne
    exact ne hit.1.2)
  let G (b : locus p q v) := gauge e x r (point b)
  have cg : Continuous G := by
    have eq : G = fun b : locus p q v => max
        (dist (v (time b) + L (point b) • c) (e x)) (dist (point b) x - r) := by
      funext b
      unfold G
      rw [gauge,form (point b),shift,(reg b).value]
    rw [eq]
    exact (((cv.comp cont).add ((L.continuous.comp spatial).smul continuous_const)).dist
      continuous_const).max ((spatial.dist continuous_const).sub continuous_const)
  by_cases start : 0 < G a
  · filter_upwards [good,(gt_mem_nhds start).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with u ok high pu
    obtain ⟨b,hb,low⟩ := small cv hit form pos (show 0 < u from pu)
    obtain ⟨z,hz,same⟩ := isPreconnected_connectedComponent.intermediate_value hb
      mem_connectedComponent cg.continuousOn (show u ∈ Icc (G b) (G a) from
        ⟨low.le,le_of_lt high⟩)
    exact ⟨z,hz,ok _ same⟩
  exfalso
  have lo : dist (e (point a)) (e x) ≤ 0 := (le_max_left _ _).trans (not_lt.mp start)
  have close : dist (point a) x ≤ r :=
    sub_nonpos.mp ((le_max_right _ _).trans (not_lt.mp start))
  have eq := dist_le_zero.mp lo
  exact nz.ne' (dist_eq_zero.mpr (e.injOn (inside _ close) hx eq))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTransverse
