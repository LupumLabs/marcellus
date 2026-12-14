import Navier.JunctionContinuation.TraceCalculus
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Semicontinuity.Basic

/-! Absolutely continuous named traces at a transverse square. Time is elapsed
from the common contact. -/

open Filter MeasureTheory Set
open scoped Topology

namespace Navier.JunctionContinuation

open Navier.FirstGateTransferSource (AffineFlow)
open Navier.FirstGateTransferSource.AffineFlow (directed)

/-- A measurable label selects an incident trace, agreeing with the unique
containing sector away from both planes. No finiteness or open-arc condition
is imposed on the path or its changes of label. -/
structure NamedTrace (square : Square) (y z : ℝ → ℝ) (duration : ℝ) : Prop where
  positive : 0 < duration
  startY : y 0 = 0
  startZ : z 0 = 0
  acY : AbsolutelyContinuousOnInterval y 0 duration
  acZ : AbsolutelyContinuousOnInterval z 0 duration
  selection : ∃ label : ℝ → Sector, Measurable label ∧
    ∀ᵐ t ∂volume.restrict (Ioo 0 duration), (label t).Closed (y t) (z t) ∧
      HasDerivAt y ((square.flowY (label t)).rate (y t)) t ∧
      HasDerivAt z ((square.flowZ (label t)).rate (z t)) t

/-- The named sector is occupied on a positive interval and its exact affine
solution agrees with the path through that interval. -/
def Square.OpenGerm (square : Square) (s : Sector) (y z : ℝ → ℝ) (duration : ℝ) : Prop :=
  ∃ stop ∈ Ioc 0 duration,
    (∀ t ∈ Ioc 0 stop, s.Open (y t) (z t)) ∧
    ∀ t ∈ Icc 0 stop, y t = (square.flowY s).evolve 0 t ∧
      z t = (square.flowZ s).evolve 0 t

/-- A zero normal rate pins its scalar affine component at the contact plane,
and a rate pointing out of the sector cannot enter its interior. -/
theorem Square.OpenGerm.strictInward {square : Square} {s : Sector} {y z : ℝ → ℝ}
    {duration : ℝ} (germ : square.OpenGerm s y z duration) : square.StrictInward s := by
  obtain ⟨stop, hstop, inside, agrees⟩ := germ
  have position := inside stop ⟨hstop.1, le_rfl⟩
  have eq := agrees stop ⟨hstop.1.le, le_rfl⟩
  have sign {flow : AffineFlow} {side : Bool} (h : 0 < directed side (flow.evolve 0 stop)) :
      0 < directed side (flow.rate 0) := by
    by_contra! hrate
    have bound := AffineFlow.antitone_error_of_rate_nonpos (target := 0) hrate hstop.1.le
    exact h.not_ge (by simpa [AffineFlow.error, directed] using bound)
  refine ⟨?_, ?_⟩
  · rw [eq.1] at position
    simpa using sign position.1
  · rw [eq.2] at position
    simpa using sign position.2

theorem Square.namedTrace_of_strictInward {square : Square} {s : Sector} {duration : ℝ}
    (hs : square.StrictInward s) (ht : 0 < duration) :
    NamedTrace square ((square.flowY s).evolve 0) ((square.flowZ s).evolve 0) duration := by
  refine ⟨ht, by simp, by simp, ac_evolve _ _ _ _, ac_evolve _ _ _ _,
    (fun _ => s), measurable_const, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t htime
  refine ⟨Sector.Open.closed ?_, (square.flowY s).hasDerivAt_evolve_rate 0 t,
    (square.flowZ s).hasDerivAt_evolve_rate 0 t⟩
  exact ⟨directed_evolve_pos (by simpa using hs.1) htime.1,
    directed_evolve_pos (by simpa using hs.2) htime.1⟩

theorem Square.distinct_affine_germs {square : Square} {s r : Sector}
    (hs : square.StrictInward s) (hr : square.StrictInward r) (different : s ≠ r)
    {t : ℝ} (ht : 0 < t) :
    ((square.flowY s).evolve 0 t, (square.flowZ s).evolve 0 t) ≠
      ((square.flowY r).evolve 0 t, (square.flowZ r).evolve 0 t) := by
  intro eq
  apply different
  have entersS : s.Open ((square.flowY s).evolve 0 t) ((square.flowZ s).evolve 0 t) :=
    ⟨directed_evolve_pos (by simpa using hs.1) ht,
      directed_evolve_pos (by simpa using hs.2) ht⟩
  have entersR : r.Open ((square.flowY r).evolve 0 t) ((square.flowZ r).evolve 0 t) :=
    ⟨directed_evolve_pos (by simpa using hr.1) ht,
      directed_evolve_pos (by simpa using hr.2) ht⟩
  have hy : (square.flowY s).evolve 0 t = (square.flowY r).evolve 0 t := congrArg Prod.fst eq
  have hz : (square.flowZ s).evolve 0 t = (square.flowZ r).evolve 0 t := congrArg Prod.snd eq
  exact entersS.eq_of_closed ⟨hy.symm ▸ entersR.1.le, hz.symm ▸ entersR.2.le⟩

namespace NamedTrace

variable {square : Square} {y z : ℝ → ℝ} {duration : ℝ}

theorem continuousY (path : NamedTrace square y z duration) : ContinuousOn y (Icc 0 duration) := by
  simpa [uIcc_of_le path.positive.le] using path.acY.continuousOn

theorem continuousZ (path : NamedTrace square y z duration) : ContinuousOn z (Icc 0 duration) := by
  simpa [uIcc_of_le path.positive.le] using path.acZ.continuousOn

theorem ae_open_sectors (path : NamedTrace square y z duration) (nonzero : square.Nonzero) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 duration), ∃ s : Sector, s.Open (y t) (z t) := by
  obtain ⟨label, _, traces⟩ := path.selection
  filter_upwards [traces, ae_restrict_of_ae (level_deriv_zero_ae y 0),
    ae_restrict_of_ae (level_deriv_zero_ae z 0)] with t htrace hy hz
  apply exists_open_sector
  · intro zero
    have rate := htrace.2.1.deriv
    rw [zero, Square.rateY_zero, hy zero] at rate
    exact nonzero.1 (label t).2 rate.symm
  · intro zero
    have rate := htrace.2.2.deriv
    rw [zero, Square.rateZ_zero, hz zero] at rate
    exact nonzero.2 (label t).1 rate.symm

theorem y_moves (path : NamedTrace square y z duration) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ duration) (side : Bool)
    (sign : ∀ t ∈ Ioo a b, ∀ r : Sector, r.Closed (y t) (z t) →
      0 < directed side ((square.flowY r).rate (y t))) :
    directed side (y a) < directed side (y b) := by
  obtain ⟨label, _, traces⟩ := path.selection
  apply ac_strict_add hab (ac_directed (ac_on_subinterval path.acY ha hab.le hb) side)
  filter_upwards [ae_on_subinterval traces ha hb, ae_restrict_mem measurableSet_Ioo]
    with t ode ht
  rw [(hasDerivAt_directed ode.2.1 side).deriv]
  exact sign t ht (label t) ode.1

theorem z_moves (path : NamedTrace square y z duration) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ duration) (side : Bool)
    (sign : ∀ t ∈ Ioo a b, ∀ r : Sector, r.Closed (y t) (z t) →
      0 < directed side ((square.flowZ r).rate (z t))) :
    directed side (z a) < directed side (z b) := by
  obtain ⟨label, _, traces⟩ := path.selection
  apply ac_strict_add hab (ac_directed (ac_on_subinterval path.acZ ha hab.le hb) side)
  filter_upwards [ae_on_subinterval traces ha hb, ae_restrict_mem measurableSet_Ioo]
    with t ode ht
  rw [(hasDerivAt_directed ode.2.2 side).deriv]
  exact sign t ht (label t) ode.1

theorem germ_of_open_sector (path : NamedTrace square y z duration) {s : Sector}
    {stop : ℝ} (hstop : stop ∈ Ioc 0 duration)
    (inside : ∀ t ∈ Ioc 0 stop, s.Open (y t) (z t)) :
    square.OpenGerm s y z duration := by
  obtain ⟨label, _, trace⟩ := path.selection
  have agrees : ∀ᵐ t ∂volume.restrict (Ioo 0 stop),
      HasDerivAt y ((square.flowY s).rate (y t)) t ∧
      HasDerivAt z ((square.flowZ s).rate (z t)) t := by
    filter_upwards [ae_on_subinterval trace le_rfl hstop.2,
      ae_restrict_mem measurableSet_Ioo] with t ode ht
    have same := (inside t ⟨ht.1, ht.2.le⟩).eq_of_closed ode.1
    simpa only [← same] using ode.2
  have yEq := affine_evolve_of_ae hstop.1.le
    (ac_on_subinterval path.acY le_rfl hstop.1.le hstop.2) (agrees.mono fun _ ht => ht.1)
  have zEq := affine_evolve_of_ae hstop.1.le
    (ac_on_subinterval path.acZ le_rfl hstop.1.le hstop.2) (agrees.mono fun _ ht => ht.2)
  exact ⟨stop, hstop, inside, fun t ht => ⟨by simpa [path.startY] using yEq t ht,
    by simpa [path.startZ] using zEq t ht⟩⟩

private def StableSigns (square : Square) (y z : ℝ → ℝ) (stop : ℝ) : Prop :=
  ∀ t ∈ Icc 0 stop, ∀ (s : Sector) (side : Bool),
    (0 < directed side (square.yNormal s.2) →
      0 < directed side ((square.flowY s).rate (y t))) ∧
    (0 < directed side (square.zNormal s.1) →
      0 < directed side ((square.flowZ s).rate (z t)))

private theorem signs_near_start (path : NamedTrace square y z duration) :
    ∃ stop ∈ Ioc 0 duration, StableSigns square y z stop := by
  have atInitial : (0 : ℝ) ∈ Icc 0 duration := ⟨le_rfl, path.positive.le⟩
  have yContinuous (s : Sector) (side : Bool) :
      ContinuousOn (fun t => directed side ((square.flowY s).rate (y t))) (Icc 0 duration) := by
    apply continuousOn_directed
    exact continuousOn_const.add (continuousOn_const.mul path.continuousY)
  have zContinuous (s : Sector) (side : Bool) :
      ContinuousOn (fun t => directed side ((square.flowZ s).rate (z t))) (Icc 0 duration) := by
    apply continuousOn_directed
    exact continuousOn_const.add (continuousOn_const.mul path.continuousZ)
  have signs : ∀ᶠ t in 𝓝[Icc 0 duration] 0, ∀ (s : Sector) (side : Bool),
      (0 < directed side (square.yNormal s.2) →
        0 < directed side ((square.flowY s).rate (y t))) ∧
      (0 < directed side (square.zNormal s.1) →
        0 < directed side ((square.flowZ s).rate (z t))) := by
    refine Filter.eventually_all.2 fun s => Filter.eventually_all.2 fun side => ?_
    apply Filter.Eventually.and
    · by_cases h : 0 < directed side (square.yNormal s.2)
      · have actual : 0 < directed side ((square.flowY s).rate (y 0)) := by simpa [path.startY]
        exact (((yContinuous s side) 0 atInitial).eventually (lt_mem_nhds actual)).mono
          fun _ hp _ => hp
      · exact Filter.Eventually.of_forall fun _ hp => (h hp).elim
    · by_cases h : 0 < directed side (square.zNormal s.1)
      · have actual : 0 < directed side ((square.flowZ s).rate (z 0)) := by simpa [path.startZ]
        exact (((zContinuous s side) 0 atInitial).eventually (lt_mem_nhds actual)).mono
          fun _ hp _ => hp
      · exact Filter.Eventually.of_forall fun _ hp => (h hp).elim
  obtain ⟨radius, radiusPos, near⟩ :=
    Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 signs)
  let stop := min duration (radius / 2)
  have stopPos : 0 < stop := lt_min path.positive (by positivity)
  have stopLe : stop ≤ duration := min_le_left _ _
  refine ⟨stop, ⟨stopPos, stopLe⟩, fun t ht => near ?_ ⟨ht.1, ht.2.trans stopLe⟩⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  exact ht.2.trans_lt ((min_le_right _ _).trans_lt (by linarith))

private theorem compact_outside (path : NamedTrace square y z duration)
    (s : Sector) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ duration) :
    IsCompact {t ∈ Icc a b | ¬ s.Open (y t) (z t)} := by
  let margin := fun t => min (directed s.1 (y t)) (directed s.2 (z t))
  have hmargin : ContinuousOn margin (Icc a b) :=
    ((continuousOn_directed path.continuousY s.1).inf
      (continuousOn_directed path.continuousZ s.2)).mono (Icc_subset_Icc ha hb)
  convert hmargin.lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc 0 using 1
  ext t
  constructor
  · rintro ⟨ht, outside⟩
    refine ⟨ht, ?_⟩
    change min (directed s.1 (y t)) (directed s.2 (z t)) ≤ 0
    apply min_le_iff.mpr
    by_contra! inside
    exact outside inside
  · rintro ⟨ht, outside⟩
    exact ⟨ht, fun inside => (lt_min inside.1 inside.2).not_ge outside⟩

private theorem directed_flip (side : Bool) (x : ℝ) :
    directed (!side) x = -directed side x := by
  cases side <;> simp [directed]

private theorem no_outward_visit (path : NamedTrace square y z duration)
    {stop : ℝ} (hstop : stop ≤ duration) (stable : StableSigns square y z stop)
    {s : Sector} (outward : square.StrictOutward s) {b : ℝ} (hb : b ∈ Ioc 0 stop) :
    ¬ s.Open (y b) (z b) := by
  intro enters
  let outside := {t ∈ Icc 0 b | ¬ s.Open (y t) (z t)}
  have initial : 0 ∈ outside := by
    simp [outside, hb.1.le, Sector.Open, path.startY, path.startZ, directed]
  obtain ⟨a, latest⟩ := (compact_outside path s le_rfl (hb.2.trans hstop)).exists_isGreatest
    ⟨0, initial⟩
  have hab : a < b := lt_of_le_of_ne latest.1.1.2 fun h => latest.1.2 (h ▸ enters)
  have inside : ∀ t ∈ Ioo a b, s.Open (y t) (z t) := by
    intro t ht
    by_contra h
    exact ht.1.not_ge (latest.2 (show t ∈ outside from
      ⟨⟨latest.1.1.1.trans ht.1.le, ht.2.le⟩, h⟩))
  have hy := path.y_moves latest.1.1.1 hab (hb.2.trans hstop) (!s.1) fun t ht r closed => by
    have same := (inside t ht).eq_of_closed closed
    subst r
    have near : t ∈ Icc 0 stop := ⟨latest.1.1.1.trans ht.1.le, ht.2.le.trans hb.2⟩
    apply (stable t near s (!s.1)).1
    simpa [directed_flip] using outward.1
  have hz := path.z_moves latest.1.1.1 hab (hb.2.trans hstop) (!s.2) fun t ht r closed => by
    have same := (inside t ht).eq_of_closed closed
    subst r
    have near : t ∈ Icc 0 stop := ⟨latest.1.1.1.trans ht.1.le, ht.2.le.trans hb.2⟩
    apply (stable t near s (!s.2)).2
    simpa [directed_flip] using outward.2
  rw [directed_flip, directed_flip, neg_lt_neg_iff] at hy hz
  exact latest.1.2 ⟨enters.1.trans hy, enters.2.trans hz⟩

private theorem stays_inward (path : NamedTrace square y z duration)
    {stop : ℝ} (hstop : stop ≤ duration) (stable : StableSigns square y z stop)
    {s : Sector} (inward : square.StrictInward s) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ stop) (enters : s.Open (y a) (z a)) :
    s.Open (y b) (z b) := by
  by_contra failure
  let outside := {t ∈ Icc a b | ¬ s.Open (y t) (z t)}
  have final : b ∈ outside := ⟨⟨hab.le, le_rfl⟩, failure⟩
  obtain ⟨c, first⟩ := (compact_outside path s ha (hb.trans hstop)).exists_isLeast ⟨b, final⟩
  have hac : a < c := lt_of_le_of_ne first.1.1.1 fun h => first.1.2 (h ▸ enters)
  have inside : ∀ t ∈ Ioo a c, s.Open (y t) (z t) := by
    intro t ht
    by_contra h
    exact ht.2.not_ge (first.2 (show t ∈ outside from
      ⟨⟨ht.1.le, ht.2.le.trans first.1.1.2⟩, h⟩))
  have hy := path.y_moves ha hac (first.1.1.2.trans (hb.trans hstop)) s.1 fun t ht r closed => by
    have same := (inside t ht).eq_of_closed closed
    subst r
    exact (stable t ⟨ha.trans ht.1.le, ht.2.le.trans (first.1.1.2.trans hb)⟩ s s.1).1 inward.1
  have hz := path.z_moves ha hac (first.1.1.2.trans (hb.trans hstop)) s.2 fun t ht r closed => by
    have same := (inside t ht).eq_of_closed closed
    subst r
    exact (stable t ⟨ha.trans ht.1.le, ht.2.le.trans (first.1.1.2.trans hb)⟩ s s.2).2 inward.2
  exact first.1.2 ⟨enters.1.trans hy, enters.2.trans hz⟩

/-- Successive sign elimination or two opposite trapping sectors force an
immediate open germ. The two-sink argument uses the first and last outside
times on closed intervals, so it also applies when putative switches
accumulate at the junction. -/
theorem germ (path : NamedTrace square y z duration) (nonzero : square.Nonzero)
    (potential : square.PotentialCompatible) :
    ∃! s : Sector, square.StrictInward s ∧ square.OpenGerm s y z duration := by
  obtain ⟨stop, hstop, stable⟩ := path.signs_near_start
  suffices sector : ∃ s, square.StrictInward s ∧ ∀ t ∈ Ioc 0 stop, s.Open (y t) (z t) by
    obtain ⟨s, inward, inside⟩ := sector
    refine ⟨s, ⟨inward, path.germ_of_open_sector hstop inside⟩, ?_⟩
    rintro r ⟨_, rest, hrest, insideR, _⟩
    let t := min stop rest
    have ht : 0 < t := lt_min hstop.1 hrest.1
    exact (insideR t ⟨ht, min_le_right _ _⟩).eq_of_closed
      (inside t ⟨ht, min_le_left _ _⟩).closed
  rcases Square.orientation nonzero potential with ⟨s, hy, hz⟩ | ⟨s, hz, hy⟩ |
    ⟨s, inward, opposite, others⟩
  · have ySide : ∀ t ∈ Ioc 0 stop, 0 < directed s.1 (y t) := by
      intro t ht
      have move := path.y_moves le_rfl ht.1 (ht.2.trans hstop.2) s.1 fun u hu r _ =>
        (stable u ⟨hu.1.le, hu.2.le.trans ht.2⟩ r s.1).1 (hy r.2)
      simpa [path.startY, directed] using move
    refine ⟨s, ⟨hy s.2, hz⟩, fun t ht => ⟨ySide t ht, ?_⟩⟩
    have move := path.z_moves le_rfl ht.1 (ht.2.trans hstop.2) s.2 fun u hu r closed => by
      have near : u ∈ Ioc 0 stop := ⟨hu.1, hu.2.le.trans ht.2⟩
      have same := side_eq_of_directed_pos_nonneg (ySide u near) closed.1
      exact (stable u ⟨near.1.le, near.2⟩ r s.2).2 (same ▸ hz)
    simpa [path.startZ, directed] using move
  · have zSide : ∀ t ∈ Ioc 0 stop, 0 < directed s.2 (z t) := by
      intro t ht
      have move := path.z_moves le_rfl ht.1 (ht.2.trans hstop.2) s.2 fun u hu r _ =>
        (stable u ⟨hu.1.le, hu.2.le.trans ht.2⟩ r s.2).2 (hz r.1)
      simpa [path.startZ, directed] using move
    refine ⟨s, ⟨hy, hz s.1⟩, fun t ht => ⟨?_, zSide t ht⟩⟩
    have move := path.y_moves le_rfl ht.1 (ht.2.trans hstop.2) s.1 fun u hu r closed => by
      have near : u ∈ Ioc 0 stop := ⟨hu.1, hu.2.le.trans ht.2⟩
      have same := side_eq_of_directed_pos_nonneg (zSide u near) closed.2
      exact (stable u ⟨near.1.le, near.2⟩ r s.1).1 (same ▸ hy)
    simpa [path.startY, directed] using move
  · have classify {t : ℝ} (ht : t ∈ Ioc 0 stop) {r : Sector}
        (inside : r.Open (y t) (z t)) : square.StrictInward r := by
      by_cases same : r = s
      · exact same.symm ▸ inward
      by_cases sameOpposite : r = s.opposite
      · exact sameOpposite.symm ▸ opposite
      exact False.elim (path.no_outward_visit hstop.2 stable (others r same sameOpposite) ht inside)
    have visits := path.ae_open_sectors nonzero
    obtain ⟨reference, href, r, hr⟩ := exists_of_ae_on_interval hstop.1
      (ae_on_subinterval visits le_rfl hstop.2)
    refine ⟨r, classify ⟨href.1, href.2.le⟩ hr, fun t ht => ?_⟩
    obtain ⟨earlier, he, e, enters⟩ := exists_of_ae_on_interval (lt_min ht.1 href.1)
      (ae_on_subinterval visits le_rfl ((min_le_left _ _).trans (ht.2.trans hstop.2)))
    have hEarly := classify ⟨he.1, he.2.le.trans ((min_le_left _ _).trans ht.2)⟩ enters
    have eAtReference := path.stays_inward hstop.2 stable hEarly he.1.le
      (he.2.trans_le (min_le_right _ _)) href.2.le enters
    have same := eAtReference.eq_of_closed hr.closed
    rw [← same]
    exact path.stays_inward hstop.2 stable hEarly he.1.le
      (he.2.trans_le (min_le_left _ _)) ht.2 enters

/-- For one strict successor, all admitted paths agree on a positive interval. -/
theorem agree_of_unique_successor (left : NamedTrace square y z duration)
    {y' z' : ℝ → ℝ} {duration' : ℝ} (right : NamedTrace square y' z' duration')
    (nonzero : square.Nonzero) (potential : square.PotentialCompatible)
    (unique : ∃! s : Sector, square.StrictInward s) :
    ∃ stop > 0, ∀ t ∈ Icc 0 stop, y t = y' t ∧ z t = z' t := by
  obtain ⟨s, hs, _⟩ := left.germ nonzero potential
  obtain ⟨r, hr, _⟩ := right.germ nonzero potential
  obtain ⟨_, _, identify⟩ := unique
  have same := (identify s hs.1).trans (identify r hr.1).symm
  subst r
  obtain ⟨l, hl, _, al⟩ := hs.2
  obtain ⟨r, hr, _, ar⟩ := hr.2
  refine ⟨min l r, lt_min hl.1 hr.1, fun t ht => ?_⟩
  have el := al t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have er := ar t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
  exact ⟨el.1.trans er.1.symm, el.2.trans er.2.symm⟩

end NamedTrace
end Navier.JunctionContinuation
