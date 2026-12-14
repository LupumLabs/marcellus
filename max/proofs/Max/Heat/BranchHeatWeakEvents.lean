import Max.Heat.BranchHeatRealDecision

/-!
# Weak contacts on a connected branch-heat drop sector

Compliance and drop are the first and second coordinates. Every interior
frontier of the tagged drop projection lifts to a weak physical point with a
repeated compliance root or two active groups. The physical classifier turns
that obstruction into a nonconstant rational polynomial of degree at most two.
Both endpoint choices participate in floor-pair and triple events. The final
theorem transports the original existential answer through a preconnected
sector disjoint from the event roots and the retained heat threshold.
-/

namespace Max.BranchHeatWeakEvents

open BranchHeatProjection (Endpoints HeatScale)
open BranchHeatRealProjection
open BranchHeatRealDecision (Query)
open BranchHeatVirtualSubstitution (Sign Quad sgn sgn_zero sgn_neg sgn_pos)
open Set Filter Topology

set_option autoImplicit false

noncomputable section

variable {n : ℕ}

/-- The closed relaxation after eliminating the common baseline. -/
structure WeakPoint (t : Transcript n) (a z : ℝ) : Prop where
  compliance : 0 ≤ a
  drop : 0 ≤ z
  cap : a + z ≤ 1
  pairs : ∀ i j, pairResidual t.scale a z (t.reading i) (t.reading j) ≤ 0
  floors : ∀ j, floorResidual t.scale a z (t.reading j) ≤ 0

/-- The floor residual excludes zero compliance at every interior weak drop. -/
theorem WeakPoint.domain {t : Transcript n} {a z : ℝ} (w : WeakPoint t a z)
    (inside : z ∈ Ioo 0 1) : Domain a z := by
  refine ⟨lt_of_le_of_ne w.compliance ?_, w.drop, w.cap⟩
  rintro rfl
  have floor := w.floors 0
  have c : 0 < (t.scale.value : ℝ) := by exact_mod_cast t.scale.positive
  have positive := mul_pos (mul_pos c inside.1) (sub_pos.mpr inside.2)
  simp only [floorResidual, denominator, zero_mul, add_zero, heat, mul_one, sub_zero] at floor
  nlinarith only [positive, floor]

/-- The allowed signs may consist of equality alone. -/
structure Group where
  atDrop : ℝ → Quad
  continuous_eval : Continuous (fun p : ℝ × ℝ => (atDrop p.2).eval p.1)
  allowed : Set Sign
  inhabited : allowed.Nonempty

def Group.Passes (g : Group) (a z : ℝ) : Prop := sgn ((g.atDrop z).eval a) ∈ g.allowed

/-- In a neighborhood of an interior physical point, the grouped signs encode
the cap and all tagged data comparisons. -/
structure Presentation (t : Transcript n) (ι : Type*) where
  group : ι → Group
  correct : ∀ a ∈ Ioo (0 : ℝ) 1, ∀ z ∈ Ioo (0 : ℝ) 1,
    (∀ i, (group i).Passes a z) ↔ a + z ≤ 1 ∧ t.Projected a z

/-- A simple compliance zero has points of both signs in every interval around it.
The order of the two witnesses depends on the derivative. -/
private theorem signs_near_simple (q : Quad) {a ε : ℝ} (root : q.eval a = 0)
    (simple : q.deriv.eval a ≠ 0) (radius : 0 < ε) :
    ∃ lo ∈ Ioo (a - ε) (a + ε), ∃ hi ∈ Ioo (a - ε) (a + ε),
      q.eval lo < 0 ∧ 0 < q.eval hi := by
  let d := q.deriv.eval a
  let t := min ε (|d| / (|q.a| + 1)) / 2
  have ad : 0 < |d| := abs_pos.mpr simple
  have denom : 0 < |q.a| + 1 := by positivity
  have m : 0 < min ε (|d| / (|q.a| + 1)) := lt_min radius (div_pos ad denom)
  have ht : 0 < t := by dsimp [t]; positivity
  have half : t < min ε (|d| / (|q.a| + 1)) := by dsimp [t]; linarith only [m]
  have he := half.trans_le (min_le_left _ _)
  have width := (lt_div_iff₀ denom).mp (half.trans_le (min_le_right _ _))
  have small : |q.a * t| < |d| := by
    rw [abs_mul, abs_of_pos ht]
    nlinarith only [width, ht]
  have minusMem : a + -t ∈ Ioo (a - ε) (a + ε) := ⟨by linarith, by linarith⟩
  have plusMem : a + t ∈ Ioo (a - ε) (a + ε) := ⟨by linarith, by linarith⟩
  have plus : q.eval (a + t) = t * (d + q.a * t) := by
    rw [BranchHeatVirtualSubstitution.taylor, root]
    dsimp [d]; ring
  have minus : q.eval (a + -t) = -t * (d - q.a * t) := by
    rw [BranchHeatVirtualSubstitution.taylor, root]
    dsimp [d]; ring
  rcases lt_or_gt_of_ne simple with hd | hd
  · change d < 0 at hd
    rw [abs_of_neg hd, abs_lt] at small
    exact ⟨_, plusMem, _, minusMem, plus ▸ mul_neg_of_pos_of_neg ht (by linarith only [small.2]),
      minus ▸ mul_pos_of_neg_of_neg (neg_lt_zero.mpr ht) (by linarith only [small.1])⟩
  · change 0 < d at hd
    rw [abs_of_pos hd, abs_lt] at small
    exact ⟨_, minusMem, _, plusMem, minus ▸ mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht)
      (by linarith only [small.2]), plus ▸ mul_pos ht (by linarith only [small.1])⟩

/-- At a simple root, any permitted sign can be realized over every sufficiently
nearby drop, within any prescribed neighborhood of the weak point. For equality
the intermediate value theorem supplies a root for each of those drops. -/
theorem Group.continue_simple (g : Group) {a z : ℝ} (root : (g.atDrop z).eval a = 0)
    (simple : (g.atDrop z).deriv.eval a ≠ 0) {U : ℝ × ℝ → Prop}
    (margin : ∀ᶠ p in 𝓝 (a, z), U p) :
    ∀ᶠ w in 𝓝 z, ∃ x, U (x, w) ∧ g.Passes x w := by
  obtain ⟨ε, εpos, tube⟩ := Metric.eventually_nhds_iff.mp margin
  obtain ⟨lo, hlo, hi, hhi, hneg, hpos⟩ := signs_near_simple _ root simple εpos
  have atFixed (x : ℝ) : Continuous (fun w => (g.atDrop w).eval x) :=
    g.continuous_eval.comp (continuous_const.prodMk continuous_id)
  have close : ∀ᶠ w in 𝓝 z, dist w z < ε := Metric.ball_mem_nhds _ εpos
  filter_upwards [close, (atFixed lo).continuousAt.tendsto.eventually_lt_const hneg,
    (atFixed hi).continuousAt.tendsto.eventually_const_lt hpos] with w hw hn hp
  have inside (x : ℝ) (hx : x ∈ uIcc lo hi) : U (x, w) := by
    have hi' := ordConnected_Ioo.uIcc_subset hlo hhi hx
    apply tube
    exact (max_lt_iff.mpr ⟨by
      change dist x a < ε
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith only [hi'.1], by linarith only [hi'.2]⟩, hw⟩)
  obtain ⟨sign, accepted⟩ := g.inhabited
  cases sign with
  | neg => exact ⟨lo, inside lo left_mem_uIcc, by simpa only [Group.Passes, sgn_neg hn] using accepted⟩
  | pos => exact ⟨hi, inside hi right_mem_uIcc, by simpa only [Group.Passes, sgn_pos hp] using accepted⟩
  | zero =>
    have along : Continuous (fun x => (g.atDrop w).eval x) :=
      g.continuous_eval.comp (continuous_id.prodMk continuous_const)
    obtain ⟨x, hx, zero⟩ := intermediate_value_uIcc (a := lo) (b := hi) along.continuousOn
      (show 0 ∈ uIcc ((g.atDrop w).eval lo) ((g.atDrop w).eval hi) from
        Icc_subset_uIcc ⟨hn.le, hp.le⟩)
    exact ⟨x, inside x hx, by simpa only [Group.Passes, zero, sgn_zero] using accepted⟩

/-- Actual tagged pairs and their projection to the drop axis. -/
def points (t : Transcript n) : Set (ℝ × ℝ) :=
  {p | Domain p.1 p.2 ∧ t.Projected p.1 p.2}

def drops (t : Transcript n) : Set ℝ := Prod.snd '' points t

theorem mem_drops_iff {t : Transcript n} {z : ℝ} :
    z ∈ drops t ↔ ∃ a b, Domain a z ∧ t.Fits a z b := by
  constructor
  · rintro ⟨⟨a, z⟩, ⟨domain, data⟩, rfl⟩
    obtain ⟨b, fit⟩ := (t.projected_iff domain).mp data
    exact ⟨a, b, domain, fit⟩
  · rintro ⟨a, b, domain, fit⟩
    exact ⟨(a, z), ⟨domain, (t.projected_iff domain).mpr ⟨b, fit⟩⟩, rfl⟩

private theorem weak_of_mem_closure {t : Transcript n} {p : ℝ × ℝ} (h : p ∈ closure (points t)) :
    WeakPoint t p.1 p.2 := by
  have bound {f : ℝ × ℝ → ℝ} (cont : Continuous f) (w : ∀ v ∈ points t, f v ≤ 0) :
      f p ≤ 0 := closure_minimal (t := {v | f v ≤ 0}) w (isClosed_le cont continuous_const) h
  refine ⟨?_, ?_, ?_, fun i j => ?_, fun j => ?_⟩
  · simpa only [neg_nonpos] using bound (f := fun v => -v.1) (by fun_prop)
      (fun _ hv => neg_nonpos.mpr hv.1.positiveCompliance.le)
  · simpa only [neg_nonpos] using bound (f := fun v => -v.2) (by fun_prop)
      (fun _ hv => neg_nonpos.mpr hv.1.nonnegativeDrop)
  · exact sub_nonpos.mp (bound (f := fun v => v.1 + v.2 - 1) (by fun_prop)
      (fun _ hv => sub_nonpos.mpr hv.1.cap))
  · exact bound (f := fun v => pairResidual t.scale v.1 v.2 (t.reading i) (t.reading j))
      (by unfold pairResidual heat denominator; fun_prop)
      (fun _ hv => Endpoints.allows_le (hv.2.1 i j))
  · exact bound (f := fun v => floorResidual t.scale v.1 v.2 (t.reading j))
      (by unfold floorResidual heat denominator; fun_prop)
      (fun _ hv => Endpoints.allows_le (hv.2.2 j))

private theorem lift_closure {t : Transcript n} {z : ℝ} (hz : z ∈ closure (drops t)) :
    ∃ a, (a, z) ∈ closure (points t) := by
  have square : points t ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    intro p hp
    obtain ⟨dom, _⟩ := hp
    have ⟨ha, hz, cap⟩ := dom
    exact ⟨⟨ha.le, by linarith only [hz, cap]⟩, ⟨hz, by linarith only [ha, cap]⟩⟩
  have compact : IsCompact (closure (points t)) :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure
      (closure_minimal square (isClosed_Icc.prod isClosed_Icc))
  have lift : closure (drops t) ⊆ Prod.snd '' closure (points t) :=
    closure_minimal (image_mono subset_closure) (compact.image continuous_snd).isClosed
  obtain ⟨⟨a, _⟩, h, rfl⟩ := lift hz
  exact ⟨a, h⟩

/-- No baseline bound or strict-tag limit hypothesis is needed to lift a limiting
drop to positive compliance and weakly satisfied physical residuals. -/
theorem interior_closure_has_weak_point {t : Transcript n} {z : ℝ}
    (inside : z ∈ Ioo 0 1) (limit : z ∈ closure (drops t)) :
    ∃ a, Domain a z ∧ WeakPoint t a z := by
  obtain ⟨a, point⟩ := lift_closure limit
  have weak := weak_of_mem_closure point
  exact ⟨a, weak.domain inside, weak⟩

private theorem Group.stable_sign (g : Group) {a z : ℝ} (h : (g.atDrop z).eval a ≠ 0) :
    ∀ᶠ p in 𝓝 (a, z), sgn ((g.atDrop p.2).eval p.1) = sgn ((g.atDrop z).eval a) := by
  rcases lt_or_gt_of_ne h with neg | pos
  · filter_upwards [g.continuous_eval.continuousAt.tendsto.eventually_lt_const neg] with p hp
    rw [sgn_neg neg, sgn_neg hp]
  · filter_upwards [g.continuous_eval.continuousAt.tendsto.eventually_const_lt pos] with p hp
    rw [sgn_pos pos, sgn_pos hp]

/-- Obstruction tested on the original groups, including the cap. Equal
specializations of distinct bivariate groups still count as distinct contacts. -/
def Critical {ι : Type*} (groups : ι → Group) (a z : ℝ) : Prop :=
  ∃ i, ((groups i).atDrop z).eval a = 0 ∧
    (((groups i).atDrop z).deriv.eval a = 0 ∨
      ∃ j, j ≠ i ∧ ((groups j).atDrop z).eval a = 0)

private theorem regular_interior {t : Transcript n} {ι : Type*} [Finite ι]
    (pres : Presentation t ι) {a z : ℝ} (inside : z ∈ Ioo 0 1)
    (point : (a, z) ∈ closure (points t)) (regular : ¬ Critical pres.group a z) :
    z ∈ interior (drops t) := by
  classical
  have dom := (weak_of_mem_closure point).domain inside
  have box : ∀ᶠ p in 𝓝 (a, z), p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      ⟨⟨dom.positiveCompliance, by linarith only [inside.1, dom.cap]⟩, inside⟩
  have inactive : ∀ᶠ p in 𝓝 (a, z), ∀ i, ((pres.group i).atDrop z).eval a ≠ 0 →
      (pres.group i).Passes p.1 p.2 := by
    refine eventually_all.mpr fun i => ?_
    by_cases h : ((pres.group i).atDrop z).eval a = 0
    · exact .of_forall (fun _ ne => (ne h).elim)
    have same := (pres.group i).stable_sign h
    obtain ⟨v, hv, bounds, hs⟩ := ((mem_closure_iff_frequently.mp point).and_eventually
      (box.and same)).exists
    have allowed := (pres.correct v.1 bounds.1 v.2 bounds.2).mpr ⟨hv.1.cap, hv.2⟩ i
    change sgn _ ∈ _ at allowed
    rw [hs] at allowed
    filter_upwards [same] with p hs _ne
    simpa only [Group.Passes, hs] using allowed
  have enter (v : ℝ × ℝ) (bounds : v.1 ∈ Ioo (0 : ℝ) 1 ∧ v.2 ∈ Ioo (0 : ℝ) 1)
      (ok : ∀ i, (pres.group i).Passes v.1 v.2) : v.2 ∈ drops t := by
    obtain ⟨cap, data⟩ := (pres.correct v.1 bounds.1 v.2 bounds.2).mp ok
    exact ⟨v, ⟨⟨bounds.1.1, bounds.2.1.le, cap⟩, data⟩, rfl⟩
  apply mem_interior_iff_mem_nhds.mpr
  by_cases active : ∃ i, ((pres.group i).atDrop z).eval a = 0
  · obtain ⟨i, root⟩ := active
    have simple : ((pres.group i).atDrop z).deriv.eval a ≠ 0 := fun h =>
      regular ⟨i, root, Or.inl h⟩
    filter_upwards [(pres.group i).continue_simple root simple (box.and inactive)] with w hw
    obtain ⟨x, ⟨bounds, other⟩, accepted⟩ := hw
    refine enter (x, w) bounds fun j => ?_
    by_cases eq : j = i
    · simpa only [eq] using accepted
    · exact other j fun h => regular ⟨i, root, Or.inr ⟨j, eq, h⟩⟩
  · have fixed : Continuous (fun w : ℝ => (a, w)) := continuous_const.prodMk continuous_id
    filter_upwards [fixed.continuousAt.tendsto.eventually (box.and inactive)] with w hw
    exact enter (a, w) hw.1 (fun i => hw.2 i (fun h => active ⟨i, h⟩))

/-- Every interior frontier of the existential tagged physical query is supported
by a weak repeated root or two distinct active groups, even if the section is empty. -/
theorem frontier_has_critical {t : Transcript n} {ι : Type*} [Finite ι] (pres : Presentation t ι)
    {z : ℝ} (inside : z ∈ Ioo 0 1) (boundary : z ∈ frontier (drops t)) :
    ∃ a, Domain a z ∧ WeakPoint t a z ∧ Critical pres.group a z := by
  obtain ⟨a, point⟩ := lift_closure boundary.1
  have weak := weak_of_mem_closure point
  refine ⟨a, weak.domain inside, weak, ?_⟩
  by_contra regular
  exact boundary.2 (regular_interior pres inside point regular)

/-- On any preconnected sector that avoids the weak critical points, the tagged
existential answer at one sample holds exactly when it holds at every other drop. -/
theorem sector_constancy {t : Transcript n} {ι : Type*} [Finite ι] (pres : Presentation t ι)
    {S : Set ℝ} (connected : IsPreconnected S) (inside : S ⊆ Ioo 0 1)
    (regular : ∀ z ∈ S, ∀ a, WeakPoint t a z → ¬ Critical pres.group a z)
    {v w : ℝ} (hv : v ∈ S) (hw : w ∈ S) : v ∈ drops t ↔ w ∈ drops t := by
  have near {z : ℝ} (hs : z ∈ S) (hz : z ∈ closure (drops t)) : z ∈ interior (drops t) := by
    by_contra out
    obtain ⟨a, _, weak, contact⟩ := frontier_has_critical pres (inside hs) ⟨hz, out⟩
    exact regular z hs a weak contact
  have allOf {x : ℝ} (hx : x ∈ S) (fit : x ∈ drops t) : S ⊆ interior (drops t) :=
    connected.subset_of_closure_inter_subset isOpen_interior ⟨x, hx, near hx (subset_closure fit)⟩
      (fun _ p => near p.2 (closure_mono interior_subset p.1))
  exact ⟨fun h => interior_subset (allOf hv h hw), fun h => interior_subset (allOf hw h hv)⟩

/-- Quadratic compliance polynomials for an ordered pair and a floor endpoint.
Here h is the difference between the lower and upper powers. -/
def pairQuad (c x y h z : ℝ) : Quad :=
  ⟨h * x * y, h * (x + y), h - c * z ^ 2 * (x - y)⟩

def floorQuad (c x u z : ℝ) : Quad := ⟨-u * x, c * z * x - u, c * z - c * z ^ 2⟩

theorem pairQuad_eval (c : HeatScale) (i j : Reading) (a z : ℝ) :
    (pairQuad c.value i.change j.change ((i.lower : ℝ) - j.upper) z).eval a =
      pairResidual c a z i j := by
  unfold pairQuad Quad.eval pairResidual heat denominator
  ring

theorem floorQuad_eval (c : HeatScale) (j : Reading) (a z : ℝ) :
    (floorQuad c.value j.change j.upper z).eval a = floorResidual c a z j := by
  unfold floorQuad Quad.eval floorResidual heat denominator
  ring

/-- At a feasible interior floor contact the compliance derivative is strictly
negative. Clearing its positive multiplier keeps the proof valid for negative edits. -/
theorem floor_root_derivative_neg (c : HeatScale) (j : Reading) {a z : ℝ} (dom : Domain a z)
    (inside : z ∈ Ioo 0 1) (root : floorResidual c a z j = 0) :
    (floorQuad c.value j.change j.upper z).deriv.eval a < 0 := by
  let x : ℝ := j.change
  let q := floorQuad c.value x j.upper z
  have hq : q.eval a = 0 := (floorQuad_eval c j a z).trans root
  have d := denominator_pos dom j
  have cpos : 0 < (c.value : ℝ) := by exact_mod_cast c.positive
  have identity : (a * denominator a j) * q.deriv.eval a - (1 + 2 * a * x) * q.eval a =
      -(c.value : ℝ) * z * (1 - z) * (denominator a j) ^ 2 -
        (c.value : ℝ) * z ^ 2 * (a * x) ^ 2 := by
    dsimp [q, x, floorQuad, Quad.eval, Quad.deriv, denominator]
    ring
  rw [hq, mul_zero, sub_zero] at identity
  have strong := mul_pos (mul_pos (mul_pos cpos inside.1) (sub_pos.mpr inside.2)) (sq_pos_of_pos d)
  have weak := mul_nonneg (mul_nonneg cpos.le (sq_nonneg z)) (sq_nonneg (a * x))
  exact neg_of_mul_neg_right (show a * denominator a j * q.deriv.eval a < 0 by
    rw [identity]; linarith only [strong, weak]) (mul_pos dom.positiveCompliance d).le

/-- Singleton opposite orientations represent the same whole polynomial up to sign. -/
abbrev singletonBand (r : Reading) : Prop := r.lower = r.upper

private theorem single_tags {r : Reading} (h : singletonBand r) :
    r.lowerTag = .closed ∧ r.upperTag = .closed := by
  have valid := r.nonempty
  change r.lower = r.upper at h
  cases hl : r.lowerTag <;> cases hu : r.upperTag <;>
    simp [hl, hu, h, Endpoints.pair, Endpoints.allows] at valid ⊢

private theorem single_pair_neg (c : HeatScale) {i j : Reading} (hi : singletonBand i) (hj : singletonBand j)
    (a z : ℝ) : pairResidual c a z j i = -pairResidual c a z i j := by
  unfold pairResidual
  rw [show i.lower = i.upper from hi, show j.lower = j.upper from hj]
  ring

private def tagSigns (tag : Endpoints) : Set Sign :=
  {s | BranchHeatVirtualSubstitution.accepts (tag == .openInterval) s}

private theorem tagSigns_sgn (tag : Endpoints) (v : ℝ) :
    sgn v ∈ tagSigns tag ↔ tag.allows v 0 := by
  change BranchHeatVirtualSubstitution.accepts _ _ ↔ _
  rw [BranchHeatVirtualSubstitution.accepts_sgn]
  cases tag <;> rfl

private theorem neg_mem_tagSigns (tag : Endpoints) : Sign.neg ∈ tagSigns tag := Or.inl rfl

private def capGroup : Group where
  atDrop z := ⟨0, 1, z - 1⟩
  continuous_eval := by unfold Quad.eval; fun_prop
  allowed := tagSigns .closed
  inhabited := ⟨_, neg_mem_tagSigns _⟩

private def floorGroup (c : HeatScale) (r : Reading) : Group where
  atDrop := floorQuad c.value r.change r.upper
  continuous_eval := by unfold floorQuad Quad.eval; fun_prop
  allowed := tagSigns r.upperTag
  inhabited := ⟨_, neg_mem_tagSigns _⟩

private def pairGroup (c : HeatScale) (i j : Reading) : Group := by
  classical
  exact {
    atDrop := pairQuad c.value i.change j.change ((i.lower : ℝ) - j.upper)
    continuous_eval := by unfold pairQuad Quad.eval; fun_prop
    allowed := if singletonBand i ∧ singletonBand j then {Sign.zero} else tagSigns (i.lowerTag.pair j.upperTag)
    inhabited := by
      split
      · exact ⟨.zero, rfl⟩
      · exact ⟨_, neg_mem_tagSigns _⟩ }

private theorem cap_passes (a z : ℝ) : capGroup.Passes a z ↔ a + z ≤ 1 := by
  change sgn _ ∈ tagSigns _ ↔ _
  rw [tagSigns_sgn]
  change 0 * a ^ 2 + 1 * a + (z - 1) ≤ 0 ↔ _
  constructor <;> intro h <;> linarith only [h]

private theorem floor_passes (c : HeatScale) (r : Reading) (a z : ℝ) :
    (floorGroup c r).Passes a z ↔ r.upperTag.allows (floorResidual c a z r) 0 := by
  simp only [Group.Passes, floorGroup, tagSigns_sgn, floorQuad_eval]

private theorem pair_passes (c : HeatScale) (i j : Reading) (a z : ℝ) :
    (pairGroup c i j).Passes a z ↔
      if singletonBand i ∧ singletonBand j then pairResidual c a z i j = 0
      else (i.lowerTag.pair j.upperTag).allows (pairResidual c a z i j) 0 := by
  classical
  unfold Group.Passes pairGroup
  rw [pairQuad_eval]
  split
  · simp only [mem_singleton_iff]
    rcases lt_trichotomy (pairResidual c a z i j) 0 with neg | zero | pos
    · simp [sgn_neg neg, neg.ne]
    · simp [zero]
    · simp [sgn_pos pos, pos.ne']
  · exact tagSigns_sgn _ _

/-- Distinct orientations are retained except for two singleton bands, whose reverse
row is represented by the equality sign on the forward row. -/
def PairIndex (t : Transcript n) := {p : Fin (n+1) × Fin (n+1) //
  p.1 ≠ p.2 ∧ (p.1 < p.2 ∨ ¬ (singletonBand (t.reading p.1) ∧ singletonBand (t.reading p.2)))}

abbrev PhysicalIndex (t : Transcript n) := Unit ⊕ (Fin (n+1) ⊕ PairIndex t)

instance (t : Transcript n) : Finite (PairIndex t) := by unfold PairIndex; infer_instance

private theorem self_pair (c : HeatScale) (r : Reading) {a z : ℝ} (dom : Domain a z) :
    (r.lowerTag.pair r.upperTag).allows (pairResidual c a z r r) 0 := by
  rw [show pairResidual c a z r r = ((r.lower : ℝ) - r.upper) * (denominator a r * denominator a r)
    by unfold pairResidual; ring]
  apply (Endpoints.residual_iff _ (mul_pos (denominator_pos dom r) (denominator_pos dom r))).mpr
  have ok := r.nonempty
  cases tag : r.lowerTag.pair r.upperTag <;> simp only [tag, Endpoints.allows] at ok ⊢ <;>
    exact_mod_cast ok

/-- Explicit grouping sufficient for the weak frontier theorem. Any additional
proportional groups may be merged by a producer that proves the same equivalence. -/
def physicalPresentation (t : Transcript n) : Presentation t (PhysicalIndex t) where
  group
    | .inl _ => capGroup
    | .inr (.inl j) => floorGroup t.scale (t.reading j)
    | .inr (.inr p) => pairGroup t.scale (t.reading p.1.1) (t.reading p.1.2)
  correct := by
    classical
    intro a ha z hz
    constructor
    · intro rows
      have cap := (cap_passes a z).mp (rows (.inl ()))
      have dom : Domain a z := ⟨ha.1, hz.1.le, cap⟩
      refine ⟨cap, (fun i j => ?_), (fun j => (floor_passes ..).mp (rows (.inr (.inl j))))⟩
      by_cases eq : i = j
      · subst j; exact self_pair t.scale _ dom
      by_cases both : singletonBand (t.reading i) ∧ singletonBand (t.reading j)
      · have zero : pairResidual t.scale a z (t.reading i) (t.reading j) = 0 := by
          rcases lt_or_gt_of_ne eq with lt | gt
          · let key : PairIndex t := ⟨(i, j), eq, Or.inl lt⟩
            simpa only [if_pos both] using
              (pair_passes t.scale (t.reading i) (t.reading j) a z).mp (rows (.inr (.inr key)))
          · let key : PairIndex t := ⟨(j, i), Ne.symm eq, Or.inl gt⟩
            have rev : pairResidual t.scale a z (t.reading j) (t.reading i) = 0 := by
              simpa only [if_pos (And.intro both.2 both.1)] using
                (pair_passes t.scale (t.reading j) (t.reading i) a z).mp (rows (.inr (.inr key)))
            linarith only [rev, single_pair_neg t.scale both.1 both.2 a z]
        rw [zero, (single_tags both.1).1, (single_tags both.2).2]
        exact le_rfl
      · let key : PairIndex t := ⟨(i, j), eq, Or.inr both⟩
        simpa only [key, both, if_false] using (pair_passes ..).mp (rows (.inr (.inr key)))
    · rintro ⟨cap, data⟩ (u | (j | key))
      · exact (cap_passes a z).mpr cap
      · exact (floor_passes ..).mpr (data.2 j)
      · let i := t.reading key.1.1
        let j := t.reading key.1.2
        apply (pair_passes t.scale i j a z).mpr
        by_cases both : singletonBand i ∧ singletonBand j
        · rw [if_pos both]
          have forward := Endpoints.allows_le (data.1 key.1.1 key.1.2)
          have reverse := Endpoints.allows_le (data.1 key.1.2 key.1.1)
          linarith only [forward, reverse, single_pair_neg t.scale both.1 both.2 a z]
        · rw [if_neg both]
          exact data.1 _ _

/-- Closed endpoint bands retain exactly the readings used by a weak contact. -/
private def closeReading (r : Reading) : Reading :=
  { r with lowerTag := .closed, upperTag := .closed, nonempty := Endpoints.allows_le r.nonempty }

private def closeTranscript (t : Transcript n) : Transcript n :=
  { t with reading i := closeReading (t.reading i) }

def power (c : HeatScale) (a z b : ℝ) (r : Reading) : ℝ := b + rise c a z r

def WeakBaseline (t : Transcript n) (a z b : ℝ) : Prop :=
  floorPower t.scale a z ≤ b ∧ ∀ i,
    ((t.reading i).lower : ℝ) ≤ power t.scale a z b (t.reading i) ∧
      power t.scale a z b (t.reading i) ≤ ((t.reading i).upper : ℝ)

theorem WeakPoint.exists_baseline {t : Transcript n} {a z : ℝ} (w : WeakPoint t a z)
    (dom : Domain a z) : ∃ b, WeakBaseline t a z b :=
  ((closeTranscript t).projected_iff dom).mp ⟨w.pairs, w.floors⟩

theorem power_gap (c : HeatScale) {a z : ℝ} (dom : Domain a z) (b : ℝ) (i j : Reading) :
    (power c a z b i - power c a z b j) * (denominator a i * denominator a j) =
      heat c z * ((i.change : ℝ) - j.change) := by
  unfold power rise
  field_simp [(denominator_pos dom i).ne', (denominator_pos dom j).ne']
  unfold denominator
  ring

private theorem pair_pins {t : Transcript n} {a z b : ℝ} (dom : Domain a z)
    (bounds : WeakBaseline t a z b) {i j : Fin (n+1)}
    (root : pairResidual t.scale a z (t.reading i) (t.reading j) = 0) :
    power t.scale a z b (t.reading i) = (t.reading i).lower ∧
    power t.scale a z b (t.reading j) = (t.reading j).upper := by
  have gap := power_gap t.scale dom b (t.reading i) (t.reading j)
  unfold pairResidual at root
  rw [← gap, ← mul_assoc] at root
  have eq := mul_right_cancel₀
    (mul_pos (denominator_pos dom (t.reading i)) (denominator_pos dom (t.reading j))).ne'
    (show (((t.reading i).lower : ℝ) - (t.reading j).upper) *
      (denominator a (t.reading i) * denominator a (t.reading j)) = _ from by
        apply sub_eq_zero.mp
        simpa only [mul_assoc] using root)
  constructor <;> linarith only [eq, (bounds.2 i).1, (bounds.2 j).2]

private theorem floor_eq_power (c : HeatScale) {a z : ℝ} (dom : Domain a z) (r : Reading)
    (u : ℝ) : (floorQuad c.value r.change u z).eval a =
      (power c a z (floorPower c a z) r - u) * (a * denominator a r) := by
  unfold power floorPower rise floorQuad Quad.eval
  field_simp [dom.positiveCompliance.ne', (denominator_pos dom r).ne']
  unfold heat denominator
  ring

private theorem floor_pins {t : Transcript n} {a z b : ℝ} (dom : Domain a z)
    (bounds : WeakBaseline t a z b) {j : Fin (n+1)}
    (root : floorResidual t.scale a z (t.reading j) = 0) :
    b = floorPower t.scale a z ∧ power t.scale a z b (t.reading j) = (t.reading j).upper := by
  rw [← floorQuad_eval, floor_eq_power t.scale dom] at root
  have h := sub_eq_zero.mp ((mul_eq_zero.mp root).resolve_right
    (mul_pos dom.positiveCompliance (denominator_pos dom _)).ne')
  have hi := (bounds.2 j).2
  unfold power at h hi ⊢
  constructor <;> linarith only [bounds.1, h, hi]

/-- Either endpoint may define a floor or triple event, independently of its tag. -/
def IsEndpoint (r : Reading) (p : ℚ) : Prop := p = r.lower ∨ p = r.upper

/-- Geometric contacts supporting an interior frontier. The same weak baseline
is used for all powers of a triple. An active pair together with any floor row
uses both endpoints of the pair at the floor. -/
inductive Contact (t : Transcript n) (a z : ℝ) : Prop
  | capPair (i j : Fin (n+1)) (different : i ≠ j) (cap : a + z = 1)
      (root : pairResidual t.scale a z (t.reading i) (t.reading j) = 0)
  | capFloor (i : Fin (n+1)) (cap : a + z = 1)
      (root : floorResidual t.scale a z (t.reading i) = 0)
  | tangent (i j : Fin (n+1)) (different : i ≠ j)
      (root : pairResidual t.scale a z (t.reading i) (t.reading j) = 0)
      (slope : (pairQuad t.scale.value (t.reading i).change (t.reading j).change
        ((t.reading i).lower - (t.reading j).upper) z).deriv.eval a = 0)
  | atFloor (i j : Fin (n+1)) (different : i ≠ j) (p q : ℚ)
      (pi : IsEndpoint (t.reading i) p) (pj : IsEndpoint (t.reading j) q)
      (first : power t.scale a z (floorPower t.scale a z) (t.reading i) = p)
      (second : power t.scale a z (floorPower t.scale a z) (t.reading j) = q)
  | triple (i j k : Fin (n+1)) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (p q r : ℚ)
      (pi : IsEndpoint (t.reading i) p) (pj : IsEndpoint (t.reading j) q)
      (pk : IsEndpoint (t.reading k) r) (b : ℝ)
      (first : power t.scale a z b (t.reading i) = p)
      (second : power t.scale a z b (t.reading j) = q)
      (third : power t.scale a z b (t.reading k) = r)

private theorem two_pairs_contact {t : Transcript n} {a z b : ℝ} (dom : Domain a z)
    (bounds : WeakBaseline t a z b) (u v : PairIndex t) (distinct : u ≠ v)
    (root : pairResidual t.scale a z (t.reading u.1.1) (t.reading u.1.2) = 0)
    (root' : pairResidual t.scale a z (t.reading v.1.1) (t.reading v.1.2) = 0) : Contact t a z := by
  obtain ⟨⟨i,j⟩, ij, kept⟩ := u
  obtain ⟨⟨k,l⟩, kl, kept'⟩ := v
  obtain ⟨hi, hj⟩ := pair_pins dom bounds root
  obtain ⟨hk, hl⟩ := pair_pins dom bounds root'
  by_cases newK : i ≠ k ∧ j ≠ k
  · exact .triple i j k ij newK.1 newK.2 _ _ _ (.inl rfl) (.inr rfl) (.inl rfl) b hi hj hk
  by_cases newL : i ≠ l ∧ j ≠ l
  · exact .triple i j l ij newL.1 newL.2 _ _ _ (.inl rfl) (.inr rfl) (.inr rfl) b hi hj hl
  have forms : (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
    change i ≠ j at ij
    change k ≠ l at kl
    grind
  rcases forms with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (distinct (Subtype.ext rfl)).elim
  · have both : singletonBand (t.reading i) ∧ singletonBand (t.reading j) :=
      ⟨by exact_mod_cast hi.symm.trans hl, by exact_mod_cast hk.symm.trans hj⟩
    have order : i < j := kept.resolve_right (not_not_intro both)
    have reverse : j < i := kept'.resolve_right (not_not_intro ⟨both.2, both.1⟩)
    exact (not_lt_of_gt order reverse).elim

/-- The geometric classifier acts on the actual physical presentation, including
coincident specializations and the retained equality row for opposite singletons. -/
theorem classify_critical {t : Transcript n} {a z : ℝ} (w : WeakPoint t a z)
    (inside : z ∈ Ioo 0 1) (critical : Critical (physicalPresentation t).group a z) :
    Contact t a z := by
  have dom := w.domain inside
  obtain ⟨b, bounds⟩ := w.exists_baseline dom
  let g := (physicalPresentation t).group
  let vanishes (i : PhysicalIndex t) := ((g i).atDrop z).eval a = 0
  have capEq (h : vanishes (.inl ())) : a + z = 1 := by
    change 0 * a ^ 2 + 1 * a + (z - 1) = 0 at h
    linarith only [h]
  have floorEq (j) (h : vanishes (.inr (.inl j))) :
      floorResidual t.scale a z (t.reading j) = 0 := (floorQuad_eval ..).symm.trans h
  have pairEq (u : PairIndex t) (h : vanishes (.inr (.inr u))) :
      pairResidual t.scale a z (t.reading u.1.1) (t.reading u.1.2) = 0 :=
    (pairQuad_eval ..).symm.trans h
  have floorPair (i : Fin (n+1)) (u : PairIndex t)
      (f : vanishes (.inr (.inl i))) (p : vanishes (.inr (.inr u))) : Contact t a z := by
    obtain ⟨base, _⟩ := floor_pins dom bounds (floorEq i f)
    obtain ⟨low, high⟩ := pair_pins dom bounds (pairEq u p)
    exact .atFloor _ _ u.2.1 _ _ (.inl rfl) (.inr rfl) (base ▸ low) (base ▸ high)
  obtain ⟨i, root, slope | ⟨j, different, second⟩⟩ := critical
  · rcases i with u | (f | p)
    · change 0 * a ^ 2 + (2*0) * a + 1 = 0 at slope
      norm_num at slope
    · exact ((floor_root_derivative_neg t.scale _ dom inside (floorEq f root)).ne slope).elim
    · exact .tangent _ _ p.2.1 (pairEq p root) slope
  · rcases i with ⟨⟩ | (i | u) <;> rcases j with ⟨⟩ | (j | v)
    · exact (different rfl).elim
    · exact .capFloor j (capEq root) (floorEq j second)
    · exact .capPair _ _ v.2.1 (capEq root) (pairEq v second)
    · exact .capFloor i (capEq second) (floorEq i root)
    · have ne : i ≠ j := fun e => different (by rw [e])
      obtain ⟨base, hi⟩ := floor_pins dom bounds (floorEq i root)
      obtain ⟨_, hj⟩ := floor_pins dom bounds (floorEq j second)
      exact .atFloor i j ne _ _ (.inr rfl) (.inr rfl) (base ▸ hi) (base ▸ hj)
    · exact floorPair i v root second
    · exact .capPair _ _ u.2.1 (capEq second) (pairEq u root)
    · exact floorPair j u second root
    · exact two_pairs_contact dom bounds u v (fun e => different (by rw [e]))
        (pairEq u root) (pairEq v second)

open Polynomial
open BranchHeatVirtualSubstitution.Param (value value_C)

/-- Three rational coefficients produce an ordinary rational polynomial in drop. -/
private def quadratic (a b d : ℚ) : ℚ[X] := C a * X^2 + C b * X + C d

private theorem quadratic_degree (a b d : ℚ) : (quadratic a b d).natDegree ≤ 2 := by
  unfold quadratic
  apply (natDegree_add_le ..).trans (max_le _ (by simp))
  apply (natDegree_add_le ..).trans (max_le _ _)
  · exact (natDegree_C_mul_le ..).trans (by simp)
  · exact (natDegree_C_mul_le ..).trans (by simp)

private theorem quadratic_value (a b d : ℚ) (z : ℝ) :
    value z (quadratic a b d) = (a : ℝ)*z^2 + (b : ℝ)*z + d := by
  simp [quadratic, value]

def capPairColumn (c x y h : ℚ) : ℚ[X] :=
  quadratic (h*x*y - c*(x-y)) (-h*(x+y+2*x*y)) (h*(1+x)*(1+y))

def capFloorColumn (c x u : ℚ) : ℚ[X] := quadratic 0 (c*(1+x)+u*x) (-u*(1+x))

def tangentColumn (c x y h : ℚ) : ℚ[X] :=
  quadratic (4*c*h*x*y*(x-y)) 0 (h^2*(x-y)^2)

/-- When the interpolation divisor vanishes, the column is the surviving affine
equation. The other branch is the cleared quadratic floor contact. -/
def twoFloorColumn (c x y p q : ℚ) : ℚ[X] :=
  let k := p*x-q*y
  if k = 0 then quadratic 0 (c*(x-y)) (-(p-q))
  else quadratic (c^2*x*y*(x-y)*(p-q)-c*k^2)
    (c*(x-y)*(p-q)*(p*x+q*y)) (p*q*(p-q)*(x-y))

private def tripleA {K : Type*} [Ring K] (x y v p q r : K) : K :=
  (q-p)*(v-x)*y - (r-p)*(y-x)*v

private def tripleC {K : Type*} [Ring K] (x y v p q r : K) : K :=
  (q-p)*(v-x) - (r-p)*(y-x)

def tripleColumn (c x y v p q r : ℚ) : ℚ[X] :=
  let A := tripleA x y v p q r
  let C' := tripleC x y v p q r
  quadratic (c*A^2*(y-x)) 0 (-(q-p)*(A-C'*x)*(A-C'*y))

/-- The unpruned columns use distinct ordered pair rows and increasing *indices*
for unordered floor pairs and triples. Every endpoint choice has at most two
values per reading. The guards below permit extra harmless constant columns. -/
inductive Emitted (t : Transcript n) : ℚ[X] → Prop
  | capPair (i j : Fin (n+1)) (ij : i ≠ j) :
    Emitted t (capPairColumn t.scale.value (t.reading i).change (t.reading j).change
      ((t.reading i).lower-(t.reading j).upper))
  | capFloor (i : Fin (n+1)) :
    Emitted t (capFloorColumn t.scale.value (t.reading i).change (t.reading i).upper)
  | tangent (i j : Fin (n+1)) (ij : i ≠ j)
      (quadraticRow : ((t.reading i).lower-(t.reading j).upper)*(t.reading i).change*
        (t.reading j).change ≠ 0) :
    Emitted t (tangentColumn t.scale.value (t.reading i).change (t.reading j).change
      ((t.reading i).lower-(t.reading j).upper))
  | atFloor (i j : Fin (n+1)) (ij : i < j) (p q : ℚ)
      (pi : IsEndpoint (t.reading i) p) (pj : IsEndpoint (t.reading j) q) :
    Emitted t (twoFloorColumn t.scale.value (t.reading i).change (t.reading j).change p q)
  | triple (i j k : Fin (n+1)) (ij : i < j) (jk : j < k) (p q r : ℚ)
      (pi : IsEndpoint (t.reading i) p) (pj : IsEndpoint (t.reading j) q)
      (pk : IsEndpoint (t.reading k) r) :
    Emitted t (tripleColumn t.scale.value (t.reading i).change (t.reading j).change
      (t.reading k).change p q r)

theorem Emitted.degree_le {t : Transcript n} {P : ℚ[X]} (h : Emitted t P) : P.natDegree ≤ 2 := by
  cases h <;> first | exact quadratic_degree .. |
    (dsimp only [twoFloorColumn]; split <;> exact quadratic_degree ..)

/-- A retained supporting column must genuinely depend on the drop. -/
def EventRoot (t : Transcript n) (z : ℝ) : Prop :=
  ∃ P, Emitted t P ∧ 0 < P.natDegree ∧ value z P = 0

private theorem nonconstant {P : ℚ[X]} {z : ℝ} (atRoot : value z P = 0)
    (nonzero : value 0 P ≠ 0) : 0 < P.natDegree := by
  by_contra! low
  have coeff := eq_C_of_natDegree_le_zero low
  rw [coeff, value_C] at nonzero atRoot
  exact nonzero atRoot

private theorem power_floor_pos (c : HeatScale) {a z : ℝ} (dom : Domain a z)
    (inside : z ∈ Ioo 0 1) (r : Reading) : 0 < power c a z (floorPower c a z) r := by
  have d := denominator_pos dom r
  have cp : 0 < (c.value : ℝ) := by exact_mod_cast c.positive
  have x : -1 < (r.change : ℝ) := by exact_mod_cast r.positiveReplacement
  have dz : 0 < denominator a r - z := by
    unfold denominator
    nlinarith only [dom.cap, mul_pos dom.positiveCompliance (show 0 < 1 + (r.change : ℝ) by
      linarith only [x])]
  have identity : power c a z (floorPower c a z) r * (a * denominator a r) =
      (c.value : ℝ) * z * (denominator a r - z) := by
    unfold power rise floorPower
    field_simp [dom.positiveCompliance.ne', d.ne']
    unfold heat denominator
    ring
  exact pos_of_mul_pos_left (identity ▸ mul_pos (mul_pos cp inside.1) dz)
    (mul_pos dom.positiveCompliance d).le

private theorem floor_pair_vanish {c x y p q a z : ℝ} (ha : 0 < a)
    (hx : (floorQuad c x p z).eval a = 0) (hy : (floorQuad c y q z).eval a = 0) :
    let k := p*x-q*y
    let u := c*(x-y)*z-(p-q)
    k*a = u ∧ c*z*k*(k+x*u) - c*z^2*k^2 - p*u*(k+x*u) = 0 := by
  dsimp only
  let k := p*x-q*y
  let u := c*(x-y)*z-(p-q)
  have eq : a*(k*a-u) = 0 := by
    dsimp [k, u]
    dsimp [floorQuad, Quad.eval] at hx hy
    linear_combination hy - hx
  have line := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left ha.ne')
  refine ⟨line, ?_⟩
  change c*z*k*(k+x*u) - c*z^2*k^2 - p*u*(k+x*u) = 0
  rw [←line]
  dsimp [floorQuad, Quad.eval] at hx
  linear_combination k^2*hx

private theorem floor_event {t : Transcript n} {a z : ℝ} (dom : Domain a z)
    (inside : z ∈ Ioo 0 1) (edits : Function.Injective (fun i => (t.reading i).change))
    (i j : Fin (n+1)) (ij : i < j) (p q : ℚ)
    (pi : IsEndpoint (t.reading i) p) (pj : IsEndpoint (t.reading j) q)
    (hi : power t.scale a z (floorPower t.scale a z) (t.reading i) = p)
    (hj : power t.scale a z (floorPower t.scale a z) (t.reading j) = q) : EventRoot t z := by
  let c := t.scale.value
  let x := (t.reading i).change
  let y := (t.reading j).change
  have xd : x ≠ y := fun h => ij.ne (edits h)
  have dx : (x : ℝ) - y ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast xd)
  have cp : 0 < (c : ℝ) := by exact_mod_cast t.scale.positive
  have heatPos : 0 < heat t.scale z := mul_pos cp (sq_pos_of_pos inside.1)
  have dp : (p : ℝ) - q ≠ 0 := by
    have gap := power_gap t.scale dom (floorPower t.scale a z) (t.reading i) (t.reading j)
    rw [hi, hj] at gap
    intro zero
    rw [zero, zero_mul] at gap
    exact (mul_ne_zero heatPos.ne' dx) gap.symm
  have ppos := hi ▸ power_floor_pos t.scale dom inside (t.reading i)
  have qpos := hj ▸ power_floor_pos t.scale dom inside (t.reading j)
  have row (r : Reading) (u : ℚ) (h : power t.scale a z (floorPower t.scale a z) r = u) :
      (floorQuad c r.change u z).eval a = 0 := by
    rw [floor_eq_power t.scale dom, h, sub_self, zero_mul]
  obtain ⟨line, poly⟩ := floor_pair_vanish dom.positiveCompliance
    (row _ _ hi) (row _ _ hj)
  change ((p : ℝ)*x - q*y)*a = _ at line
  change (c : ℝ)*z*((p : ℝ)*x - q*y)*_ - _ - _ = 0 at poly
  let P := twoFloorColumn c x y p q
  have root : value z P = 0 := by
    dsimp only [P, twoFloorColumn]
    split
    · rename_i k
      have zero : (p : ℝ)*x-q*y = 0 := by exact_mod_cast k
      rw [zero, zero_mul] at line
      rw [quadratic_value]
      push_cast
      change 0 = (c : ℝ)*((x : ℝ)-y)*z-(p-q) at line
      linarith only [line]
    · rw [quadratic_value]
      push_cast
      dsimp [c,x,y] at poly ⊢
      linear_combination poly
  refine ⟨P, .atFloor i j ij p q pi pj, nonconstant root ?_, root⟩
  dsimp only [P, twoFloorColumn]
  split
  · rw [quadratic_value]
    push_cast
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, neg_ne_zero] using dp
  · rw [quadratic_value]
    simpa using mul_ne_zero (mul_ne_zero (mul_ne_zero ppos.ne' qpos.ne') dp) dx

private theorem triple_vanish {c x y v p q r a z : ℝ} (positive : 0 < c*z^2) (d : 1+a*x ≠ 0)
    (xy : y-x ≠ 0) (xv : v-x ≠ 0) (yv : y-v ≠ 0)
    (eqY : (q-p)*(1+a*y)*(1+a*x) = c*z^2*(y-x))
    (eqV : (r-p)*(1+a*v)*(1+a*x) = c*z^2*(v-x)) :
    let A := tripleA x y v p q r
    let C' := tripleC x y v p q r
    A ≠ 0 ∧ c*A^2*(y-x)*z^2 - (q-p)*(A-C'*x)*(A-C'*y) = 0 := by
  dsimp only
  let A := tripleA x y v p q r
  let C' := tripleC x y v p q r
  have cross : (a*A+C')*(1+a*x) = 0 := by
    dsimp [A, C', tripleA, tripleC]
    linear_combination (v-x)*eqY - (y-x)*eqV
  have elimination := (mul_eq_zero.mp cross).resolve_right d
  have dp : q-p ≠ 0 := fun h => (mul_ne_zero positive.ne' xy)
    (by simpa only [h, zero_mul] using eqY.symm)
  have nonzero : A ≠ 0 := by
    intro zero
    have eqc : C' = 0 := by simpa only [zero, mul_zero, zero_add] using elimination
    have mixed : (q-p)*(v-x) = (r-p)*(y-x) := sub_eq_zero.mp eqc
    have vanish : ((q-p)*(v-x))*(y-v) = 0 := by
      change (q-p)*(v-x)*y-(r-p)*(y-x)*v = 0 at zero
      rw [←mixed] at zero
      linarith only [zero]
    exact (mul_ne_zero (mul_ne_zero dp xv) yv) vanish
  refine ⟨nonzero, ?_⟩
  change c*A^2*(y-x)*z^2 - (q-p)*(A-C'*x)*(A-C'*y) = 0
  rw [show C' = -a*A by linarith only [elimination]]
  linear_combination -A^2*eqY

private theorem triple_event {t : Transcript n} {a z : ℝ} (dom : Domain a z)
    (inside : z ∈ Ioo 0 1) (edits : Function.Injective (fun i => (t.reading i).change))
    (i j k : Fin (n+1)) (ij : i < j) (jk : j < k) (p q r : ℚ)
    (pi : IsEndpoint (t.reading i) p) (pj : IsEndpoint (t.reading j) q)
    (pk : IsEndpoint (t.reading k) r) (b : ℝ)
    (hi : power t.scale a z b (t.reading i) = p) (hj : power t.scale a z b (t.reading j) = q)
    (hk : power t.scale a z b (t.reading k) = r) : EventRoot t z := by
  let c := t.scale.value
  let x := (t.reading i).change
  let y := (t.reading j).change
  let v := (t.reading k).change
  have dx {m l : Fin (n+1)} (h : m ≠ l) :
      ((t.reading m).change : ℝ) - (t.reading l).change ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (fun eq => h (edits eq) : (t.reading m).change ≠ (t.reading l).change))
  have cp : 0 < (c : ℝ) := by exact_mod_cast t.scale.positive
  have eqY := power_gap t.scale dom b (t.reading j) (t.reading i)
  have eqV := power_gap t.scale dom b (t.reading k) (t.reading i)
  rw [hi, hj] at eqY
  rw [hi, hk] at eqV
  obtain ⟨nonzero, vanish⟩ := triple_vanish (p := (p : ℝ)) (q := (q : ℝ)) (r := (r : ℝ)) (mul_pos cp (sq_pos_of_pos inside.1))
    (denominator_pos dom (t.reading i)).ne' (dx ij.ne') (dx (ij.trans jk).ne') (dx jk.ne)
    (by simpa only [mul_assoc, denominator, heat, c] using eqY)
    (by simpa only [mul_assoc, denominator, heat, c] using eqV)
  let P := tripleColumn c x y v p q r
  have eval (w : ℝ) : value w P =
      (c : ℝ)*(tripleA (x : ℝ) y v p q r)^2*(y-x)*w^2 -
        (q-p : ℝ)*(tripleA (x : ℝ) y v p q r-tripleC (x : ℝ) y v p q r*x)*
        (tripleA (x : ℝ) y v p q r-tripleC (x : ℝ) y v p q r*y) := by
    simp only [P, tripleColumn, quadratic_value, tripleA, tripleC]
    push_cast
    ring
  have root : value z P = 0 := (eval z).trans vanish
  refine ⟨P, .triple i j k ij jk p q r pi pj pk, nonconstant root ?_, root⟩
  intro atZero
  have leading := mul_ne_zero (mul_ne_zero (mul_ne_zero cp.ne' (pow_ne_zero 2 nonzero))
    (dx ij.ne')) (pow_ne_zero 2 inside.1.ne')
  rw [eval, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_sub] at atZero
  apply leading
  change (c : ℝ)*(tripleA (x : ℝ) y v p q r)^2*(y-x)*z^2 = 0
  linarith only [show (c : ℝ)*(tripleA (x : ℝ) y v p q r)^2*(y-x)*z^2 - _ = 0 from vanish,
    atZero]

private theorem pair_difference_ne {t : Transcript n} {a z : ℝ} (inside : z ∈ Ioo 0 1)
    (edits : Function.Injective (fun i => (t.reading i).change)) {i j : Fin (n+1)}
    (ij : i ≠ j) (root : pairResidual t.scale a z (t.reading i) (t.reading j) = 0) :
    ((t.reading i).lower : ℝ) - (t.reading j).upper ≠ 0 ∧
      ((t.reading i).change : ℝ) - (t.reading j).change ≠ 0 := by
  have dx : (t.reading i).change ≠ (t.reading j).change := fun eq => ij (edits eq)
  have cast : ((t.reading i).change : ℝ) - (t.reading j).change ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast dx)
  refine ⟨fun h => ?_, cast⟩
  have cp : 0 < (t.scale.value : ℝ) := by exact_mod_cast t.scale.positive
  unfold pairResidual at root
  rw [h, zero_mul, zero_mul, zero_sub, neg_eq_zero] at root
  exact (mul_ne_zero (mul_pos cp (sq_pos_of_pos inside.1)).ne' cast) root

/-- Each physical contact chooses a nonconstant rational event polynomial. Sorting
the index choices for floor pairs and triples preserves the candidate budget. -/
theorem Contact.event_root {t : Transcript n} {a z : ℝ}
    (edits : Function.Injective (fun i => (t.reading i).change))
    (inside : z ∈ Ioo 0 1) (dom : Domain a z) (contact : Contact t a z) : EventRoot t z := by
  cases contact with
  | capPair i j ij cap root =>
    obtain ⟨dp, _⟩ := pair_difference_ne inside edits ij root
    let r := t.reading i
    let s := t.reading j
    let P := capPairColumn t.scale.value r.change s.change (r.lower-s.upper)
    have eq (w : ℝ) : value w P = pairResidual t.scale (1-w) w r s := by
      simp only [P, capPairColumn, quadratic_value, pairResidual, heat, denominator]
      push_cast
      ring
    have atRoot : value z P = 0 := (eq z).trans (by rwa [show 1-z = a by linarith only [cap]])
    refine ⟨P, .capPair i j ij, nonconstant atRoot ?_, atRoot⟩
    have xr : -1 < (r.change : ℝ) := by exact_mod_cast r.positiveReplacement
    have xs : -1 < (s.change : ℝ) := by exact_mod_cast s.positiveReplacement
    rw [eq]
    simpa only [pairResidual, denominator, heat, zero_pow (by decide : 2 ≠ 0), mul_zero,
      zero_mul, sub_zero, one_mul] using
      (mul_ne_zero (mul_ne_zero dp (show 1+(r.change : ℝ) ≠ 0 by linarith only [xr]))
        (show 1+(s.change : ℝ) ≠ 0 by linarith only [xs]))
  | capFloor i cap root =>
    let r := t.reading i
    let P := capFloorColumn t.scale.value r.change r.upper
    have identity (w : ℝ) : (1-w)*value w P = floorResidual t.scale (1-w) w r := by
      simp only [P, capFloorColumn, quadratic_value, floorResidual, denominator, heat]
      push_cast
      ring
    have atRoot : value z P = 0 := by
      apply (mul_eq_zero.mp _).resolve_left (sub_pos.mpr inside.2).ne'
      rw [identity, show 1-z = a by linarith only [cap]]
      exact root
    refine ⟨P, .capFloor i, nonconstant atRoot ?_, atRoot⟩
    rw [←floorQuad_eval, floor_eq_power t.scale dom] at root
    have pinned := sub_eq_zero.mp ((mul_eq_zero.mp root).resolve_right
      (mul_pos dom.positiveCompliance (denominator_pos dom _)).ne')
    have pos := pinned ▸ power_floor_pos t.scale dom inside r
    have xr : -1 < (r.change : ℝ) := by exact_mod_cast r.positiveReplacement
    have nz : -(r.upper : ℝ)*(1+(r.change : ℝ)) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr pos.ne') (show 1+(r.change : ℝ) ≠ 0 by linarith only [xr])
    simpa [P, capFloorColumn, quadratic_value] using nz
  | tangent i j ij root slope =>
    obtain ⟨dp, dx⟩ := pair_difference_ne inside edits ij root
    let r := t.reading i
    let s := t.reading j
    let P := tangentColumn t.scale.value r.change s.change (r.lower-s.upper)
    let Q := pairQuad t.scale.value r.change s.change ((r.lower : ℝ)-s.upper) z
    have zero : Q.eval a = 0 := (pairQuad_eval ..).trans root
    have guard : (r.lower-s.upper)*r.change*s.change ≠ 0 := by
      intro e
      have h : Q.a = 0 := by
        change ((r.lower : ℝ) - s.upper) * r.change * s.change = 0
        exact_mod_cast e
      have deriv : 0*(a^2)+(2*Q.a)*a+Q.b = 0 := slope
      rw [h, mul_zero, zero_mul, zero_mul, zero_add, zero_add] at deriv
      have y := (mul_eq_zero.mp deriv).resolve_left dp
      have xy : (r.change : ℝ)*(s.change : ℝ) = 0 := by
        apply (mul_eq_zero.mp _).resolve_left dp
        simpa only [Q, pairQuad, mul_assoc] using h
      change (r.change : ℝ) + s.change = 0 at y
      change (r.change : ℝ) - s.change ≠ 0 at dx
      rcases mul_eq_zero.mp xy with hx | hy
      · exact dx (by linarith only [hx, y])
      · exact dx (by linarith only [hy, y])
    have identity : value z P = (Q.deriv.eval a)^2-4*Q.a*Q.eval a := by
      simp only [P, tangentColumn, quadratic_value, Q, pairQuad, Quad.deriv, Quad.eval]
      push_cast
      ring
    have atRoot : value z P = 0 := by rw [identity, zero, show Q.deriv.eval a = 0 from slope]; ring
    refine ⟨P, .tangent i j ij guard, nonconstant atRoot ?_, atRoot⟩
    simp only [P, tangentColumn, quadratic_value, Rat.cast_mul, Rat.cast_pow, Rat.cast_sub,
      zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
    exact mul_ne_zero (pow_ne_zero 2 dp) (pow_ne_zero 2 dx)
  | atFloor i j ij p q pi pj hi hj =>
    rcases lt_or_gt_of_ne ij with less | greater
    · exact floor_event dom inside edits i j less p q pi pj hi hj
    · exact floor_event dom inside edits j i greater q p pj pi hj hi
  | triple i j k ij ik jk p q r pi pj pk b hi hj hk =>
    rcases lt_or_gt_of_ne ij with h | h
    · rcases lt_or_gt_of_ne jk with g | g
      · exact triple_event dom inside edits i j k h g p q r pi pj pk b hi hj hk
      · rcases lt_or_gt_of_ne ik with m | m
        · exact triple_event dom inside edits i k j m g p r q pi pk pj b hi hk hj
        · exact triple_event dom inside edits k i j m h r p q pk pi pj b hk hi hj
    · rcases lt_or_gt_of_ne ik with g | g
      · exact triple_event dom inside edits j i k h g q p r pj pi pk b hj hi hk
      · rcases lt_or_gt_of_ne jk with m | m
        · exact triple_event dom inside edits j k i m g q r p pj pk pi b hj hk hi
        · exact triple_event dom inside edits k j i m h r q p pk pj pi b hk hj hi

/-- Necessity of a nonconstant event at each interior frontier, with the emitted
polynomial and its degree bound visible in the conclusion. -/
theorem frontier_event {t : Transcript n} (edits : Function.Injective (fun i => (t.reading i).change))
    {z : ℝ} (inside : z ∈ Ioo 0 1) (boundary : z ∈ frontier (drops t)) :
    ∃ P, Emitted t P ∧ 0 < P.natDegree ∧ P.natDegree ≤ 2 ∧ value z P = 0 := by
  obtain ⟨a, dom, weak, critical⟩ := frontier_has_critical (physicalPresentation t) inside boundary
  obtain ⟨P, emitted, pos, root⟩ :=
    (classify_critical weak inside critical).event_root edits inside dom
  exact ⟨P, emitted, pos, emitted.degree_le, root⟩

/-- The concrete unpruned event family transports tagged physical feasibility
through each connected component of the interior after its roots are removed. -/
theorem event_sector {t : Transcript n} (edits : Function.Injective (fun i => (t.reading i).change))
    {S : Set ℝ} (connected : IsPreconnected S) (inside : S ⊆ Ioo 0 1)
    (free : ∀ z ∈ S, ¬ EventRoot t z) {v w : ℝ} (hv : v ∈ S) (hw : w ∈ S) :
    (∃ a b, Domain a v ∧ t.Fits a v b) ↔ ∃ a b, Domain a w ∧ t.Fits a w b := by
  rw [← mem_drops_iff, ← mem_drops_iff]
  apply sector_constancy (physicalPresentation t) connected inside _ hv hw
  intro z hz a weak critical
  have h := inside hz
  exact free z hz ((classify_critical weak h critical).event_root edits h (weak.domain h))

/-- The retained heat query has its own explicit threshold column. -/
def AvoidsThreshold (query : Query) (scale : HeatScale) (z : ℝ) : Prop :=
  match query with
  | .commonFit => True
  | .atMost limit | .above limit => heat scale z ≠ (limit.watts : ℝ)

private theorem threshold_constant {S : Set ℝ} (connected : IsPreconnected S)
    (query : Query) (scale : HeatScale) (free : ∀ z ∈ S, AvoidsThreshold query scale z)
    {v w : ℝ} (hv : v ∈ S) (hw : w ∈ S) :
    query.allows (heat scale v) ↔ query.allows (heat scale w) := by
  have cut (l : ℝ) (miss : ∀ z ∈ S, heat scale z ≠ l) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S)
      (left : heat scale x ≤ l) : heat scale y ≤ l := by
    by_contra! above
    have cont : Continuous (heat scale) := by unfold heat; fun_prop
    obtain ⟨u, hu, root⟩ := connected.intermediate_value hx hy cont.continuousOn ⟨left, above.le⟩
    exact miss u hu root
  cases query with
  | commonFit => rfl
  | atMost limit => exact ⟨cut limit.watts free hv hw, cut limit.watts free hw hv⟩
  | above limit =>
    change _ < _ ↔ _ < _
    simp only [← not_le]
    exact not_congr ⟨cut limit.watts free hv hw, cut limit.watts free hw hv⟩

/-- The event theorem for the original baseline, independent endpoint tags and
each heat query. The section at a removed event has its own truth value. -/
theorem query_event_sector {t : Transcript n} (query : Query)
    (edits : Function.Injective (fun i => (t.reading i).change))
    {S : Set ℝ} (connected : IsPreconnected S) (inside : S ⊆ Ioo 0 1)
    (free : ∀ z ∈ S, ¬ EventRoot t z) (threshold : ∀ z ∈ S, AvoidsThreshold query t.scale z)
    {v w : ℝ} (hv : v ∈ S) (hw : w ∈ S) :
    (∃ a b, Domain a v ∧ t.Fits a v b ∧ query.allows (heat t.scale v)) ↔
      ∃ a b, Domain a w ∧ t.Fits a w b ∧ query.allows (heat t.scale w) := by
  have fits := event_sector edits connected inside free hv hw
  have side := threshold_constant connected query t.scale threshold hv hw
  constructor
  · rintro ⟨a, b, domain, data, ok⟩
    obtain ⟨a', b', domain', data'⟩ := fits.mp ⟨a, b, domain, data⟩
    exact ⟨a', b', domain', data', side.mp ok⟩
  · rintro ⟨a, b, domain, data, ok⟩
    obtain ⟨a', b', domain', data'⟩ := fits.mpr ⟨a, b, domain, data⟩
    exact ⟨a', b', domain', data', side.mpr ok⟩

end
end Max.BranchHeatWeakEvents

/-- info: 'Max.BranchHeatWeakEvents.frontier_event' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatWeakEvents.frontier_event

/-- info: 'Max.BranchHeatWeakEvents.query_event_sector' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatWeakEvents.query_event_sector
