import Navier.FirstGateTransferSource.AffineFlow
import Mathlib.Topology.Piecewise
import Mathlib.Topology.Order.DenselyOrdered

/-! Exact physical-time passages through affine panels with one shared face flux per panel. -/

namespace Navier.StationaryFaceLimits

open Filter Set
open scoped Topology
open FirstGateTransferSource (AffineFlow)

noncomputable section

inductive Label where
  | deadline | hit | low | high
  deriving DecidableEq, Fintype

/-- The finish wins a clock tie. With ordered gate bounds, either endpoint
is a hit when the finish meets the deadline. -/
def classify (deadline lower upper time lateral : ℝ) : Label :=
  if deadline < time then .deadline
  else if lateral < lower then .low
  else if upper < lateral then .high else .hit

theorem classify_deadline {deadline lower upper time lateral : ℝ} (h : deadline < time) :
    classify deadline lower upper time lateral = .deadline := by simp [classify, h]

theorem classify_hit {deadline lower upper time lateral : ℝ} (clock : time ≤ deadline)
    (lo : lower ≤ lateral) (hi : lateral ≤ upper) :
    classify deadline lower upper time lateral = .hit := by
  simp [classify, not_lt.mpr clock, not_lt.mpr lo, not_lt.mpr hi]

theorem classify_low {deadline lower upper time lateral : ℝ} (clock : time ≤ deadline)
    (lo : lateral < lower) :
    classify deadline lower upper time lateral = .low := by
  simp [classify, not_lt.mpr clock, lo]

theorem classify_high {deadline lower upper time lateral : ℝ} (clock : time ≤ deadline)
    (ordered : lower ≤ upper) (hi : upper < lateral) :
    classify deadline lower upper time lateral = .high := by
  simp [classify, not_lt.mpr clock, not_lt.mpr (ordered.trans hi.le), hi]

inductive Side where
  | below | above
  deriving DecidableEq, Fintype

def Side.flip : Side → Side
  | .below => .above
  | .above => .below

def Side.positive : Side → Bool
  | .below => false
  | .above => true

def Side.orient (side : Side) (z : ℝ) : ℝ := AffineFlow.directed side.positive z

@[simp] theorem Side.orient_above (z : ℝ) : Side.above.orient z = z := rfl
@[simp] theorem Side.orient_below (z : ℝ) : Side.below.orient z = -z := rfl

theorem Side.eq_of_closed_sign {a b : Side} {z : ℝ} (nonzero : z ≠ 0)
    (ha : 0 ≤ a.orient z) (hb : 0 ≤ b.orient z) : a = b := by
  cases a <;> cases b <;> simp_all
  · exact nonzero (ha.antisymm hb)
  · exact nonzero (hb.antisymm ha)

abbrev State := ℝ × ℝ × ℝ

abbrev State.x (a : State) : ℝ := a.1
abbrev State.y (a : State) : ℝ := a.2.1
abbrev State.z (a : State) : ℝ := a.2.2

/-- The normal intercept is shared by the two sides by construction. -/
structure Panel where
  left : ℝ
  right : ℝ
  axial : Side → AffineFlow
  lateral : Side → AffineFlow
  flux : ℝ
  normalSlope : Side → ℝ

def Panel.normal (p : Panel) (side : Side) : AffineFlow := ⟨p.flux, p.normalSlope side⟩

structure Arc where
  panel : Panel
  side : Side
  start : State
  duration : ℝ

def Arc.stateAt (a : Arc) (t : ℝ) : State :=
  ((a.panel.axial a.side).evolve a.start.x t,
    (a.panel.lateral a.side).evolve a.start.y t,
    (a.panel.normal a.side).evolve a.start.z t)

def Arc.finish (a : Arc) : State := a.stateAt a.duration

@[simp] theorem Arc.stateAt_zero (a : Arc) : a.stateAt 0 = a.start := by
  simp [Arc.stateAt]

theorem Arc.continuous_stateAt (a : Arc) : Continuous a.stateAt :=
  ((a.panel.axial a.side).continuous_evolve a.start.x).prodMk
    (((a.panel.lateral a.side).continuous_evolve a.start.y).prodMk
      ((a.panel.normal a.side).continuous_evolve a.start.z))

/-- Endpoint tests certify a live side throughout the open segment. At least one normal
endpoint is strict, which excludes face residence. -/
structure Arc.Valid (a : Arc) : Prop where
  duration_pos : 0 < a.duration
  left_le : a.panel.left ≤ a.start.x
  right_le : a.finish.x ≤ a.panel.right
  axial_pos : 0 < (a.panel.axial a.side).rate a.start.x
  start_side : 0 ≤ a.side.orient a.start.z
  end_side : 0 ≤ a.side.orient a.finish.z
  off_face : a.start.z ≠ 0 ∨ a.finish.z ≠ 0

theorem Arc.Valid.axial_increasing {a : Arc} (valid : a.Valid) :
    StrictMono (fun t => (a.stateAt t).x) := by
  apply strictMono_of_hasDerivAt_pos ((a.panel.axial a.side).hasDerivAt_evolve a.start.x)
  intro t
  exact mul_pos valid.axial_pos (Real.exp_pos _)

theorem Arc.Valid.axial_inside {a : Arc} (valid : a.Valid) {t : ℝ}
    (interior : t ∈ Ioo 0 a.duration) : (a.stateAt t).x ∈ Ioo a.panel.left a.panel.right := by
  have before : (a.stateAt 0).x < (a.stateAt t).x := valid.axial_increasing interior.1
  have after : (a.stateAt t).x < a.finish.x := valid.axial_increasing interior.2
  rw [a.stateAt_zero] at before
  exact ⟨valid.left_le.trans_lt before, after.trans_le valid.right_le⟩

theorem Arc.Valid.normal_inside {a : Arc} (valid : a.Valid) {t : ℝ}
    (interior : t ∈ Ioo 0 a.duration) : 0 < a.side.orient (a.stateAt t).z := by
  let n := a.panel.normal a.side
  let err := n.error a.start.z 0 a.side.positive
  have hstart : 0 ≤ err 0 := by simpa [err, AffineFlow.error, Side.orient] using valid.start_side
  have hfinish : 0 ≤ err a.duration := by
    simpa [err, AffineFlow.error, Side.orient, Arc.finish, Arc.stateAt] using valid.end_side
  change 0 < a.side.orient (n.evolve a.start.z t)
  rw [show a.side.orient (n.evolve a.start.z t) = err t by
    simp [err, AffineFlow.error, Side.orient]]
  rcases lt_trichotomy (a.side.orient (n.rate a.start.z)) 0 with decreasing | zero | increasing
  · exact hfinish.trans_lt (strictAnti_of_hasDerivAt_neg
      (n.hasDerivAt_error a.start.z 0 a.side.positive)
      (fun u => mul_neg_of_neg_of_pos decreasing (Real.exp_pos (n.slope * u))) interior.2)
  · have stationary : n.rate a.start.z = 0 :=
      (AffineFlow.directed_eq_zero_iff _ _).1 zero
    have constant (u : ℝ) : n.evolve a.start.z u = a.start.z := by
      by_cases slope : n.slope = 0 <;> simp [AffineFlow.evolve, slope, stationary]
    have nonzero : a.start.z ≠ 0 := by
      have same : a.finish.z = a.start.z := constant a.duration
      rcases valid.off_face with h | h
      · exact h
      · rwa [same] at h
    have hp : 0 < a.side.orient a.start.z :=
      lt_of_le_of_ne valid.start_side (fun eq =>
        nonzero ((AffineFlow.directed_eq_zero_iff _ _).1 eq.symm))
    simpa [err, AffineFlow.error, constant, Side.orient] using hp
  · exact hstart.trans_lt ((AffineFlow.strictMono_error_of_rate_pos increasing : StrictMono err)
      interior.1)

/-- Concatenate paths in physical time. The suffix's clock starts at `h`. -/
def joinPath (h : ℝ) (left right : ℝ → State) : ℝ → State :=
  (Iic h).piecewise left (fun t => right (t - h))

def joinCuts (h : ℝ) (left right : Set ℝ) : Set ℝ :=
  {h} ∪ (left ∪ (fun t => t + h) '' right)

/-- The exact path of a baseline passage in one panel. Its axial entrance has
`z ≠ 0`. An interior cut is permitted at the normal crossing, where the shared
flux determines the outgoing side. The exit may have `z = 0` on the preceding
live side. A following passage requires its own off-face entrance. -/
inductive Panel.Passage (p : Panel) : State → ℝ → State → (ℝ → State) → Set ℝ → Prop
  | stay {a : State} {side : Side} {h : ℝ}
      (entry : a.x = p.left) (off : a.z ≠ 0)
      (valid : (Arc.mk p side a h).Valid) (exit : (Arc.mk p side a h).finish.x = p.right) :
      p.Passage a h (Arc.mk p side a h).finish (Arc.mk p side a h).stateAt ∅
  | cross {a : State} {side : Side} {h k : ℝ}
      (entry : a.x = p.left) (off : a.z ≠ 0)
      (first : (Arc.mk p side a h).Valid) (face : (Arc.mk p side a h).finish.z = 0)
      (direction : 0 < side.flip.orient p.flux)
      (last : (Arc.mk p side.flip (Arc.mk p side a h).finish k).Valid)
      (exit : (Arc.mk p side.flip (Arc.mk p side a h).finish k).finish.x = p.right) :
      p.Passage a (h + k) (Arc.mk p side.flip (Arc.mk p side a h).finish k).finish
        (joinPath h (Arc.mk p side a h).stateAt
          (Arc.mk p side.flip (Arc.mk p side a h).finish k).stateAt) {h}

/-- The endpoint and elapsed time of a checked passage with `z ≠ 0` at entry. -/
def Panel.Pass (p : Panel) (a : State) (T : ℝ) (b : State) : Prop :=
  ∃ path cuts, p.Passage a T b path cuts

namespace Panel.Pass

theorem stay {p : Panel} {a : State} {side : Side} {h : ℝ}
    (entry : a.x = p.left) (off : a.z ≠ 0)
    (valid : (Arc.mk p side a h).Valid) (exit : (Arc.mk p side a h).finish.x = p.right) :
    p.Pass a h (Arc.mk p side a h).finish :=
  ⟨_, _, .stay entry off valid exit⟩

theorem cross {p : Panel} {a : State} {side : Side} {h k : ℝ}
    (entry : a.x = p.left) (off : a.z ≠ 0)
    (first : (Arc.mk p side a h).Valid) (face : (Arc.mk p side a h).finish.z = 0)
    (direction : 0 < side.flip.orient p.flux)
    (last : (Arc.mk p side.flip (Arc.mk p side a h).finish k).Valid)
    (exit : (Arc.mk p side.flip (Arc.mk p side a h).finish k).finish.x = p.right) :
    p.Pass a (h + k) (Arc.mk p side.flip (Arc.mk p side a h).finish k).finish :=
  ⟨_, _, .cross entry off first face direction last exit⟩

end Panel.Pass

theorem Panel.Passage.boundaries {p : Panel} {a b : State} {T : ℝ} {path : ℝ → State}
    {cuts : Set ℝ} (pass : p.Passage a T b path cuts) : a.x = p.left ∧ b.x = p.right := by
  cases pass with
  | stay entry _ _ exit => exact ⟨entry, exit⟩
  | cross entry _ _ _ _ _ exit => exact ⟨entry, exit⟩

theorem Panel.Passage.entry_off_face {p : Panel} {a b : State} {T : ℝ} {path : ℝ → State}
    {cuts : Set ℝ} (pass : p.Passage a T b path cuts) : a.z ≠ 0 := by
  cases pass with
  | stay _ off _ _ => exact off
  | cross _ off _ _ _ _ _ => exact off

theorem Panel.Passage.duration_pos {p : Panel} {a b : State} {T : ℝ} {path : ℝ → State}
    {cuts : Set ℝ} (pass : p.Passage a T b path cuts) : 0 < T := by
  cases pass with
  | stay _ _ valid _ => exact valid.duration_pos
  | cross _ _ first _ _ last _ => exact add_pos first.duration_pos last.duration_pos

/-- Each list position has one complete passage. The head occupies `[0, h]`,
and the suffix takes the head's exit state as its launch at time `h`. The cuts
are exactly the panel junctions and the witnessed normal crossings. -/
inductive Travel.Schedule : List Panel → State → ℝ → State → (ℝ → State) → Set ℝ → Prop
  | nil (a : State) : Schedule [] a 0 a (fun _ => a) ∅
  | single {p : Panel} {a b : State} {h : ℝ} {path : ℝ → State} {cuts : Set ℝ}
      (pass : p.Passage a h b path cuts) : Schedule [p] a h b path cuts
  | cons {p q : Panel} {ps : List Panel} {a b c : State} {h k : ℝ}
      {left right : ℝ → State} {leftCuts rightCuts : Set ℝ}
      (head : p.Passage a h b left leftCuts) (tail : Schedule (q :: ps) b k c right rightCuts) :
      Schedule (p :: q :: ps) a (h + k) c (joinPath h left right) (joinCuts h leftCuts rightCuts)

/-- The endpoint and elapsed time of an ordered passage schedule. In a nonempty
schedule the launch and each internal seam are off the normal face. -/
def Travel (panels : List Panel) (a : State) (T : ℝ) (b : State) : Prop :=
  ∃ path cuts, Travel.Schedule panels a T b path cuts

/-- The empty prefix is the identity for schedule composition. -/
theorem Travel.nil (a : State) : Travel [] a 0 a := ⟨_, _, .nil a⟩

theorem Travel.single {p : Panel} {a b : State} {h : ℝ} (pass : p.Pass a h b) :
    Travel [p] a h b := by
  obtain ⟨_, _, pass⟩ := pass
  exact ⟨_, _, .single pass⟩

theorem Travel.cons {p : Panel} {ps : List Panel} {a b c : State} {h k : ℝ}
    (head : p.Pass a h b) (tail : Travel ps b k c) : Travel (p :: ps) a (h + k) c := by
  obtain ⟨_, _, head⟩ := head
  obtain ⟨_, _, tail⟩ := tail
  cases ps with
  | nil =>
    cases tail
    simpa only [add_zero] using (show Travel [p] a h b from ⟨_, _, .single head⟩)
  | cons q qs => exact ⟨_, _, .cons head tail⟩

theorem Travel.two_panel_seam {p q : Panel} {a b : State} {T : ℝ}
    (run : Travel [p, q] a T b) : p.right = q.left := by
  obtain ⟨_, _, schedule⟩ := run
  cases schedule with
  | cons head tail =>
    cases tail with
    | single last => exact head.boundaries.2.symm.trans last.boundaries.1

/-- Analytic facts derived from the scheduled path and cuts. -/
private structure PathLaws (panels : List Panel) (a : State) (T : ℝ) (b : State)
    (path : ℝ → State) (cuts : Set ℝ) : Prop where
  continuous : Continuous path
  initial : path 0 = a
  terminal : path T = b
  time_nonneg : 0 ≤ T
  axial_increasing : StrictMonoOn (fun t => (path t).x) (Icc 0 T)
  finite_cuts : cuts.Finite
  ode : ∀ t ∈ Ioo 0 T, t ∉ cuts → ∃ p ∈ panels, ∃ side : Side,
    (path t).x ∈ Ioo p.left p.right ∧ 0 < side.orient (path t).z ∧
    HasDerivAt (fun s => (path s).x) ((p.axial side).rate (path t).x) t ∧
    HasDerivAt (fun s => (path s).y) ((p.lateral side).rate (path t).y) t ∧
    HasDerivAt (fun s => (path s).z) ((p.normal side).rate (path t).z) t

private theorem PathLaws.earlier_x {ps : List Panel} {a b : State} {T : ℝ}
    {path : ℝ → State} {cuts : Set ℝ} (laws : PathLaws ps a T b path cuts)
    {t : ℝ} (earlier : t ∈ Ico 0 T) : (path t).x < b.x := by
  calc
    (path t).x < (path T).x := laws.axial_increasing ⟨earlier.1, earlier.2.le⟩
      ⟨laws.time_nonneg, le_rfl⟩ earlier.2
    _ = b.x := congrArg State.x laws.terminal

private theorem PathLaws.restrictPanels {ps qs : List Panel} {a b : State} {T : ℝ}
    {path : ℝ → State} {cuts : Set ℝ} (laws : PathLaws ps a T b path cuts)
    (panels : ∀ p ∈ ps, p ∈ qs) : PathLaws qs a T b path cuts where
  continuous := laws.continuous
  initial := laws.initial
  terminal := laws.terminal
  time_nonneg := laws.time_nonneg
  axial_increasing := laws.axial_increasing
  finite_cuts := laws.finite_cuts
  ode t ht outside := by
    obtain ⟨p, hp, h⟩ := laws.ode t ht outside
    exact ⟨p, panels p hp, h⟩

private theorem PathLaws.empty (a : State) : PathLaws [] a 0 a (fun _ => a) ∅ where
  continuous := continuous_const
  initial := rfl
  terminal := rfl
  time_nonneg := le_rfl
  axial_increasing _ ht _ hu before := (before.not_ge (hu.2.trans ht.1)).elim
  finite_cuts := finite_empty
  ode _ ht _ := (ht.2.not_ge ht.1.le).elim

private theorem PathLaws.join {ps qs : List Panel} {a b c : State} {h k : ℝ}
    {leftPath rightPath : ℝ → State} {leftCuts rightCuts : Set ℝ}
    (left : PathLaws ps a h b leftPath leftCuts) (right : PathLaws qs b k c rightPath rightCuts) :
    PathLaws (ps ++ qs) a (h + k) c (joinPath h leftPath rightPath)
      (joinCuts h leftCuts rightCuts) := by
  have atLeft {t : ℝ} (ht : t ≤ h) : joinPath h leftPath rightPath t = leftPath t :=
    piecewise_eq_of_mem _ _ _ ht
  have atRight {t : ℝ} (ht : h < t) : joinPath h leftPath rightPath t = rightPath (t - h) :=
    piecewise_eq_of_notMem _ _ _ (not_le.mpr ht)
  have junction : leftPath h = rightPath (h - h) := by
    rw [sub_self, left.terminal, right.initial]
  have atRightClosed {t : ℝ} (ht : h ≤ t) :
      joinPath h leftPath rightPath t = rightPath (t - h) := by
    rcases ht.lt_or_eq with before | rfl
    · exact atRight before
    · exact (atLeft le_rfl).trans junction
  refine {
    continuous := left.continuous.piecewise (fun t ht => ?_)
      (right.continuous.comp (continuous_id.sub continuous_const))
    initial := (atLeft left.time_nonneg).trans left.initial
    terminal := (atRightClosed (le_add_of_nonneg_right right.time_nonneg)).trans ?_
    time_nonneg := add_nonneg left.time_nonneg right.time_nonneg
    axial_increasing := ?_
    finite_cuts := (finite_singleton h).union
      (left.finite_cuts.union (right.finite_cuts.image _))
    ode := ?_ }
  · rw [frontier_Iic, mem_singleton_iff] at ht
    subst t
    exact junction
  · simpa only [add_sub_cancel_left] using right.terminal
  · intro s hs t ht before
    change (joinPath h leftPath rightPath s).x < (joinPath h leftPath rightPath t).x
    by_cases htLeft : t ≤ h
    · rw [atLeft (before.le.trans htLeft), atLeft htLeft]
      exact left.axial_increasing ⟨hs.1, before.le.trans htLeft⟩ ⟨ht.1, htLeft⟩ before
    by_cases hsRight : h ≤ s
    · rw [atRightClosed hsRight, atRight (lt_of_not_ge htLeft)]
      exact right.axial_increasing ⟨sub_nonneg.mpr hsRight, by linarith [hs.2]⟩
        ⟨by linarith, by linarith [ht.2]⟩ (sub_lt_sub_right before h)
    have ha : (leftPath s).x < b.x := left.earlier_x ⟨hs.1, lt_of_not_ge hsRight⟩
    have hb : b.x < (rightPath (t - h)).x := by
      have lt := right.axial_increasing ⟨le_rfl, right.time_nonneg⟩
        (show t - h ∈ Icc (0 : ℝ) k from ⟨by linarith, by linarith [ht.2]⟩)
        (sub_pos.mpr (lt_of_not_ge htLeft))
      simpa [right.initial] using lt
    rw [atLeft (le_of_not_ge hsRight), atRight (lt_of_not_ge htLeft)]
    exact ha.trans hb
  · intro t ht outside
    have notJunction : t ≠ h := fun eq => outside (Or.inl eq)
    rcases lt_or_gt_of_ne notJunction with earlier | later
    · obtain ⟨p, hp, side, hx, hz, dx, dy, dz⟩ := left.ode t ⟨ht.1, earlier⟩
        (fun inside => outside (Or.inr (Or.inl inside)))
      have around : ∀ᶠ u : ℝ in 𝓝 t, u < h := Iio_mem_nhds earlier
      have eq : joinPath h leftPath rightPath =ᶠ[𝓝 t] leftPath :=
        around.mono fun _ q => atLeft q.le
      refine ⟨p, List.mem_append_left _ hp, side, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [atLeft earlier.le] using hx
      · simpa only [atLeft earlier.le] using hz
      · simpa only [atLeft earlier.le] using
          dx.congr_of_eventuallyEq (eq.mono fun _ e => congrArg State.x e)
      · simpa only [atLeft earlier.le] using
          dy.congr_of_eventuallyEq (eq.mono fun _ e => congrArg State.y e)
      · simpa only [atLeft earlier.le] using
          dz.congr_of_eventuallyEq (eq.mono fun _ e => congrArg State.z e)
    · have outsideRight : t - h ∉ rightCuts := fun inside => outside
        (Or.inr (Or.inr ⟨t - h, inside, sub_add_cancel t h⟩))
      obtain ⟨p, hp, side, hx, hz, dx, dy, dz⟩ := right.ode (t - h)
        ⟨sub_pos.mpr later, by linarith [ht.2]⟩ outsideRight
      have around : ∀ᶠ u : ℝ in 𝓝 t, h < u := Ioi_mem_nhds later
      have eq : joinPath h leftPath rightPath =ᶠ[𝓝 t] (fun u => rightPath (u - h)) :=
        around.mono fun _ q => atRight q
      have shift := (hasDerivAt_id t).sub_const h
      refine ⟨p, List.mem_append_right _ hp, side, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [atRight later] using hx
      · simpa only [atRight later] using hz
      · simpa only [atRight later, mul_one] using
          (dx.comp t shift).congr_of_eventuallyEq (eq.mono fun _ e => congrArg State.x e)
      · simpa only [atRight later, mul_one] using
          (dy.comp t shift).congr_of_eventuallyEq (eq.mono fun _ e => congrArg State.y e)
      · simpa only [atRight later, mul_one] using
          (dz.comp t shift).congr_of_eventuallyEq (eq.mono fun _ e => congrArg State.z e)

private theorem Arc.Valid.pathLaws {a : Arc} (valid : a.Valid) :
    PathLaws [a.panel] a.start a.duration a.finish a.stateAt ∅ where
  continuous := a.continuous_stateAt
  initial := a.stateAt_zero
  terminal := rfl
  time_nonneg := valid.duration_pos.le
  axial_increasing := valid.axial_increasing.strictMonoOn _
  finite_cuts := finite_empty
  ode t ht _ := ⟨a.panel, List.mem_singleton_self _, a.side,
    valid.axial_inside ht, valid.normal_inside ht,
    (a.panel.axial a.side).hasDerivAt_evolve_rate a.start.x t,
    (a.panel.lateral a.side).hasDerivAt_evolve_rate a.start.y t,
    (a.panel.normal a.side).hasDerivAt_evolve_rate a.start.z t⟩

private theorem Panel.Passage.pathLaws {p : Panel} {a b : State} {T : ℝ} {path : ℝ → State}
    {cuts : Set ℝ} (pass : p.Passage a T b path cuts) : PathLaws [p] a T b path cuts := by
  cases pass with
  | stay _ _ valid _ => exact valid.pathLaws
  | cross _ _ first _ _ last _ =>
    have laws := (first.pathLaws.join last.pathLaws).restrictPanels
      (show ∀ q ∈ [p] ++ [p], q ∈ [p] from by simp)
    simpa only [joinCuts, image_empty, union_empty] using laws

private theorem Travel.Schedule.pathLaws {ps : List Panel} {a b : State} {T : ℝ}
    {path : ℝ → State} {cuts : Set ℝ} (schedule : Travel.Schedule ps a T b path cuts) :
    PathLaws ps a T b path cuts := by
  induction schedule with
  | nil a => exact PathLaws.empty a
  | single passage => exact passage.pathLaws
  | cons head _ ih => exact head.pathLaws.join ih

/-- A complete fixed-field trajectory with its ordered passage schedule. Both the
physical path and every cut are determined by the witnessed passages. -/
structure Trajectory (panels : List Panel) (a : State) (T : ℝ) (b : State) where
  path : ℝ → State
  cuts : Set ℝ
  schedule : Travel.Schedule panels a T b path cuts

namespace Trajectory

variable {ps : List Panel} {a b : State} {T : ℝ} (trajectory : Trajectory ps a T b)

theorem travel (trajectory : Trajectory ps a T b) : Travel ps a T b :=
  ⟨_, _, trajectory.schedule⟩

theorem continuous : Continuous trajectory.path := trajectory.schedule.pathLaws.continuous

theorem initial : trajectory.path 0 = a := trajectory.schedule.pathLaws.initial

theorem terminal : trajectory.path T = b := trajectory.schedule.pathLaws.terminal

theorem time_nonneg (trajectory : Trajectory ps a T b) : 0 ≤ T :=
  trajectory.schedule.pathLaws.time_nonneg

theorem axial_increasing : StrictMonoOn (fun t => (trajectory.path t).x) (Icc 0 T) :=
  trajectory.schedule.pathLaws.axial_increasing

theorem finite_cuts : trajectory.cuts.Finite := trajectory.schedule.pathLaws.finite_cuts

/-- The scheduled passage supplies the active panel and side at every interior time away from cuts. -/
theorem ode : ∀ t ∈ Ioo 0 T, t ∉ trajectory.cuts → ∃ p ∈ ps, ∃ side : Side,
    (trajectory.path t).x ∈ Ioo p.left p.right ∧ 0 < side.orient (trajectory.path t).z ∧
    HasDerivAt (fun s => (trajectory.path s).x) ((p.axial side).rate (trajectory.path t).x) t ∧
    HasDerivAt (fun s => (trajectory.path s).y) ((p.lateral side).rate (trajectory.path t).y) t ∧
    HasDerivAt (fun s => (trajectory.path s).z) ((p.normal side).rate (trajectory.path t).z) t :=
  trajectory.schedule.pathLaws.ode

theorem earlier_x {t : ℝ} (earlier : t ∈ Ico 0 T) : (trajectory.path t).x < b.x :=
  trajectory.schedule.pathLaws.earlier_x earlier

def reindex {a' b' : State} {T' : ℝ} (initial : a = a') (time : T = T') (terminal : b = b') :
    Trajectory ps a' T' b' := initial ▸ time ▸ terminal ▸ trajectory

@[simp] theorem reindex_path {a' b' : State} {T' : ℝ}
    (initial : a = a') (time : T = T') (terminal : b = b') :
    (trajectory.reindex initial time terminal).path = trajectory.path := by
  cases initial
  cases time
  cases terminal
  rfl

end Trajectory

theorem Panel.Pass.realized {p : Panel} {a b : State} {T : ℝ} (pass : p.Pass a T b) :
    Nonempty (Trajectory [p] a T b) := by
  obtain ⟨path, cuts, passage⟩ := pass
  exact ⟨⟨path, cuts, .single passage⟩⟩

theorem Travel.realized {ps : List Panel} {a b : State} {T : ℝ} (travel : Travel ps a T b) :
    Nonempty (Trajectory ps a T b) := by
  obtain ⟨path, cuts, schedule⟩ := travel
  exact ⟨⟨path, cuts, schedule⟩⟩

/-- A nonempty schedule starts off the normal face and takes positive physical time. -/
theorem Travel.live {ps : List Panel} {a b : State} {T : ℝ}
    (travel : Travel ps a T b) (nonempty : ps ≠ []) : 0 < T ∧ a.z ≠ 0 := by
  obtain ⟨_, _, schedule⟩ := travel
  cases schedule with
  | nil => exact (nonempty rfl).elim
  | single pass => exact ⟨pass.duration_pos, pass.entry_off_face⟩
  | cons head tail =>
    exact ⟨add_pos_of_pos_of_nonneg head.duration_pos tail.pathLaws.time_nonneg, head.entry_off_face⟩

/-- The lower-level label of a complete finite-time schedule for the given
panels, launch and finish plane, with a positive deadline and ordered gate.
The launch is at the first left boundary, each exit joins the next entrance,
and the finish plane is the last right boundary. Panel entrances are off the
normal face. A terminal endpoint on the face is
scored from the preceding live passage. For a physical baseline claim, supply
whole-path strip clearance, the prescribed axial speed floor, and sidewise
axial matching at internal boundaries separately. -/
def Reaches (panels : List Panel) (a : State) (X deadline lower upper : ℝ) (l : Label) : Prop :=
  panels ≠ [] ∧ (0 < deadline ∧ lower ≤ upper) ∧
    ∃ T b, Travel panels a T b ∧ b.x = X ∧ classify deadline lower upper T b.y = l

/-- The scored endpoint is the first axial finish on the witnessed continuous path. -/
theorem Reaches.first_finish {ps : List Panel} {a : State} {X deadline lower upper : ℝ}
    {l : Label} (reaches : Reaches ps a X deadline lower upper l) :
    ∃ T b, ∃ trajectory : Trajectory ps a T b,
      0 < T ∧ a.z ≠ 0 ∧ (trajectory.path T).x = X ∧
        (∀ t ∈ Ico 0 T, (trajectory.path t).x < X) ∧
        classify deadline lower upper T (trajectory.path T).y = l := by
  obtain ⟨nonempty, _, T, b, travel, hb, label⟩ := reaches
  obtain ⟨time, offFace⟩ := travel.live nonempty
  obtain ⟨trajectory⟩ := travel.realized
  refine ⟨T, b, trajectory, time, offFace, ?_, ?_, ?_⟩
  · simpa only [trajectory.terminal] using hb
  · exact fun _ ht => hb ▸ trajectory.earlier_x ht
  · simpa only [trajectory.terminal] using label

end

end Navier.StationaryFaceLimits
