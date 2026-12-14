import Max.Remeshing.MovingPlanarAlgebraicContact
import Max.Remeshing.MovingPlanarContactReplay

/-! An isolated real contact between parallel segments with rational affine motion. -/

namespace Max.MovingPlanar.IsolatedContact

set_option autoImplicit false

def A : Trajectory := ⟨(0, 0), (0, 0)⟩
def B : Trajectory := ⟨(1, 0), (1, 1)⟩
def C (α : ℚ) : Trajectory := ⟨(0, α), (1, α)⟩
def D (α : ℚ) : Trajectory := ⟨(1, α), (2, α + 1)⟩

private theorem A_position (t : ℝ) : A.position t = (0, 0) := by
  simp [A, Trajectory.position, segmentPoint]

private theorem B_position (t : ℝ) : B.position t = (1, t) := by
  simp [B, Trajectory.position, segmentPoint]

private theorem C_position (α : ℚ) (t : ℝ) : (C α).position t = (t, (α : ℝ)) := by
  simp [C, Trajectory.position, segmentPoint]

private theorem D_position (α : ℚ) (t : ℝ) : (D α).position t = (1 + t, α + t) := by
  norm_num [D, Trajectory.position, segmentPoint]

theorem parallel_directions (α : ℚ) (t : ℝ) :
    B.position t - A.position t = (1, t) ∧ (D α).position t - (C α).position t = (1, t) := by
  rw [A_position, B_position, C_position, D_position]
  constructor <;> apply Prod.ext <;> dsimp <;> ring

theorem noncollapse (α : ℚ) (t : ℝ) :
    A.position t ≠ B.position t ∧ (C α).position t ≠ (D α).position t := by
  rw [A_position, B_position, C_position, D_position]
  constructor
  · exact fun h => zero_ne_one (congrArg Prod.fst h)
  · intro h
    have x : t = 1 + t := congrArg Prod.fst h
    linarith

/-- The two pairs of orientation columns are opposites and have the same roots. -/
theorem orientation_polynomials (α : ℚ) :
    orientPoly A B (C α) = ⟨α, 0, -1⟩ ∧ orientPoly A B (D α) = ⟨α, 0, -1⟩ ∧
    orientPoly (C α) (D α) A = ⟨-α, 0, 1⟩ ∧ orientPoly (C α) (D α) B = ⟨-α, 0, 1⟩ := by
  norm_num [orientPoly, Trajectory.velocity, A, B, C, D]

theorem orientations_at_root (α : ℚ) (t : ℝ) (root : t ^ 2 = (α : ℝ)) :
    orientation (A.position t) (B.position t) ((C α).position t) = 0 ∧
    orientation (A.position t) (B.position t) ((D α).position t) = 0 ∧
    orientation ((C α).position t) ((D α).position t) (A.position t) = 0 ∧
    orientation ((C α).position t) ((D α).position t) (B.position t) = 0 := by
  obtain ⟨abc, abd, cda, cdb⟩ := orientation_polynomials α
  simp [← orientPoly_eval, abc, abd, cda, cdb, Quadratic.eval, root]

theorem never_properCross (α : ℚ) (t : ℝ) :
    ¬ProperCross (A.position t) (B.position t) ((C α).position t) ((D α).position t) := by
  intro cross
  have strict := cross.1
  rw [← orientPoly_eval, ← orientPoly_eval, (orientation_polynomials α).1,
    (orientation_polynomials α).2.1] at strict
  exact (mul_self_nonneg _).not_gt strict

/-- All common supporting-line parameters, before imposing segment bounds. -/
theorem contact_parameters (α : ℚ) (t u v : ℝ) :
    segmentPoint (A.position t) (B.position t) u =
      segmentPoint ((C α).position t) ((D α).position t) v ↔
    u = t + v ∧ t ^ 2 = (α : ℝ) := by
  rw [A_position, B_position, C_position, D_position]
  simp only [segmentPoint, sub_zero, add_sub_cancel_right, add_sub_cancel_left, mul_one,
    zero_add, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, by linarith only [h]⟩
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, by linarith only [h]⟩

theorem contact_iff (α : ℚ) (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    Intersect (A.position t) (B.position t) ((C α).position t) ((D α).position t) ↔
      t ^ 2 = (α : ℝ) := by
  constructor
  · rintro ⟨p, ⟨u, _, _, hu⟩, ⟨v, _, _, hv⟩⟩
    exact ((contact_parameters α t u v).mp (hu.trans hv.symm)).2
  · intro root
    exact ⟨_, ⟨t, lo, hi, (contact_parameters α t t 0).mpr ⟨(add_zero t).symm, root⟩⟩,
      ⟨0, le_rfl, zero_le_one, rfl⟩⟩

/-- The exact interval on the second open segment that lies on the first open segment. -/
theorem open_overlap_iff (α : ℚ) (t v : ℝ) (lo : 0 ≤ t) (root : t ^ 2 = (α : ℝ)) :
    (v ∈ Set.Ioo (0 : ℝ) 1 ∧ ∃ u ∈ Set.Ioo (0 : ℝ) 1,
      segmentPoint (A.position t) (B.position t) u =
        segmentPoint ((C α).position t) ((D α).position t) v) ↔ v ∈ Set.Ioo 0 (1 - t) := by
  constructor
  · rintro ⟨hv, u, hu, eq⟩
    obtain ⟨rfl, _⟩ := (contact_parameters α t u v).mp eq
    exact ⟨hv.1, by linarith only [hu.2]⟩
  · rintro ⟨hl, hr⟩
    exact ⟨⟨hl, by linarith⟩, t + v, ⟨by linarith, by linarith⟩,
      (contact_parameters α t (t + v) v).mpr ⟨rfl, root⟩⟩

/-- At an interior root both weak endpoint tests hold and the open segments overlap. -/
theorem overlap_at_root (α : ℚ) (t : ℝ) (lo : 0 < t) (hi : t < 1) (root : t ^ 2 = (α : ℝ)) :
    EndpointContact (A.position t) (B.position t) ((C α).position t) ∧
    EndpointContact ((C α).position t) ((D α).position t) (B.position t) ∧
    ∃ u ∈ Set.Ioo (0 : ℝ) 1, ∃ v ∈ Set.Ioo (0 : ℝ) 1,
      segmentPoint (A.position t) (B.position t) u =
        segmentPoint ((C α).position t) ((D α).position t) v := by
  constructor
  · apply (onSegment_iff_endpointContact _ _ _).mp
    exact ⟨t, lo.le, hi.le, by simpa using
      (contact_parameters α t t 0).mpr ⟨(add_zero t).symm, root⟩⟩
  constructor
  · apply (onSegment_iff_endpointContact _ _ _).mp
    exact ⟨1 - t, by linarith, by linarith, by simpa using
      ((contact_parameters α t 1 (1 - t)).mpr ⟨by ring, root⟩).symm⟩
  · obtain ⟨hv, u, hu, eq⟩ := (open_overlap_iff α t ((1 - t) / 2) lo.le root).mpr
      ⟨by linarith, by linarith⟩
    exact ⟨u, hu, _, hv, eq⟩

inductive Vertex where
  | a | b | c | d
  deriving DecidableEq

def motion (α : ℚ) : Vertex → Trajectory
  | .a => A
  | .b => B
  | .c => C α
  | .d => D α

def ab : Vertex × Vertex := (.a, .b)
def cd : Vertex × Vertex := (.c, .d)

theorem nonincident : Nonincident ab cd := by decide +kernel

noncomputable def sectionTime (α : ℚ) : ℝ := Real.sqrt (α : ℝ)

theorem sectionTime_sq (α : ℚ) (hα : 0 ≤ α) : sectionTime α ^ 2 = (α : ℝ) :=
  Real.sq_sqrt (by exact_mod_cast hα)

theorem sectionTime_mem (α : ℚ) (hα : 0 < α) (hα' : α < 1) :
    sectionTime α ∈ Set.Ioo (0 : ℝ) 1 := by
  have positive : (0 : ℝ) < α := by exact_mod_cast hα
  have small : (α : ℝ) < 1 := by exact_mod_cast hα'
  exact ⟨Real.sqrt_pos.mpr positive,
    (Real.sqrt_lt positive.le zero_le_one).mpr (by simpa using small)⟩

/-- The only failure of the registered nonincident pair on the closed step. -/
theorem pairGood_iff (α : ℚ) (hα : 0 ≤ α) (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    PairGood (motion α) ab cd t ↔ t ≠ sectionTime α := by
  rw [nonincident.pairGood_iff]
  change (¬Intersect (A.position t) (B.position t) ((C α).position t) ((D α).position t)) ↔ _
  rw [contact_iff α t lo hi]
  apply not_congr
  constructor
  · intro h
    rw [sectionTime, ← h, Real.sqrt_sq lo]
  · rintro rfl
    exact sectionTime_sq α hα

theorem contact_times (α : ℚ) (hα : 0 < α) (hα' : α < 1) :
    {t : ℝ | t ∈ Set.Icc 0 1 ∧
      Intersect (A.position t) (B.position t) ((C α).position t) ((D α).position t)} =
        {sectionTime α} := by
  ext t
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨lo, hi⟩, hit⟩
    rw [sectionTime, ← (contact_iff α t lo hi).mp hit, Real.sqrt_sq lo]
  · rintro rfl
    have bounds := sectionTime_mem α hα hα'
    exact ⟨⟨bounds.1.le, bounds.2.le⟩,
      (contact_iff α _ bounds.1.le bounds.2.le).mpr (sectionTime_sq α hα.le)⟩

/-- Both time sectors, including the endpoints of the step, pass the real pair test. -/
theorem sectors_pass_section_fails (α : ℚ) (hα : 0 < α) (hα' : α < 1) :
    (∀ t ∈ Set.Ico (0 : ℝ) (sectionTime α), PairGood (motion α) ab cd t) ∧
    (∀ t ∈ Set.Ioc (sectionTime α) (1 : ℝ), PairGood (motion α) ab cd t) ∧
    ¬PairGood (motion α) ab cd (sectionTime α) := by
  have bounds := sectionTime_mem α hα hα'
  exact ⟨fun t ht => (pairGood_iff α hα.le t ht.1 (ht.2.trans bounds.2).le).mpr ht.2.ne,
    fun t ht => (pairGood_iff α hα.le t (bounds.1.trans ht.1).le ht.2).mpr ht.1.ne',
    fun h => (pairGood_iff α hα.le _ bounds.1.le bounds.2.le).mp h rfl⟩

/-- The rational replay on these actual trajectories recognizes exactly the rational roots in the step. -/
theorem rational_replay_iff (α q : ℚ) :
    checkNonincidentContactAt (motion α) ab cd q = true ↔ 0 ≤ q ∧ q ≤ 1 ∧ q ^ 2 = α := by
  have geometry := (intersect_rational_iff_closedContact (A.position q) (B.position q)
    ((C α).position q) ((D α).position q)).symm
  simp only [← Trajectory.position_cast] at geometry
  rw [checkNonincidentContactAt, decide_eq_true_eq, and_iff_right nonincident]
  change 0 ≤ q ∧ q ≤ 1 ∧ ClosedContact (A.position q) (B.position q) ((C α).position q)
    ((D α).position q) ↔ _
  rw [geometry]
  constructor
  · rintro ⟨lo, hi, hit⟩
    have root := (contact_iff α q (by exact_mod_cast lo) (by exact_mod_cast hi)).mp hit
    exact ⟨lo, hi, by exact_mod_cast root⟩
  · rintro ⟨lo, hi, root⟩
    exact ⟨lo, hi, (contact_iff α q (by exact_mod_cast lo) (by exact_mod_cast hi)).mpr
      (by exact_mod_cast root)⟩

theorem rational_replay_false (α : ℚ) (nonsquare : ¬IsSquare α) (q : ℚ) :
    checkNonincidentContactAt (motion α) ab cd q = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  exact nonsquare ⟨q, by simpa only [pow_two] using ((rational_replay_iff α q).mp hit).2.2.symm⟩

theorem half_section :
    Irrational (sectionTime (1 / 2)) ∧ 7 / 10 < sectionTime (1 / 2) ∧ sectionTime (1 / 2) < 3 / 4 := by
  have eq : sectionTime (1 / 2) = AlgebraicContact.firstTime := by
    norm_num [sectionTime, AlgebraicContact.firstTime]
  rw [eq]
  exact ⟨AlgebraicContact.firstTime_irrational, AlgebraicContact.firstTime_bracket⟩

/-- Even exhaustive rational sampling passes on a pair with an isolated irrational overlap. -/
theorem rational_replay_counterexample :
    (∀ q : ℚ, checkNonincidentContactAt (motion (1 / 2)) ab cd q = false) ∧
    (∀ q : ℚ, 0 ≤ q → q ≤ 1 → PairGood (motion (1 / 2)) ab cd (q : ℝ)) ∧
    ¬(∀ t : ℝ, 0 ≤ t → t ≤ 1 → PairGood (motion (1 / 2)) ab cd t) := by
  have positive : 0 < (1 / 2 : ℚ) := by norm_num
  have small : (1 / 2 : ℚ) < 1 := by norm_num
  have bounds := sectionTime_mem _ positive small
  exact ⟨rational_replay_false _ (by decide +kernel),
    fun q lo hi => (pairGood_iff _ positive.le q (by exact_mod_cast lo) (by exact_mod_cast hi)).mpr
      (half_section.1.ne_rat q).symm,
    fun good => (sectors_pass_section_fails _ positive small).2.2 (good _ bounds.1.le bounds.2.le)⟩

theorem rational_square_control : checkNonincidentContactAt (motion (1 / 4)) ab cd (1 / 2) = true :=
  (rational_replay_iff _ _).mpr (by norm_num)

end Max.MovingPlanar.IsolatedContact
