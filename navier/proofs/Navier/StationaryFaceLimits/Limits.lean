import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Sequences

/-! Positive-scale chart closure retains the supplied label index. The scale
stabilization theorem uses a local interval condition on each projected scale set. -/

namespace Navier.StationaryFaceLimits

open Filter Set
open scoped Topology

/-- Caller-supplied chart data indexed by word and label. The `positive`
field certifies the scale condition. To interpret chart labels as physical
first-gate labels, callers establish realization of each feasible entry and
match its observation to that schedule. Coverage of all admitted runs is a
further premise for an exact characterization. -/
structure PositiveFamily (Word Label Data : Type*) where
  feasible : Word → Label → Set (ℝ × Data)
  positive : ∀ ⦃w l p⦄, p ∈ feasible w l → 0 < p.1

namespace PositiveFamily

variable {Word Label Data Obs End : Type*}
variable {F : PositiveFamily Word Label Data}

def boundary [TopologicalSpace Data] (F : PositiveFamily Word Label Data)
    (w : Word) (l : Label) : Set Data :=
  {u | (0, u) ∈ closure (F.feasible w l)}

def observed (F : PositiveFamily Word Label Data) (read : Word → Data → Obs)
    (l : Label) : Set (ℝ × Obs) :=
  ⋃ w, (fun p : ℝ × Data => (p.1, read w p.2)) '' F.feasible w l

/-- At scale zero, take the closure of observations from chart entries indexed by `l`. -/
def Attached [TopologicalSpace Obs] (F : PositiveFamily Word Label Data)
    (read : Word → Data → Obs) (a : Obs) (l : Label) : Prop :=
  (0, a) ∈ closure (F.observed read l)

theorem compact_closure_of_carrier [TopologicalSpace Data] [T2Space Data] {w : Word} {l : Label}
    {carrier : Set (ℝ × Data)} (compact : IsCompact carrier) (contained : F.feasible w l ⊆ carrier) :
    IsCompact (closure (F.feasible w l)) :=
  compact.of_isClosed_subset isClosed_closure (closure_minimal contained compact.isClosed)

/-- Turn an attached chart observation into a sequence of realized observations.
Supply a run for every feasible chart entry, with its indexed label and the
observation read from that entry. The label is fixed throughout the sequence. -/
theorem attached_realized_sequence [TopologicalSpace Obs] [FirstCountableTopology Obs]
    {Run : Type*} (read : Word → Data → Obs) (valid : ℝ → Label → Run → Prop)
    (observation : Run → Obs) {a : Obs} {l : Label} (attached : F.Attached read a l)
    (realizes : ∀ w s u, (s, u) ∈ F.feasible w l →
      ∃ r, valid s l r ∧ observation r = read w u) :
    ∃ (scale : ℕ → ℝ) (run : ℕ → Run),
      (∀ n, 0 < scale n ∧ valid (scale n) l (run n)) ∧
      Tendsto (fun n => (scale n, observation (run n))) atTop (𝓝 (0, a)) := by
  rw [Attached, mem_closure_iff_seq_limit] at attached
  obtain ⟨points, entry, limit⟩ := attached
  have witnessed (n : ℕ) : ∃ r, 0 < (points n).1 ∧ valid (points n).1 l r ∧
      observation r = (points n).2 := by
    obtain ⟨w, ⟨s, u⟩, feasible, same⟩ := mem_iUnion.mp (entry n)
    obtain ⟨r, allowed, reads⟩ := realizes w s u feasible
    rw [← same]
    exact ⟨r, F.positive feasible, allowed, reads⟩
  choose run h using witnessed
  refine ⟨fun n => (points n).1, run, fun n => ⟨(h n).1, (h n).2.1⟩, ?_⟩
  have observes : (fun n => ((points n).1, observation (run n))) = points :=
    funext fun n => Prod.ext rfl (h n).2.2
  rw [observes]
  exact limit

private theorem closure_image_of_compact {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [T2Space B] {f : A → B} {s : Set A} (compact : IsCompact (closure s))
    (continuous : ContinuousOn f (closure s)) :
    closure (f '' s) = f '' closure s :=
  (closure_minimal (image_mono subset_closure)
    (compact.image_of_continuousOn continuous).isClosed).antisymm continuous.image_closure

/-- With finite words, compact chart closures and continuous observation maps,
a limiting observation comes from one boundary chart datum under the same
supplied label. The observation can contain input data, a trace, or both. -/
theorem attached_iff [Finite Word] [TopologicalSpace Data] [TopologicalSpace Obs] [T2Space Obs]
    (read : Word → Data → Obs) (l : Label) (a : Obs)
    (compact : ∀ w, IsCompact (closure (F.feasible w l)))
    (continuous : ∀ w, ContinuousOn (fun p : ℝ × Data => read w p.2)
      (closure (F.feasible w l))) :
    F.Attached read a l ↔ ∃ w u, u ∈ F.boundary w l ∧ read w u = a := by
  rw [Attached, observed, (locallyFinite_of_finite _).closure_iUnion]
  simp only [mem_iUnion]
  refine exists_congr fun w => ?_
  rw [closure_image_of_compact (compact w) (continuous_fst.continuousOn.prodMk (continuous w))]
  constructor
  · rintro ⟨⟨s, u⟩, hu, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    exact ⟨u, hu, h⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(0, u), hu, rfl⟩

/-- In first countable data spaces a closure point has one sequence of joint positive-scale
approximations, with the word and label fixed throughout. -/
theorem boundary_iff_sequence [TopologicalSpace Data] [FirstCountableTopology Data]
    {w : Word} {l : Label} {u : Data} :
    u ∈ F.boundary w l ↔
      ∃ p : ℕ → ℝ × Data, (∀ n, p n ∈ F.feasible w l) ∧
        (∀ n, 0 < (p n).1) ∧ Tendsto p atTop (𝓝 (0, u)) := by
  change (0, u) ∈ closure (F.feasible w l) ↔ _
  rw [mem_closure_iff_seq_limit]
  exact exists_congr fun _ => ⟨fun ⟨h, t⟩ => ⟨h, fun n => F.positive (h n), t⟩,
    fun ⟨h, _, t⟩ => ⟨h, t⟩⟩

/-- Forgetting the finite label coordinate commutes with taking the unlabelled boundary.
Each label on the right still comes from its own positive-scale chart entries. -/
theorem unlabelled_iff [Finite Label] [TopologicalSpace Obs]
    (read : Word → Data → Obs) (a : Obs) :
    (0, a) ∈ closure (⋃ l, F.observed read l) ↔ ∃ l, F.Attached read a l := by
  rw [(locallyFinite_of_finite _).closure_iUnion, mem_iUnion]
  rfl

/-- A continuous endpoint evaluation projects attached chart observations
of the same label under the compactness and continuity premises. -/
theorem endpoint_iff [Finite Word] [TopologicalSpace Data] [TopologicalSpace Obs] [T2Space Obs]
    [TopologicalSpace End] [T2Space End] (read : Word → Data → Obs) (endpoint : Obs → End)
    (l : Label) (e : End) (compact : ∀ w, IsCompact (closure (F.feasible w l)))
    (continuous : ∀ w, ContinuousOn (fun p : ℝ × Data => read w p.2)
      (closure (F.feasible w l))) (eval : Continuous endpoint) :
    F.Attached (fun w u => endpoint (read w u)) e l ↔
      ∃ a, F.Attached read a l ∧ endpoint a = e := by
  rw [attached_iff _ _ _ compact (fun w => eval.comp_continuousOn (continuous w))]
  constructor
  · rintro ⟨w, u, h, he⟩
    exact ⟨read w u, (attached_iff _ _ _ compact continuous).2 ⟨w, u, h, rfl⟩, he⟩
  · rintro ⟨a, h, rfl⟩
    obtain ⟨w, u, hu, rfl⟩ := (attached_iff _ _ _ compact continuous).1 h
    exact ⟨w, u, hu, rfl⟩

def scales (F : PositiveFamily Word Label Data) (l : Label) : Set ℝ :=
  ⋃ w, Prod.fst '' F.feasible w l

def labelsAt (F : PositiveFamily Word Label Data) (s : ℝ) : Set Label := {l | s ∈ F.scales l}

def Outer (F : PositiveFamily Word Label Data) (l : Label) : Prop :=
  ∃ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s ∈ F.scales l

def Inner (F : PositiveFamily Word Label Data) (l : Label) : Prop :=
  ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s ∈ F.scales l

def Robust (F : PositiveFamily Word Label Data) (l : Label) : Prop :=
  ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), ∀ w k u, (s, u) ∈ F.feasible w k → k = l

/-- An external class of germs can constrain the full joint witness. -/
def HasGerm (F : PositiveFamily Word Label Data) (l : Label)
    (allowed : Set (ℝ → Word × Data)) : Prop :=
  ∃ g ∈ allowed, ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), (s, (g s).2) ∈ F.feasible (g s).1 l

private theorem mem_scales {l : Label} {s : ℝ} :
    s ∈ F.scales l ↔ ∃ w u, (s, u) ∈ F.feasible w l := by
  rw [scales, mem_iUnion]
  constructor
  · intro h
    obtain ⟨w, ⟨_, u⟩, h, rfl⟩ := h
    exact ⟨w, u, h⟩
  · rintro ⟨w, u, h⟩
    exact ⟨w, (s, u), h, rfl⟩

theorem HasGerm.inner {l : Label} {allowed : Set (ℝ → Word × Data)}
    (germ : F.HasGerm l allowed) : F.Inner l := by
  obtain ⟨g, _, feasible⟩ := germ
  exact feasible.mono fun s h => mem_scales.2 ⟨(g s).1, (g s).2, h⟩

theorem Outer.iff_boundary [Finite Word] [TopologicalSpace Data] (l : Label)
    (compact : ∀ w, IsCompact (closure (F.feasible w l))) :
    F.Outer l ↔ ∃ w, (F.boundary w l).Nonempty := by
  have positive {s : ℝ} (hs : s ∈ F.scales l) : s ∈ Ioi (0 : ℝ) := by
    obtain ⟨_, _, h⟩ := mem_scales.1 hs
    exact F.positive h
  rw [Outer, frequently_nhdsWithin_iff]
  have same : (fun s : ℝ => s ∈ F.scales l ∧ s ∈ Ioi (0 : ℝ)) = (· ∈ F.scales l) :=
    funext fun _ => propext (and_iff_left_of_imp positive)
  rw [same, ← mem_closure_iff_frequently, scales, (locallyFinite_of_finite _).closure_iUnion,
    mem_iUnion]
  refine exists_congr fun w => ?_
  rw [closure_image_of_compact (compact w) continuous_fst.continuousOn]
  constructor
  · rintro ⟨⟨_, u⟩, hu, rfl⟩
    exact ⟨u, hu⟩
  · rintro ⟨u, hu⟩
    exact ⟨(0, u), hu, rfl⟩

theorem robust_iff_no_alternative_outer [Finite Label] (l : Label) :
    F.Robust l ↔ ∀ k ≠ l, ¬F.Outer k := by
  classical
  constructor
  · intro robust k different h
    obtain ⟨s, hs, hall⟩ := (h.and_eventually robust).exists
    obtain ⟨w, u, hu⟩ := mem_scales.mp hs
    exact different (hall w k u hu)
  · intro excluded
    have tail : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), ∀ k, k ≠ l → s ∉ F.scales k := by
      apply eventually_all.2
      intro k
      by_cases eq : k = l
      · exact Eventually.of_forall fun _ h => (h eq).elim
      · have absent : ¬ (∃ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s ∈ F.scales k) := excluded k eq
        exact (not_frequently.mp absent).mono fun _ h _ => h
    exact tail.mono fun s hs w k u hu => by
      by_contra different
      exact hs k different (mem_scales.2 ⟨w, u, hu⟩)

/-- A local interval condition on the projected chart scales. -/
def TameAtZero (S : Set ℝ) : Prop := ∃ d > 0, OrdConnected (S ∩ Ioo 0 d)

theorem Inner.iff_outer_of_tame {l : Label} (tame : TameAtZero (F.scales l)) :
    F.Inner l ↔ F.Outer l := by
  refine ⟨Eventually.frequently, fun outer => ?_⟩
  obtain ⟨d, hd, connected⟩ := tame
  obtain ⟨a, ha, had⟩ := (outer.and_eventually ((nhdsGT_basis (0 : ℝ)).mem_of_mem hd)).exists
  apply (nhdsGT_basis (0 : ℝ)).eventually_iff.2
  refine ⟨a, had.1, fun x hx => ?_⟩
  obtain ⟨b, hb, hbx⟩ := (outer.and_eventually ((nhdsGT_basis (0 : ℝ)).mem_of_mem hx.1)).exists
  exact (connected.out ⟨hb, hbx.1, hbx.2.trans (hx.2.trans had.2)⟩ ⟨ha, had⟩
    ⟨hbx.2.le, hx.2.le⟩).1

/-- For finitely many labels the local interval hypotheses give one common positive cutoff. -/
theorem stabilizes [Finite Label] (tame : ∀ l, TameAtZero (F.scales l)) :
    ∃ d > 0, ∀ s ∈ Ioo (0 : ℝ) d, F.labelsAt s = {l | F.Outer l} := by
  classical
  have stable : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), ∀ l, s ∈ F.scales l ↔ F.Outer l := by
    apply eventually_all.2
    intro l
    by_cases h : F.Outer l
    · exact ((Inner.iff_outer_of_tame (tame l)).2 h).mono fun _ hs => iff_of_true hs h
    · have absent : ¬ (∃ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s ∈ F.scales l) := h
      exact (not_frequently.mp absent).mono fun _ hs => iff_of_false hs h
  obtain ⟨d, hd, hall⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 stable
  exact ⟨d, hd, fun _ hs => Set.ext (hall hs)⟩

/-- Under eventual existence, robustness means that exactly one label is outer-possible.
Unlike stabilization, this implication needs no interval condition. -/
theorem robust_iff_outer_singleton [Finite Label] (l : Label)
    (live : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), (F.labelsAt s).Nonempty) :
    F.Robust l ↔ {k | F.Outer k} = {l} := by
  constructor
  · intro robust
    have inner : F.Inner l := (live.and robust).mono fun s ⟨⟨k, hk⟩, valid⟩ => by
      obtain ⟨w, u, h⟩ := mem_scales.1 hk
      exact valid w k u h ▸ hk
    ext k
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact by_contra fun different =>
        robust_iff_no_alternative_outer l |>.1 robust k different h
    · exact (mem_singleton_iff.mp h).symm ▸ inner.frequently
  · intro single
    exact (robust_iff_no_alternative_outer l).2 fun k different h =>
      different (mem_singleton_iff.mp (single ▸ h))

end PositiveFamily

end Navier.StationaryFaceLimits
