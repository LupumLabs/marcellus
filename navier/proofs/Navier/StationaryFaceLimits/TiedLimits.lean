import Navier.StationaryFaceLimits.Controls
import Navier.StationaryFaceLimits.Determinism
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Lipschitz

/-! The gate tie as an exact labelled closure in the uniform spatial trace space. -/

namespace Navier.StationaryFaceLimits

open Filter Set
open scoped Topology

noncomputable section

private theorem unit_normal_prefix :
    (constantPanel 0 1 1 1 0 0 1).Pass (0, 0, -1) 1 (1, 0, 0) := by
  simpa only [Side.choose_below, zero_mul, one_mul, zero_add, neg_add_cancel] using
    (constant_stay (left := 0) (right := 1) (vm := 1) (vp := 1) (wm := 0) (wp := 0)
      (q := 1) (y := 0) (z := -1) (h := 1) .below
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

/-- The prefix of `(t, 0, t - 1)` scores a hit at its terminal face contact. -/
theorem terminal_face_contact_hits :
    Reaches [constantPanel 0 1 1 1 0 0 1] (0, 0, -1) 1 1 0 0 .hit :=
  ⟨by simp, by norm_num, 1, (1, 0, 0), Travel.single unit_normal_prefix, rfl,
    classify_hit le_rfl le_rfl le_rfl⟩

/-- The zero-time prefix remains available for composition. Only the live passage receives a label. -/
theorem baseline_scoring_requires_passage :
    Travel [] (0, 0, 0) 0 (0, 0, 0) ∧
    (∀ label, ¬ Reaches [] (0, 0, 0) 0 1 0 0 label) ∧
    Reaches [constantPanel 0 1 1 1 0 0 1] (0, 0, -1) 1 1 0 0 .hit :=
  ⟨Travel.nil _, fun _ empty => empty.1 rfl, terminal_face_contact_hits⟩

/-- The terminal contact is scoreable only with a positive deadline and ordered gate. -/
theorem terminal_contact_invalid_observations_excluded (label : Label) :
    (¬ Reaches [constantPanel 0 1 1 1 0 0 1] (0, 0, -1) 1 1 1 0 label) ∧
    (¬ Reaches [constantPanel 0 1 1 1 0 0 1] (0, 0, -1) 1 0 0 0 label) := by
  constructor
  · intro run
    have ordered := run.2.1.2
    norm_num at ordered
  · intro run
    have positive := run.2.1.1
    norm_num at positive

/-- An axial seam at `x = 1` puts the same contact inside the run. The baseline
excludes the continuation `(t, 0, t - 1)` at that second panel entrance. -/
theorem internal_face_contact_excluded (deadline lower upper : ℝ) (label : Label) :
    ¬ Reaches [constantPanel 0 1 1 1 0 0 1, constantPanel 1 2 1 1 0 0 1]
      (0, 0, -1) 2 deadline lower upper label := by
  rintro ⟨_, _, _, _, ⟨_, _, schedule⟩, _, _⟩
  cases schedule with
  | cons first tail =>
    have same := (Panel.Pass.deterministic ⟨_, _, first⟩ unit_normal_prefix).2
    cases tail with
    | single second => exact second.entry_off_face (congrArg State.z same)

abbrev UnitTrace := C(Icc (0 : ℝ) 1, ℝ × ℝ)

def gateCurve (θ : ℝ) : UnitTrace where
  toFun x := (gateTrace θ x, x)
  continuous_toFun := ((continuous_subtype_val.sub continuous_const).max continuous_const).prodMk
    continuous_subtype_val

theorem gateCurve_continuous : Continuous gateCurve := by
  apply (show LipschitzWith 1 gateCurve from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simp only [NNReal.coe_one, one_mul]
  refine (ContinuousMap.dist_le dist_nonneg).2 fun x => ?_
  change dist (gateTrace a x, (x : ℝ)) (gateTrace b x, (x : ℝ)) ≤ dist a b
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, Real.dist_eq]
  simpa only [gateTrace, show (x : ℝ) - a - ((x : ℝ) - b) = -(a - b) by ring, abs_neg] using
    abs_max_sub_max_le_abs ((x : ℝ) - a) ((x : ℝ) - b) 0

/-- The chart carries the crossing position. The gate and deadline stay fixed across the
whole family, including the choice to restrict which launch germs are admitted. -/
def gateFamily (τ : ℝ) (labels : Set Label) : PositiveFamily Unit Label ℝ where
  feasible _ l := {p | 0 < p.1 ∧ p.1 < τ ∧ p.1 < 1 - τ ∧ l ∈ labels ∧
    (p.2 = τ - p.1 ∧ l = .hit ∨ p.2 = τ + p.1 ∧ l = .low)}
  positive := fun _ _ _ h => h.1

/-- Exact score and spatial observation for one positive-scale gate-tie run. -/
def GateRealization (τ ε θ : ℝ) (l : Label) : Prop :=
    Reaches [gatePanel ε] (0, 0, -(ε * θ)) 1 1 (1 - τ) 1 l ∧
    ∃ tr : Trajectory [gatePanel ε] (0, 0, -(ε * θ)) 1 (1, 1 - θ, ε * (1 - θ)),
      classify 1 (1 - τ) 1 1 (tr.path 1).y = l ∧
      ∀ x : Icc (0 : ℝ) 1, (tr.path (gateCurve θ x).2).x = x ∧
        (tr.path (gateCurve θ x).2).y = (gateCurve θ x).1

/-- Each feasible gate-tie chart entry realizes its label and spatial observation. -/
theorem gateFamily_realizes {τ ε θ : ℝ} {labels : Set Label} {l : Label}
    (h : (ε, θ) ∈ (gateFamily τ labels).feasible () l) : GateRealization τ ε θ l := by
  change 0 < ε ∧ ε < τ ∧ ε < 1 - τ ∧ l ∈ labels ∧
    (θ = τ - ε ∧ l = .hit ∨ θ = τ + ε ∧ l = .low) at h
  obtain ⟨pos, early, late, _, branches⟩ := h
  have inside : 0 < θ ∧ θ < 1 := by
    rcases branches with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> constructor <;> linarith
  obtain ⟨_, tr, law⟩ := gate_crossing pos inside.1 inside.2
  have reaches : Reaches [gatePanel ε] (0, 0, -(ε * θ)) 1 1 (1 - τ) 1 l := by
    have labels := gate_pair pos early late
    rcases branches with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa only [show -ε * τ + ε ^ 2 = -(ε * (τ - ε)) by ring] using labels.1
    · simpa only [show -ε * τ - ε ^ 2 = -(ε * (τ + ε)) by ring] using labels.2.1
  have scored : classify 1 (1 - τ) 1 1 (tr.path 1).y = l := by
    obtain ⟨_, _, _, _, travel, _, score⟩ := reaches
    obtain ⟨rfl, rfl⟩ := travel.deterministic tr.travel
    simpa only [tr.terminal] using score
  refine ⟨reaches, tr, scored, fun x => ?_⟩
  change (tr.path x).x = x ∧ (tr.path x).y = gateTrace θ x
  rw [law]
  exact ⟨rfl, rfl⟩

/-- An attached gate-tie observation is approached by scored schedules with its label. -/
theorem gate_attachment_realized_sequence {τ : ℝ} {labels : Set Label} {l : Label}
    {γ : UnitTrace} (attached : (gateFamily τ labels).Attached (fun _ => gateCurve) γ l) :
    ∃ scale crossing : ℕ → ℝ,
      (∀ n, 0 < scale n ∧ GateRealization τ (scale n) (crossing n) l) ∧
      Tendsto (fun n => (scale n, gateCurve (crossing n))) atTop (𝓝 (0, γ)) :=
  PositiveFamily.attached_realized_sequence (fun _ => gateCurve)
    (fun s k θ => GateRealization τ s θ k) gateCurve attached
    (fun _ _ θ feasible => ⟨θ, gateFamily_realizes feasible, rfl⟩)

private theorem gate_compact {τ : ℝ} {labels : Set Label} {l : Label} (w : Unit) :
    IsCompact (closure ((gateFamily τ labels).feasible w l)) := by
  apply PositiveFamily.compact_closure_of_carrier (isCompact_Icc.prod isCompact_Icc :
    IsCompact ((Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1)))
  rintro ⟨ε, θ⟩ h
  change 0 < ε ∧ ε < τ ∧ ε < 1 - τ ∧ l ∈ labels ∧
    (θ = τ - ε ∧ l = .hit ∨ θ = τ + ε ∧ l = .low) at h
  obtain ⟨pos, early, late, _, branches⟩ := h
  rcases branches with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨⟨pos.le, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem gate_boundary_iff {τ θ : ℝ} {labels : Set Label} {l : Label} {w : Unit}
    (inside : τ ∈ Ioo (0 : ℝ) 1) :
    θ ∈ (gateFamily τ labels).boundary w l ↔ θ = τ ∧ l ∈ labels ∧ (l = .hit ∨ l = .low) := by
  constructor
  · intro member
    have closed : IsClosed {p : ℝ × ℝ | p.2 = τ - p.1 ∨ p.2 = τ + p.1} :=
      (isClosed_eq continuous_snd (continuous_const.sub continuous_fst)).union
        (isClosed_eq continuous_snd (continuous_const.add continuous_fst))
    have contain : (gateFamily τ labels).feasible w l ⊆
        {p : ℝ × ℝ | p.2 = τ - p.1 ∨ p.2 = τ + p.1} := by
      rintro _ ⟨_, _, _, _, h⟩
      exact h.imp And.left And.left
    have limit := closure_minimal contain closed member
    have eq : θ = τ := by simpa only [mem_setOf, sub_zero, add_zero, or_self] using limit
    obtain ⟨p, feasible, _, _⟩ := PositiveFamily.boundary_iff_sequence.mp member
    obtain ⟨_, _, _, allowed, branches⟩ := feasible 0
    exact ⟨eq, allowed, branches.imp And.right And.right⟩
  · rintro ⟨same, allowed, label⟩
    subst θ
    have tail : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 (min τ (1 - τ)) :=
      (nhdsGT_basis (0 : ℝ)).mem_of_mem (lt_min inside.1 (sub_pos.mpr inside.2))
    rcases label with rfl | rfl
    · have cont : Continuous (fun ε : ℝ => (ε, τ - ε)) :=
        continuous_id.prodMk (continuous_const.sub continuous_id)
      have limit : Tendsto (fun ε : ℝ => (ε, τ - ε)) (𝓝[>] (0 : ℝ)) (𝓝 (0, τ)) := by
        simpa only [sub_zero] using (cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      exact mem_closure_of_tendsto limit (tail.mono fun ε h =>
        ⟨h.1, h.2.trans_le (min_le_left _ _), h.2.trans_le (min_le_right _ _), allowed,
          Or.inl ⟨rfl, rfl⟩⟩)
    · have cont : Continuous (fun ε : ℝ => (ε, τ + ε)) :=
        continuous_id.prodMk (continuous_const.add continuous_id)
      have limit : Tendsto (fun ε : ℝ => (ε, τ + ε)) (𝓝[>] (0 : ℝ)) (𝓝 (0, τ)) := by
        simpa only [add_zero] using (cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      exact mem_closure_of_tendsto limit (tail.mono fun ε h =>
        ⟨h.1, h.2.trans_le (min_le_left _ _), h.2.trans_le (min_le_right _ _), allowed,
          Or.inr ⟨rfl, rfl⟩⟩)

/-- The common uniform limit has exactly the labels whose launch germs were admitted. -/
theorem gate_attachment_iff {τ : ℝ} {labels : Set Label} {l : Label} {γ : UnitTrace}
    (inside : τ ∈ Ioo (0 : ℝ) 1) :
    (gateFamily τ labels).Attached (fun _ => gateCurve) γ l ↔
      γ = gateCurve τ ∧ l ∈ labels ∧ (l = .hit ∨ l = .low) := by
  rw [PositiveFamily.attached_iff _ _ _ gate_compact
    (fun _ => (gateCurve_continuous.comp continuous_snd).continuousOn)]
  constructor
  · rintro ⟨w, θ, member, rfl⟩
    obtain ⟨rfl, allowed, branch⟩ := gate_boundary_iff inside |>.1 member
    exact ⟨rfl, allowed, branch⟩
  · rintro ⟨rfl, allowed, branch⟩
    exact ⟨(), τ, (gate_boundary_iff inside).2 ⟨rfl, allowed, branch⟩, rfl⟩

private def finishPoint : Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩

def traceEndpoint (γ : UnitTrace) : ℝ × ℝ := ((γ finishPoint).2, (γ finishPoint).1)

theorem gate_endpoint_attachment_iff {τ : ℝ} {labels : Set Label} {l : Label} {e : ℝ × ℝ}
    (inside : τ ∈ Ioo (0 : ℝ) 1) :
    (gateFamily τ labels).Attached (fun _ θ => traceEndpoint (gateCurve θ)) e l ↔
      e = (1, 1 - τ) ∧ l ∈ labels ∧ (l = .hit ∨ l = .low) := by
  have eval : Continuous traceEndpoint :=
    (continuous_snd.comp (continuous_eval_const finishPoint)).prodMk
      (continuous_fst.comp (continuous_eval_const finishPoint))
  have endpoint : traceEndpoint (gateCurve τ) = (1, 1 - τ) := by
    change (1, max (1 - τ) 0) = (1, 1 - τ)
    rw [max_eq_left (sub_nonneg.mpr inside.2.le)]
  rw [PositiveFamily.endpoint_iff _ _ _ _ gate_compact
    (fun _ => (gateCurve_continuous.comp continuous_snd).continuousOn) eval]
  simp_rw [gate_attachment_iff inside]
  constructor
  · rintro ⟨γ, ⟨rfl, allowed, branch⟩, h⟩
    exact ⟨h.symm.trans endpoint, allowed, branch⟩
  · rintro ⟨rfl, allowed, branch⟩
    exact ⟨gateCurve τ, ⟨rfl, allowed, branch⟩, endpoint⟩

theorem gate_low_germ_scores_differently {τ : ℝ} (inside : τ ∈ Ioo (0 : ℝ) 1) :
    (gateFamily τ {.low}).Attached (fun _ => gateCurve) (gateCurve τ) .low ∧
    ¬(gateFamily τ {.low}).Attached (fun _ => gateCurve) (gateCurve τ) .hit ∧
    classify 1 (1 - τ) 1 1 (1 - τ) = .hit := by
  refine ⟨(gate_attachment_iff inside).2 ⟨rfl, rfl, Or.inr rfl⟩, ?_,
    classify_hit le_rfl le_rfl (by linarith [inside.1])⟩
  intro h
  exact Label.noConfusion ((gate_attachment_iff inside).1 h).2.1

theorem correlated_only_low {ε s : ℝ} {l : Label} (scale : 0 < ε) (sign : s = 1 ∨ s = -1)
    (run : Reaches (correlatedPanels (ε * s) (-(ε * s))) (correlatedLaunch ε) 2 2 (5 / 4) (7 / 4) l) :
    l = .low := run.label_unique (correlated_low scale sign)

end

end Navier.StationaryFaceLimits
