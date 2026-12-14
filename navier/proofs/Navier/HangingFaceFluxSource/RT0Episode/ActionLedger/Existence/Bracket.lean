import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.Timed
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.DualArc.Language

/-! # Brackets of the time-only dual become minima

A model of the bounded dual language has the perspective integrand `∑ vᵀSᵢv / mᵢ(x)`, which is
the energy of the metric `∑ Sᵢ / mᵢ(x)` at every state. When `0 < τ < T`, which a valid
certificate implies, its forward class is the timed class with `K₁`, `K₂` the hulls of the slab
generators and `Z` the hull of the contact generators, all compact. For a valid certificate and
that metric elliptic on the two state hulls, the infimum bracketed by `Valid.bracket` is
attained. A valid certificate alone does not give ellipticity: it checks
semidefinite forms and positive masses, so the lower bound `λ > 0` is a hypothesis.
-/

open MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence

open PotentialLower (Coord rate AC)
open SlabRegularity
open DualArc (Model Certificate hull toCoord)

noncomputable section

variable {ι : Type} [Fintype ι]

/-- The metric `∑ Sᵢ / mᵢ(x)` of a model. -/
def modelMetric (M : Model ι) : SlabMetric :=
  ⟨fun x => (DualArc.metric (fun i => (M.terms i).real) x).g₁₁,
    fun x => (DualArc.metric (fun i => (M.terms i).real) x).g₁₂,
    fun x => (DualArc.metric (fun i => (M.terms i).real) x).g₂₂⟩

theorem modelMetric_energy (M : Model ι) (x v : Coord) :
    (modelMetric M).energy x v = M.integrand x v := by
  rw [Model.integrand, ← DualArc.metric_eval]
  simp only [modelMetric, SlabMetric.energy, SlabMetric.form, DualArc.Form.eval]
  ring

theorem isClosed_hull (V : List (ℚ × ℚ)) : IsClosed (hull V) := by
  unfold hull
  exact (Set.Finite.isCompact_convexHull ℝ (V.finite_toSet.image toCoord)).isClosed

theorem model_action (M : Model ι) (r : ℝ → Coord) :
    M.action r = (modelMetric M).action r 0 M.horizon := by
  simp only [Model.action, SlabMetric.action, modelMetric_energy]

/-- When `0 < τ < T`, the forward class of a model is its timed class for `modelMetric`. -/
theorem model_admissible_iff (M : Model ι) {r : ℝ → Coord}
    (hord : 0 < M.contact ∧ M.contact < M.horizon) :
    M.Admissible r ↔
      Admissible (modelMetric M) (hull M.first ∪ hull M.second) 0 M.horizon r ∧
        r 0 = toCoord M.start ∧ r M.horizon = toCoord M.finish ∧
        (∀ t ∈ Icc 0 (M.contact : ℝ), r t ∈ hull M.first) ∧
        (∀ t ∈ Icc (M.contact : ℝ) M.horizon, r t ∈ hull M.second) ∧
        r M.contact ∈ hull M.touch := by
  have fin : ∀ ρ : ℝ → Coord, (fun t => (modelMetric M).energy (ρ t) (rate ρ t)) =
      fun t => M.integrand (ρ t) (rate ρ t) :=
    fun ρ => funext fun t => modelMetric_energy M _ _
  constructor
  · intro h
    refine ⟨⟨h.ac, fun t ht => ?_, h.forward, by rw [fin]; exact h.finite,
      by exact_mod_cast (hord.1.trans hord.2).le⟩, h.start, h.finish, h.first, h.second, h.touch⟩
    rcases le_total t M.contact with hl | hl
    · exact Or.inl (h.first t ⟨ht.1, hl⟩)
    · exact Or.inr (h.second t ⟨hl, ht.2⟩)
  · rintro ⟨adm, hs, hf, b₁, b₂, b₃⟩
    exact ⟨adm.ac, hs, hf, b₁, b₂, b₃, adm.forward, by rw [← fin]; exact adm.finite, hord⟩

/-- **X11, brackets become minima.** Let `c` be a valid certificate for the model `M`, let the
model metric be elliptic on the union of the two state hulls, and let `r₀` be a path of the
forward class with action at most `U`. Then some path `r` of the forward class has the least
action of the class, equal to `sInf M.actions`, and `price ≤ action r ≤ U`. -/
theorem bracket_attained {M : Model ι} {c : Certificate ι} (hc : c.Valid M) {lam Lam : ℝ}
    (hG : Elliptic (modelMetric M) (hull M.first ∪ hull M.second) lam Lam) {r₀ : ℝ → Coord}
    (hr₀ : M.Admissible r₀) {U : ℝ} (hU : M.action r₀ ≤ U) :
    ∃ r, M.Admissible r ∧ IsLeast M.actions (M.action r) ∧ M.action r = sInf M.actions ∧
      (c.price M : ℝ) ≤ M.action r ∧ M.action r ≤ U := by
  have hord := hc.ordered
  have hτ : (0 : ℝ) ≤ M.contact := by exact_mod_cast hord.1.le
  have hτT : (M.contact : ℝ) ≤ M.horizon := by exact_mod_cast hord.2.le
  obtain ⟨r, hr, min⟩ := timed_exists hG (isClosed_hull _) (isClosed_hull _) (isClosed_hull _)
    hτ hτT ⟨r₀, (model_admissible_iff M hord).1 hr₀⟩
  have adm := (model_admissible_iff M hord).2 hr
  have least : IsLeast M.actions (M.action r) := by
    refine ⟨⟨r, adm, rfl⟩, ?_⟩
    rintro _ ⟨ρ, hρ, rfl⟩
    obtain ⟨a, s, f, k₁, k₂, k₃⟩ := (model_admissible_iff M hord).1 hρ
    rw [model_action, model_action]
    exact min ρ a s f k₁ k₂ k₃
  exact ⟨r, adm, least, least.csInf_eq.symm, hc.le_action adm,
    (least.2 ⟨r₀, hr₀, rfl⟩).trans hU⟩

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence
