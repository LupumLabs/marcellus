import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.Slab

/-! # The timed two-slab problem

States in `K₁` on `[0, τ]`, in `K₂` on `[τ, T]`, a contact `r τ ∈ Z` and fixed endpoints are
pointwise closed constraints once the sets are closed; forward rates are part of admissibility
on `[0, T]` in `K₁ ∪ K₂`, and the limit keeps them because coordinatewise monotonicity passes to
pointwise limits. So the direct method applies on `[0, T]` with the metric elliptic on
`K₁ ∪ K₂`. The landed class
`Timed` is this class for the cell metric and a contact line; with the hypotheses of
`timed_unique`, closed state sets and a nonempty class it has exactly one minimizer on
`[0, T]`.
-/

open MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence

open PotentialLower (Coord rate AC Cell)
open SlabRegularity

noncomputable section

/-- The pointwise constraint of the timed problem at time `t`. -/
def timedConstraint (K₁ K₂ Z : Set Coord) (τ t : ℝ) : Set Coord :=
  (if t ≤ τ then K₁ else univ) ∩ (if τ ≤ t then K₂ else univ) ∩ (if t = τ then Z else univ)

theorem timedConstraint_closed {K₁ K₂ Z : Set Coord} (h₁ : IsClosed K₁) (h₂ : IsClosed K₂)
    (hZ : IsClosed Z) (τ t : ℝ) : IsClosed (timedConstraint K₁ K₂ Z τ t) := by
  unfold timedConstraint
  refine (IsClosed.inter ?_ ?_).inter ?_ <;> split_ifs <;> first | assumption | exact isClosed_univ

theorem forall_timedConstraint_iff {K₁ K₂ Z : Set Coord} {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T)
    {r : ℝ → Coord} :
    (∀ t ∈ Icc 0 T, r t ∈ timedConstraint K₁ K₂ Z τ t) ↔
      (∀ t ∈ Icc 0 τ, r t ∈ K₁) ∧ (∀ t ∈ Icc τ T, r t ∈ K₂) ∧ r τ ∈ Z := by
  constructor
  · intro h
    refine ⟨fun t ht => ?_, fun t ht => ?_, ?_⟩
    · have := (h t ⟨ht.1, ht.2.trans hτT⟩).1.1
      rwa [if_pos ht.2] at this
    · have := (h t ⟨hτ.trans ht.1, ht.2⟩).1.2
      rwa [if_pos ht.1] at this
    · have := (h τ ⟨hτ, hτT⟩).2
      rwa [if_pos rfl] at this
  · rintro ⟨h₁, h₂, h₃⟩ t ht
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · split_ifs with h
      · exact h₁ t ⟨ht.1, h⟩
      · exact mem_univ _
    · split_ifs with h
      · exact h₂ t ⟨h, ht.2⟩
      · exact mem_univ _
    · split_ifs with h
      · rw [h]
        exact h₃
      · exact mem_univ _

/-- **X8, existence for the timed problem.** Let `G` be elliptic on `K₁ ∪ K₂` with `K₁`, `K₂`,
`Z` closed and `0 ≤ τ ≤ T`. If some admissible path on `[0, T]` in `K₁ ∪ K₂` runs from `p` to `e`,
stays in `K₁` on `[0, τ]` and in `K₂` on `[τ, T]`, and has `ρ τ ∈ Z`, one such path has least
action among all of them. -/
theorem timed_exists {G : SlabMetric} {K₁ K₂ Z : Set Coord} {lam Lam : ℝ}
    (hG : Elliptic G (K₁ ∪ K₂) lam Lam) (h₁ : IsClosed K₁) (h₂ : IsClosed K₂) (hZ : IsClosed Z)
    {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T) {p e : Coord}
    (ne : ∃ ρ, Admissible G (K₁ ∪ K₂) 0 T ρ ∧ ρ 0 = p ∧ ρ T = e ∧ (∀ t ∈ Icc 0 τ, ρ t ∈ K₁) ∧
      (∀ t ∈ Icc τ T, ρ t ∈ K₂) ∧ ρ τ ∈ Z) :
    ∃ r, (Admissible G (K₁ ∪ K₂) 0 T r ∧ r 0 = p ∧ r T = e ∧ (∀ t ∈ Icc 0 τ, r t ∈ K₁) ∧
      (∀ t ∈ Icc τ T, r t ∈ K₂) ∧ r τ ∈ Z) ∧
      ∀ ρ, Admissible G (K₁ ∪ K₂) 0 T ρ → ρ 0 = p → ρ T = e → (∀ t ∈ Icc 0 τ, ρ t ∈ K₁) →
        (∀ t ∈ Icc τ T, ρ t ∈ K₂) → ρ τ ∈ Z → G.action r 0 T ≤ G.action ρ 0 T := by
  obtain ⟨ρ₀, a₀, s₀, f₀, c₀⟩ := ne
  obtain ⟨r, ⟨adm, rs, rf, rc⟩, min⟩ := exists_constrained hG (h₁.union h₂)
    (P := timedConstraint K₁ K₂ Z τ) (timedConstraint_closed h₁ h₂ hZ τ)
    ⟨ρ₀, a₀, s₀, f₀, (forall_timedConstraint_iff hτ hτT).2 c₀⟩
  obtain ⟨b₁, b₂, b₃⟩ := (forall_timedConstraint_iff hτ hτT).1 rc
  exact ⟨r, ⟨adm, rs, rf, b₁, b₂, b₃⟩, fun ρ hρ hs hf k₁ k₂ k₃ =>
    min ρ hρ hs hf ((forall_timedConstraint_iff hτ hτT).2 ⟨k₁, k₂, k₃⟩)⟩

section Landed

variable {ι : Type*} [Fintype ι]

/-- For `0 ≤ τ ≤ T`, the landed timed class is the timed class of the cell metric with a contact
line. -/
theorem timed_iff {cells : ι → Cell} {K₁ K₂ : Set Coord} {τ T θ : ℝ} {n p e : Coord}
    {r : ℝ → Coord} (hτ : 0 ≤ τ) (hτT : τ ≤ T) :
    Timed cells K₁ K₂ τ T n θ p e r ↔
      Admissible (cellMetric cells) (K₁ ∪ K₂) 0 T r ∧ r 0 = p ∧ r T = e ∧
        (∀ t ∈ Icc 0 τ, r t ∈ K₁) ∧ (∀ t ∈ Icc τ T, r t ∈ K₂) ∧
        r τ ∈ {x : Coord | n.1 * x.1 + n.2 * x.2 = θ} := by
  have fin : ∀ ρ : ℝ → Coord, (fun t => (cellMetric cells).energy (ρ t) (rate ρ t)) =
      fun t => PotentialLower.action cells (ρ t) (rate ρ t) :=
    fun ρ => funext fun t => cellMetric_energy cells _ _
  constructor
  · intro h
    refine ⟨⟨h.ac, fun t ht => ?_, h.forward, by rw [fin]; exact h.finite, hτ.trans hτT⟩,
      h.start, h.finish, h.before, h.after, h.contact⟩
    rcases le_total t τ with hl | hl
    · exact Or.inl (h.before t ⟨ht.1, hl⟩)
    · exact Or.inr (h.after t ⟨hl, ht.2⟩)
  · rintro ⟨adm, hs, hf, b₁, b₂, b₃⟩
    exact ⟨adm.ac, hs, hf, b₁, b₂, adm.forward, b₃, by rw [← fin]; exact adm.finite⟩

theorem timed_action (cells : ι → Cell) (r : ℝ → Coord) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, PotentialLower.action cells (r t) (rate r t) =
      (cellMetric cells).action r 0 T := by
  simp only [SlabMetric.action, cellMetric_energy]

/-- **X8 in the landed class, existence and uniqueness.** With `0 ≤ τ ≤ T`, closed convex state
sets `K₁`, `K₂` inside a set `D` on which the cell metric is elliptic and every cell has mass at
least `m₀ > 0`, and a nonempty landed timed class, some landed timed path has least landed
action, and every landed timed path of least landed action agrees with it on `[0, T]`. -/
theorem timed_exists_unique {cells : ι → Cell} {D K₁ K₂ : Set Coord} {μ Λ m₀ τ T θ : ℝ}
    {n p e : Coord} (hτ : 0 ≤ τ) (hτT : τ ≤ T) (hK₁ : Convex ℝ K₁) (hK₂ : Convex ℝ K₂)
    (c₁ : IsClosed K₁) (c₂ : IsClosed K₂) (sub₁ : K₁ ⊆ D) (sub₂ : K₂ ⊆ D)
    (hG : Elliptic (cellMetric cells) D μ Λ) (wet : ∀ x ∈ D, ∀ i, m₀ ≤ (cells i).mass x)
    (hm₀ : 0 < m₀) (ne : ∃ ρ, Timed cells K₁ K₂ τ T n θ p e ρ) :
    ∃ r, Timed cells K₁ K₂ τ T n θ p e r ∧
      (∀ ρ, Timed cells K₁ K₂ τ T n θ p e ρ →
        ∫ t in (0 : ℝ)..T, PotentialLower.action cells (r t) (rate r t) ≤
          ∫ t in (0 : ℝ)..T, PotentialLower.action cells (ρ t) (rate ρ t)) ∧
      ∀ r', Timed cells K₁ K₂ τ T n θ p e r' →
        (∀ ρ, Timed cells K₁ K₂ τ T n θ p e ρ →
          ∫ t in (0 : ℝ)..T, PotentialLower.action cells (r' t) (rate r' t) ≤
            ∫ t in (0 : ℝ)..T, PotentialLower.action cells (ρ t) (rate ρ t)) →
        ∀ t ∈ Icc 0 T, r' t = r t := by
  have hZ : IsClosed {x : Coord | n.1 * x.1 + n.2 * x.2 = θ} :=
    isClosed_eq (by fun_prop) continuous_const
  obtain ⟨ρ₀, h₀⟩ := ne
  obtain ⟨r, hr, min⟩ := timed_exists (elliptic_mono hG (union_subset sub₁ sub₂)) c₁ c₂ hZ hτ hτT
    ⟨ρ₀, (timed_iff hτ hτT).1 h₀⟩
  have hr' := (timed_iff hτ hτT).2 hr
  have minR : ∀ ρ, Timed cells K₁ K₂ τ T n θ p e ρ →
      ∫ t in (0 : ℝ)..T, PotentialLower.action cells (r t) (rate r t) ≤
        ∫ t in (0 : ℝ)..T, PotentialLower.action cells (ρ t) (rate ρ t) := by
    intro ρ hρ
    obtain ⟨a, s, f, k₁, k₂, k₃⟩ := (timed_iff hτ hτT).1 hρ
    rw [timed_action, timed_action]
    exact min ρ a s f k₁ k₂ k₃
  exact ⟨r, hr', minR, fun r' h' min' => timed_unique hτ hτT hK₁ hK₂ sub₁ sub₂ hG wet hm₀ h' hr'
    min' minR⟩

end Landed

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence
