import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.WetStates.Phases
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.WetStates.Rational

/-! Four signed phases at a fixed contact ledger. Separate finite averages supply
a wet state before contact and one after it. The guard applies on the entire first
phase and until the end of the second. -/

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.WetStates

noncomputable section

variable {Face Cell : Type*}
variable (trace : Submodule ℝ (Face → ℝ)) (F : Face → ℝ)
  (B : (Face → ℝ) →ₗ[ℝ] (Cell → ℝ)) (m₀ : Cell → ℝ)

/-- Feasible cumulative ledgers strictly below the guard in the prefix. -/
def beforeContact (Y : Face → ℝ) (g : Cell) (θ : ℝ) : Set (Face → ℝ) :=
  slice trace F B m₀ 0 Y ∩ {P | amounts B m₀ P g < θ}

/-- Guard tests on the closed first phase, the second phase before its endpoint,
and the contact state at that endpoint. -/
def StrictPrefix (P Y : Face → ℝ) (g : Cell) (θ : ℝ) : Prop :=
  (∀ s ∈ Set.Icc (0 : ℝ) 1, amounts B m₀ (blend 0 P s) g < θ) ∧
  (∀ s ∈ Set.Ico (0 : ℝ) 1, amounts B m₀ (blend P Y s) g < θ) ∧
    amounts B m₀ (blend P Y 1) g = θ

theorem strictPrefix_of_endpoints {P Y : Face → ℝ} {g : Cell} {θ : ℝ}
    (start : m₀ g < θ) (below : amounts B m₀ P g < θ) (contact : amounts B m₀ Y g = θ) :
    StrictPrefix B m₀ P Y g θ := by
  refine ⟨?_, ?_, by simpa only [blend_one] using contact⟩
  · intro s hs
    rw [phase_amount, amounts_zero]
    exact (convex_Iio θ : Convex ℝ (Set.Iio θ)) start below (sub_nonneg.mpr hs.2) hs.1 (by ring)
  · intro s hs
    rw [phase_amount, contact]
    nlinarith only [mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr below)]

/-- The pre-contact path splits its physical time in half. A common normalized
clock can be used on each half, including the cubic profile. -/
def prefixLedger (P Y : Face → ℝ) (τ : ℝ) (clock : ℝ → ℝ) (t : ℝ) : Face → ℝ :=
  if t ≤ τ / 2 then blend 0 P (clock (2 * t / τ))
  else blend P Y (clock (2 * t / τ - 1))

/-- The geometric guard inequalities give first contact at the prescribed physical
time, including the exact earlier seam. -/
theorem first_contact_at_time {P Y : Face → ℝ} {g : Cell} {θ τ : ℝ} (hτ : 0 < τ)
    (clock : ℝ → ℝ) (mono : StrictMonoOn clock (Set.Icc 0 1))
    (clock0 : clock 0 = 0) (clock1 : clock 1 = 1) (guard : StrictPrefix B m₀ P Y g θ) :
    prefixLedger P Y τ clock (τ / 2) = P ∧ prefixLedger P Y τ clock τ = Y ∧
      (∀ t ∈ Set.Ico 0 τ, amounts B m₀ (prefixLedger P Y τ clock t) g < θ) ∧
      amounts B m₀ (prefixLedger P Y τ clock τ) g = θ := by
  have maps {s : ℝ} (hs : s ∈ Set.Icc 0 1) : clock s ∈ Set.Icc 0 1 := by
    constructor
    · rw [← clock0]
      exact mono.monotoneOn (by simp) hs hs.1
    · rw [← clock1]
      exact mono.monotoneOn hs (by simp) hs.2
  have atContact : prefixLedger P Y τ clock τ = Y := by
    rw [prefixLedger, if_neg (by linarith : ¬ τ ≤ τ / 2),
      show 2 * τ / τ - 1 = 1 by field_simp; norm_num, clock1, blend_one]
  refine ⟨?_, atContact, ?_, ?_⟩
  · rw [prefixLedger, if_pos le_rfl, show 2 * (τ / 2) / τ = 1 by field_simp, clock1, blend_one]
  · intro t ht
    by_cases early : t ≤ τ / 2
    · rw [prefixLedger, if_pos early]
      exact guard.1 _ (maps ⟨div_nonneg (mul_nonneg (by norm_num) ht.1) hτ.le,
        (div_le_one hτ).2 (by linarith)⟩)
    · rw [prefixLedger, if_neg early]
      have hpos : 0 ≤ 2 * t / τ - 1 := by
        apply sub_nonneg.mpr
        exact (one_le_div hτ).2 (by linarith)
      have hlt : 2 * t / τ - 1 < 1 := by
        have h := (div_lt_iff₀ hτ).2 (show 2 * t < 2 * τ by linarith only [ht.2])
        linarith
      apply guard.2.1
      refine ⟨(maps ⟨hpos, hlt.le⟩).1, ?_⟩
      exact (mono ⟨hpos, hlt.le⟩ (by simp) hlt).trans_eq clock1
  · rw [atContact]
    simpa only [blend_one] using guard.2.2

/-- The four transfers recover the submitted cumulative endpoint exactly. -/
theorem four_transfers_sum (P Y Q : Face → ℝ) :
    P + (Y - P) + (Q - Y) + (F - Q) = F := by abel

variable [Fintype Cell] (incident : Cell → Finset Face)

/-- For a fixed contact ledger, the two families of individual wet witnesses are
equivalent to one four-phase witness. The cone is shared by the prefix and suffix.
Their active sets are computed separately, and the prefix average obeys the strict guard. -/
theorem four_phase_at_contact {Y : Face → ℝ} {g : Cell} {θ : ℝ}
    (contact : Y ∈ slice trace F B m₀ 0 F) (start : 0 ≤ m₀) (finish : 0 ≤ amounts B m₀ F)
    (initialGuard : m₀ g < θ) (hit : amounts B m₀ Y g = θ) :
    ((∀ k ∈ activeCells incident Y, ∃ P ∈ beforeContact trace F B m₀ Y g θ, 0 < amounts B m₀ P k) ∧
      ∀ k ∈ activeCells incident (F - Y), ∃ Q ∈ slice trace F B m₀ Y F, 0 < amounts B m₀ Q k) ↔
    ∃ P ∈ beforeContact trace F B m₀ Y g θ, ∃ Q ∈ slice trace F B m₀ Y F,
      Wet (activeCells incident Y) (amounts B m₀ P) ∧ Wet (activeCells incident (F - Y)) (amounts B m₀ Q) ∧
      (OpenPhaseWet incident B m₀ 0 P ∧ OpenPhaseWet incident B m₀ P Y) ∧
      (OpenPhaseWet incident B m₀ Y Q ∧ OpenPhaseWet incident B m₀ Q F) ∧
      StrictPrefix B m₀ P Y g θ := by
  have init : 0 ≤ amounts B m₀ 0 := by simpa only [amounts_zero] using start
  have prefix0 : 0 ∈ beforeContact trace F B m₀ Y g θ := by
    refine ⟨⟨?_, contact.1, init⟩, ?_⟩
    · simpa only [sub_zero] using zero_mem_signedCone trace F
    · simpa only [amounts_zero, Set.mem_setOf_eq] using initialGuard
  have suffixY : Y ∈ slice trace F B m₀ Y F :=
    ⟨by simpa only [sub_self] using zero_mem_signedCone trace F, contact.2.1, contact.2.2⟩
  have left := exists_wet_iff_each B m₀ (activeCells incident Y)
    ((convex_slice trace F B m₀ 0 Y).inter (convex_below B m₀ g θ)) ⟨0, prefix0⟩
    (fun _ h => h.1.2.2)
  have right := exists_wet_iff_each B m₀ (activeCells incident (F - Y))
    (convex_slice trace F B m₀ Y F) ⟨Y, suffixY⟩ (fun _ h => h.2.2)
  constructor
  · rintro ⟨before, after⟩
    obtain ⟨P, hP, wetP⟩ := left.mpr before
    obtain ⟨Q, hQ, wetQ⟩ := right.mpr after
    refine ⟨P, hP, Q, hQ, wetP, wetQ, ?_,
      openPhases_of_split incident B m₀ hQ contact.2.2 finish wetQ, ?_⟩
    · exact openPhases_of_split incident B m₀ hP.1 init contact.2.2 (by simpa only [sub_zero] using wetP)
    · exact strictPrefix_of_endpoints B m₀ initialGuard hP.2 hit
  · rintro ⟨P, hP, Q, hQ, wetP, wetQ, _⟩
    exact ⟨left.mp ⟨P, hP, wetP⟩, right.mp ⟨Q, hQ, wetQ⟩⟩

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.WetStates
