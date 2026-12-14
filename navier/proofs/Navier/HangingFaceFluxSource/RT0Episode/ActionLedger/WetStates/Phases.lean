import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.WetStates.Convex

/-! The two-phase algebraic test. Cell activity is read from every incident
face trace, including traces whose net incidence cancels in the amount balance. -/

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.WetStates

noncomputable section

variable {Face Cell L : Type*} [AddCommGroup L] [Module ℝ L]

/-- A cumulative ledger at a prescribed phase progress. -/
def blend (lo hi : L) (s : ℝ) : L := (1 - s) • lo + s • hi

@[simp] theorem blend_zero (lo hi : L) : blend lo hi 0 = lo := by simp [blend]

@[simp] theorem blend_one (lo hi : L) : blend lo hi 1 = hi := by simp [blend]

@[simp] theorem amounts_zero (B : L →ₗ[ℝ] (Cell → ℝ)) (m₀ : Cell → ℝ) :
    amounts B m₀ 0 = m₀ := by simp [amounts]

/-- The same face increment fixes the intermediate amount and the full endpoint balance. -/
theorem phase_balance (B : L →ₗ[ℝ] (Cell → ℝ)) (m₀ : Cell → ℝ) (lo hi : L) (s : ℝ) :
    amounts B m₀ (blend lo hi s) = amounts B m₀ lo + s • B (hi - lo) := by
  have he : blend lo hi s = lo + s • (hi - lo) := by
    rw [blend, sub_smul, one_smul, smul_sub]
    abel
  simp only [amounts, he, map_add, map_smul, add_assoc]

theorem phase_amount (B : L →ₗ[ℝ] (Cell → ℝ)) (m₀ : Cell → ℝ) (lo hi : L) (s : ℝ) (k : Cell) :
    amounts B m₀ (blend lo hi s) k =
      (1 - s) * amounts B m₀ lo k + s * amounts B m₀ hi k := by
  exact congrFun (amounts_mix B m₀ lo hi (a := 1 - s) (b := s) (by ring)) k

/-- Either positive endpoint is sufficient at every strictly interior phase progress. -/
theorem wet_inside_phase (B : L →ₗ[ℝ] (Cell → ℝ)) (m₀ : Cell → ℝ) {lo hi : L} {k : Cell}
    (hlo : 0 ≤ amounts B m₀ lo k) (hhi : 0 ≤ amounts B m₀ hi k)
    (wet : 0 < amounts B m₀ lo k ∨ 0 < amounts B m₀ hi k) {s : ℝ} (hs : s ∈ Set.Ioo 0 1) :
    0 < amounts B m₀ (blend lo hi s) k := by
  rw [phase_amount]
  rcases wet with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hs.2) h) (mul_nonneg hs.1.le hhi)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2.le) hlo) (mul_pos hs.1 h)

variable [Fintype Cell]

/-- A cell is active exactly when an incident subsegment carries nonzero transfer.
On a compatible RT₀ layout a zero local field is equivalent to vanishing of all
of its incident traces. -/
def activeCells (incident : Cell → Finset Face) (d : Face → ℝ) : Finset Cell := by
  classical
  exact Finset.univ.filter fun k => ∃ e ∈ incident k, d e ≠ 0

theorem mem_activeCells {incident : Cell → Finset Face} {d : Face → ℝ} {k : Cell} :
    k ∈ activeCells incident d ↔ ∃ e ∈ incident k, d e ≠ 0 := by simp [activeCells]

/-- A physical reconstruction with the stated trace detection property has exactly
the active cells read by the ledger. -/
theorem active_iff_field_ne_zero {J : Type*} [Zero J] {field : J} {incident : Cell → Finset Face}
    {d : Face → ℝ} {k : Cell} (traces : field = 0 ↔ ∀ e ∈ incident k, d e = 0) :
    k ∈ activeCells incident d ↔ field ≠ 0 := by
  classical
  rw [mem_activeCells]
  constructor
  · rintro ⟨e, he, used⟩ hf
    exact used (traces.mp hf e he)
  · intro hf
    by_contra! dry
    exact hf (traces.mpr dry)

/-- Splitting a signed ledger preserves the union of its two face supports. -/
theorem activeCells_add [DecidableEq Cell] {trace : Submodule ℝ (Face → ℝ)} {F u v : Face → ℝ}
    (incident : Cell → Finset Face) (hu : u ∈ signedCone trace F) (hv : v ∈ signedCone trace F) :
    activeCells incident (u + v) = activeCells incident u ∪ activeCells incident v := by
  classical
  have zeroParts (e : Face) (h : (u + v) e = 0) : u e = 0 ∧ v e = 0 := by
    by_cases disabled : F e = 0
    · exact ⟨hu.2.2 e disabled, hv.2.2 e disabled⟩
    change u e + v e = 0 at h
    have prod : F e * u e = 0 := by
      nlinarith only [hu.2.1 e, hv.2.1 e, congrArg (F e * ·) h]
    have uz := (mul_eq_zero.mp prod).resolve_left disabled
    exact ⟨uz, by simpa only [uz, zero_add] using h⟩
  ext k
  rw [Finset.mem_union, mem_activeCells, mem_activeCells, mem_activeCells]
  constructor
  · rintro ⟨e, he, hused⟩
    by_cases h : u e = 0
    · exact Or.inr ⟨e, he, fun hv => hused (by simp [h, hv])⟩
    · exact Or.inl ⟨e, he, h⟩
  · rintro (⟨e, he, h⟩ | ⟨e, he, h⟩)
    · exact ⟨e, he, fun hz => h (zeroParts e hz).1⟩
    · exact ⟨e, he, fun hz => h (zeroParts e hz).2⟩

variable (incident : Cell → Finset Face) (B : (Face → ℝ) →ₗ[ℝ] (Cell → ℝ)) (m₀ : Cell → ℝ)

/-- Positivity of each active amount at every open phase progress. -/
def OpenPhaseWet (lo hi : Face → ℝ) : Prop :=
  ∀ s ∈ Set.Ioo (0 : ℝ) 1, Wet (activeCells incident (hi - lo)) (amounts B m₀ (blend lo hi s))

/-- On a nonnegative phase, the endpoint-sum test is equivalent to open-phase wetness. -/
theorem openPhaseWet_iff {lo hi : Face → ℝ} (hlo : 0 ≤ amounts B m₀ lo) (hhi : 0 ≤ amounts B m₀ hi) :
    OpenPhaseWet incident B m₀ lo hi ↔
      ∀ k ∈ activeCells incident (hi - lo), 0 < amounts B m₀ lo k + amounts B m₀ hi k := by
  constructor
  · intro wet k hk
    have h := wet (1 / 2) (by constructor <;> norm_num) k hk
    rw [phase_amount] at h
    linarith only [h]
  · intro wet s hs k hk
    apply wet_inside_phase B m₀ (hlo k) (hhi k) _ hs
    rcases lt_or_ge 0 (amounts B m₀ lo k) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith only [wet k hk, h])

/-- One wet intermediate state works for both transfers, even when their supports differ. -/
theorem openPhases_of_split {trace : Submodule ℝ (Face → ℝ)} {F lo hi y : Face → ℝ}
    (admitted : y ∈ slice trace F B m₀ lo hi) (hlo : 0 ≤ amounts B m₀ lo)
    (hhi : 0 ≤ amounts B m₀ hi) (wet : Wet (activeCells incident (hi - lo)) (amounts B m₀ y)) :
    OpenPhaseWet incident B m₀ lo y ∧ OpenPhaseWet incident B m₀ y hi := by
  classical
  have parts := activeCells_add incident admitted.1 admitted.2.1
  rw [show (y - lo) + (hi - y) = hi - lo by abel] at parts
  constructor
  · apply (openPhaseWet_iff incident B m₀ hlo admitted.2.2).2
    intro k hk
    exact add_pos_of_nonneg_of_pos (hlo k) (wet k (parts ▸ Finset.mem_union_left _ hk))
  · apply (openPhaseWet_iff incident B m₀ admitted.2.2 hhi).2
    intro k hk
    exact add_pos_of_pos_of_nonneg (wet k (parts ▸ Finset.mem_union_right _ hk)) (hhi k)

/-- With prescribed outer amounts and total, individual witnesses for the used cells
are equivalent to an admissible split with a simultaneous wet state and two wet open phases. -/
theorem two_phase_admission {trace : Submodule ℝ (Face → ℝ)} {F : Face → ℝ}
    (ledger : F ∈ signedCone trace F) (start : 0 ≤ m₀) (finish : 0 ≤ amounts B m₀ F) :
    (∀ k ∈ activeCells incident F, ∃ y ∈ slice trace F B m₀ 0 F, 0 < amounts B m₀ y k) ↔
      ∃ y ∈ slice trace F B m₀ 0 F, Wet (activeCells incident F) (amounts B m₀ y) ∧
        OpenPhaseWet incident B m₀ 0 y ∧ OpenPhaseWet incident B m₀ y F := by
  have init : 0 ≤ amounts B m₀ 0 := by simpa only [amounts_zero] using start
  have emptyPrefix : (0 : Face → ℝ) ∈ slice trace F B m₀ 0 F :=
    ⟨by simpa only [sub_zero] using zero_mem_signedCone trace F, by simpa only [sub_zero] using ledger, init⟩
  have avg := exists_wet_iff_each B m₀ (activeCells incident F) (convex_slice trace F B m₀ 0 F)
    ⟨0, emptyPrefix⟩ fun _ hy => hy.2.2
  constructor
  · intro each
    obtain ⟨y, hy, wet⟩ := avg.mpr each
    exact ⟨y, hy, wet, openPhases_of_split incident B m₀ hy init finish (by simpa only [sub_zero] using wet)⟩
  · rintro ⟨y, hy, wet, _⟩
    exact avg.mp ⟨y, hy, wet⟩

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.WetStates
