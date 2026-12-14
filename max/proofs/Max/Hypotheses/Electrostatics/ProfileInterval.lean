import Max.Hypotheses.Electrostatics.ProfileExtrema
import Max.Hypotheses.Electrostatics.ProfileLevels
import Max.Hypotheses.Electrostatics.ProfilePairs
import Max.Hypotheses.Electrostatics.SeventhSite

/-! # Which center charges give infinitely many equilibria?

Ordinary zeros are finite. The exceptional locus is an exact level set,
whose two endpoint fibers are finite by the critical point theorem.
-/

namespace Max.Hypotheses.Electrostatics.ProfilePairs

open FourCaps

set_option autoImplicit false
noncomputable section

variable {b : Fin 3 → Point} {A : Fin 3 → ℝ}

theorem exceptional_set (hb : LinearIndependent ℝ b) (hu : ∀ i, ‖b i‖ < 1)
    (hA : ∀ i, A i ≠ 0) (h : ℝ) :
    {x | Exceptional (sites b) (charges b A h) x} =
      {x | x ∈ Metric.sphere 0 1 ∧ profile b A x = -h} := by
  ext x
  simp [exceptional_iff hb hu hA]

/-- For nonzero center charges the criterion applies to all field zeros.
The exceptional criterion also handles the auxiliary zero center. -/
theorem interval (hb : LinearIndependent ℝ b) (hu : ∀ i, ‖b i‖ < 1) (hA : ∀ i, A i ≠ 0) :
    ∃ p ∈ Metric.sphere (0 : Point) 1, ∃ q ∈ Metric.sphere (0 : Point) 1,
      IsMinOn (profile b A) (Metric.sphere 0 1) p ∧
      IsMaxOn (profile b A) (Metric.sphere 0 1) q ∧
      profile b A p < profile b A q ∧
      (∀ h, {x | Exceptional (sites b) (charges b A h) x}.Infinite ↔
        h ∈ Set.Ioo (-profile b A q) (-profile b A p)) ∧
      ∀ h, h ≠ 0 → ({x | Equilibrium (sites b) (charges b A h) x}.Infinite ↔
        h ∈ Set.Ioo (-profile b A q) (-profile b A p)) := by
  obtain ⟨p, hp, q, hq, lo, hi, lt, levels⟩ := ProfileLevels.exists_interval
    (ProfileCritical.continuous hu A) (ProfileCritical.finite_extrema hb hu hA)
  have test (h : ℝ) : {x | Exceptional (sites b) (charges b A h) x}.Infinite ↔
      h ∈ Set.Ioo (-profile b A q) (-profile b A p) := by
    rw [exceptional_set hb hu hA, levels, Set.mem_Ioo]
    constructor <;> rintro ⟨l, u⟩ <;> constructor <;> linarith
  refine ⟨p, hp, q, hq, lo, hi, lt, test, fun h hh => ?_⟩
  exact (Ordinary.infinite_all_iff (sites_injective hb hu)
    (charges_ne_zero hb hu hA hh)).trans (test h)

def six (b : Fin 3 → Point) := sites b ∘ some
def original (b : Fin 3 → Point) (A : Fin 3 → ℝ) := charges b A 0 ∘ some

theorem unchanged (b : Fin 3 → Point) (A : Fin 3 → ℝ) (h : ℝ) (i : Fin 3 × Bool) :
    charges b A h (some i) = original b A i := by
  rcases i with ⟨i, _ | _⟩ <;> rfl

/-- Both signs work without retuning any old charge. -/
theorem small_center (hb : LinearIndependent ℝ b) (hu : ∀ i, ‖b i‖ < 1)
    (hA : ∀ i, A i ≠ 0) (old : {x | Exceptional (six b) (original b A) x}.Infinite) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ h, h ≠ 0 → |h| < ε →
      {x | Equilibrium (sites b) (charges b A h) x}.Infinite := by
  have zero : {x | Exceptional (sites b) (charges b A 0) x}.Infinite := by
    apply (old.sdiff (Set.finite_singleton 0)).mono
    rintro x ⟨⟨⟨away, field0⟩, sum0⟩, ne⟩
    have center : weight (sites b) (charges b A 0) x none = 0 := by simp [weight, charges]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro (_ | i)
      · exact ne
      · exact away i
    · rw [field, Fintype.sum_option]
      rw [center, zero_smul, zero_add]
      exact field0
    · rw [Fintype.sum_option]
      rw [center, zero_add]
      exact sum0
  obtain ⟨p, _, q, _, _, _, _, test, all⟩ := interval hb hu hA
  obtain ⟨lo, hi⟩ := (test 0).mp zero
  refine ⟨min (profile b A q) (-profile b A p), lt_min (by linarith) hi, fun h hh hε =>
    (all h hh).mpr ?_⟩
  rw [lt_min_iff, abs_lt, abs_lt] at hε
  exact ⟨hε.1.1, hε.2.2⟩

theorem six_spanning (hb : LinearIndependent ℝ b) (hu : ∀ i, ‖b i‖ < 1) :
    affineSpan ℝ (Set.range (six b)) = ⊤ := by
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial ℝ Point Point]
  apply top_unique
  rw [← (inside_independent hb).span_eq_top_of_card_eq_finrank (by simp [Point]), Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have diff := vsub_mem_vectorSpan ℝ (Set.mem_range_self (f := six b) (i, false))
    (Set.mem_range_self (f := six b) (i, true))
  change inside (b i) - outside (b i) ∈ _ at diff
  rw [outside_eq] at diff
  have hr : 1 < (‖inside (b i)‖ ^ 2)⁻¹ := by
    rw [← inv_pow, ← outside_norm]
    nlinarith [outside_gt (hb.ne_zero i) (hu i)]
  apply (Submodule.smul_mem_iff _ (sub_ne_zero.mpr hr.ne)).mp
  rw [sub_smul, one_smul]
  exact diff

/-- Even with arbitrary retuning, the center is the unique
possible new location for these six sites. -/
theorem extension_locations (hb : LinearIndependent ℝ b) (hu : ∀ i, ‖b i‖ < 1)
    (hA : ∀ i, A i ≠ 0) (old : {x | Exceptional (six b) (original b A) x}.Infinite) :
    extensionSites (six b) = {0} := by
  obtain ⟨ε, he, works⟩ := small_center hb hu hA old
  have hh := (half_pos he).ne'
  have mem : (0 : Point) ∈ extensionSites (six b) := by
    refine ⟨?_, charges b A (ε / 2), charges_ne_zero hb hu hA hh, ?_⟩
    · rintro ⟨i, hi⟩
      have eq := sites_injective hb hu (show sites b (some i) = sites b none from hi)
      cases eq
    · have eq : (fun i : Site => i.elim 0 (six b)) = sites b := by
        funext i
        cases i <;> rfl
      rw [eq]
      exact works _ hh (by rw [abs_of_pos (half_pos he)]; exact half_lt_self he)
  have unique := extensionSites_subsingleton (p := six b) (q := original b A) (by simp) (by simp [Point])
    ((sites_injective hb hu).comp (Option.some_injective _))
    (fun i h => charges_ne_zero hb hu hA hh (some i) ((unchanged b A (ε/2) i).trans h))
    (six_spanning hb hu) old
  exact Set.Subset.antisymm (fun _ hx => unique hx mem) (Set.singleton_subset_iff.mpr mem)

end
end Max.Hypotheses.Electrostatics.ProfilePairs
