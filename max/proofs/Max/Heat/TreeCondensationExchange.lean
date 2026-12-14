import Max.Heat.PatchWorkExchange
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Work exchange at a hub with many participants

At fixed traces, participant `i` can vary its work inside its zero-trace work image `U i`
(`PatchWorkExchange.zeroTraceWork`). Allocations keeping the total fixed form the kernel of
the sum map on `Π i, U i`. Participants are the children of a hub, and the hub itself.

Ledger:
* H4 refuted: `not_rows_bound`. Three participants on one work row have a two-dimensional
  exchange.
* Strong H4 refuted: `not_seam_bound`. With zero-width seams, `k` participants on `r` rows
  have exchange dimension `(k - 1) r`.
* H4' corrected: `allocation_deviations_iff_pi` characterizes the fixed-trace allocations,
  `exchange_finrank_pi` gives the dimension `Σ dim U i - dim (⨆ U i)`, and
  `exchange_finrank_le` bounds it by `(k - 1) dim W`, sharp by `exchange_family`.
-/

namespace Max.TreeCondensation.Exchange

open PatchWorkExchange

set_option autoImplicit false

variable {R W : Type*} [Field R] [AddCommGroup W] [Module R W] {ι : Type*} [Fintype ι]

/-- Total of the participants' work variations. -/
def workSumPi (U : ι → Submodule R W) : ((i : ι) → U i) →ₗ[R] W :=
  ∑ i, (U i).subtype.comp (LinearMap.proj i)

theorem workSumPi_apply (U : ι → Submodule R W) (d : (i : ι) → U i) :
    workSumPi U d = ∑ i, (d i : W) := by
  simp [workSumPi]

theorem range_workSumPi (U : ι → Submodule R W) :
    LinearMap.range (workSumPi U) = ⨆ i, U i := by
  classical
  apply le_antisymm
  · rintro _ ⟨d, rfl⟩
    rw [workSumPi_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i (d i).property
  · refine iSup_le fun i u hu => ⟨Pi.single i ⟨u, hu⟩, ?_⟩
    rw [workSumPi_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp

/-- H4' corrected: the exchange has dimension `Σ dim U i - dim (⨆ U i)`. -/
theorem exchange_finrank_pi [FiniteDimensional R W] (U : ι → Submodule R W) :
    Module.finrank R (LinearMap.ker (workSumPi U)) =
      ∑ i, Module.finrank R (U i) - Module.finrank R (⨆ i, U i : Submodule R W) := by
  have nullity := LinearMap.finrank_range_add_finrank_ker (workSumPi U)
  rw [range_workSumPi, Module.finrank_pi_fintype] at nullity
  omega

/-- H4' corrected: at most `(k - 1) dim W` for `k` participants. -/
theorem exchange_finrank_le [FiniteDimensional R W] (U : ι → Submodule R W) :
    Module.finrank R (LinearMap.ker (workSumPi U)) ≤
      (Fintype.card ι - 1) * Module.finrank R W := by
  classical
  rw [exchange_finrank_pi]
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simp
  have top : Module.finrank R (U i₀) ≤ Module.finrank R (⨆ i, U i : Submodule R W) :=
    Submodule.finrank_mono (le_iSup U i₀)
  have rest : ∑ i ∈ Finset.univ.erase i₀, Module.finrank R (U i) ≤
      (Finset.univ.erase i₀).card • Module.finrank R W :=
    Finset.sum_le_card_nsmul _ _ _ fun i _ => Submodule.finrank_le (U i)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, smul_eq_mul] at rest
  omega

/-- Every participant reaching all work rows gives exchange dimension `(k - 1) r`. -/
theorem exchange_family (k r : ℕ) :
    Module.finrank ℚ (LinearMap.ker (workSumPi fun _ : Fin k => (⊤ : Submodule ℚ (Fin r → ℚ)))) =
      (k - 1) * r := by
  rw [exchange_finrank_pi]
  simp only [finrank_top, Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  rcases k with _ | k
  · simp
  · rw [iSup_const, finrank_top, Module.finrank_fin_fun]
    rw [Nat.add_sub_cancel, Nat.succ_mul, Nat.add_sub_cancel]

/-- H4 refuted. Three participants on one work row exchange in two dimensions. -/
theorem not_rows_bound :
    ¬ ∀ U : Fin 3 → Submodule ℚ (Fin 1 → ℚ),
      Module.finrank ℚ (LinearMap.ker (workSumPi U)) ≤ Module.finrank ℚ (Fin 1 → ℚ) := by
  intro h
  have := h fun _ => ⊤
  rw [exchange_family, Module.finrank_fin_fun] at this
  omega

/-- Strong H4 refuted. Identity work behind a zero-width seam reaches every row, so `k`
participants on `r` rows exchange in `(k - 1) r` dimensions at seam width `0`. -/
theorem not_seam_bound (k r : ℕ) :
    let U := fun _ : Fin k =>
      zeroTraceWork (0 : (Fin r → ℚ) →ₗ[ℚ] (Fin 0 → ℚ)) (LinearMap.id : (Fin r → ℚ) →ₗ[ℚ] _)
    Module.finrank ℚ (LinearMap.ker (workSumPi U)) = (k - 1) * r ∧
      Module.finrank ℚ (Fin 0 → ℚ) = 0 := by
  intro U
  have hU : U = fun _ => ⊤ := by
    funext i
    simp [U, zeroTraceWork]
  refine ⟨?_, Module.finrank_fin_fun ℚ⟩
  rw [hU, exchange_family]

section FixedTraces

variable {V T : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
  [∀ i, AddCommGroup (T i)] [∀ i, Module R (T i)]
  (trace : (i : ι) → V i →ₗ[R] T i) (work : (i : ι) → V i →ₗ[R] W)
  (anchor : (i : ι) → V i) (b : W)

/-- H4' corrected. About feasible anchors, the fixed-trace allocations are exactly the kernel
of the sum map on the zero-trace work images. -/
theorem allocation_deviations_iff_pi (hanchor : ∑ i, work i (anchor i) = b) (d : ι → W) :
    ((∀ i, ∃ x, trace i x = trace i (anchor i) ∧ work i x = work i (anchor i) + d i) ∧
      ∑ i, (work i (anchor i) + d i) = b) ↔
    ∃ δ : LinearMap.ker (workSumPi fun i => zeroTraceWork (trace i) (work i)),
      ∀ i, (δ.1 i : W) = d i := by
  have mem (i : ι) : (∃ x, trace i x = trace i (anchor i) ∧ work i x = work i (anchor i) + d i) ↔
      d i ∈ zeroTraceWork (trace i) (work i) := by
    constructor
    · rintro ⟨x, ht, hw⟩
      exact ⟨x - anchor i, LinearMap.mem_ker.mpr (by rw [map_sub, ht, sub_self]),
        by rw [map_sub, hw, add_sub_cancel_left]⟩
    · rintro ⟨k, hk, hw⟩
      exact ⟨anchor i + k, by rw [map_add, LinearMap.mem_ker.mp hk, add_zero],
        by rw [map_add, hw]⟩
  have total : ∑ i, (work i (anchor i) + d i) = b ↔ ∑ i, d i = 0 := by
    rw [Finset.sum_add_distrib, hanchor, add_eq_left]
  simp only [mem, total]
  constructor
  · rintro ⟨hd, hsum⟩
    exact ⟨⟨fun i => ⟨d i, hd i⟩, by rw [LinearMap.mem_ker, workSumPi_apply]; exact hsum⟩,
      fun i => rfl⟩
  · rintro ⟨δ, hδ⟩
    refine ⟨fun i => hδ i ▸ (δ.1 i).property, ?_⟩
    have := LinearMap.mem_ker.mp δ.property
    rw [workSumPi_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => (hδ i).symm

end FixedTraces

end Max.TreeCondensation.Exchange

/-- info: 'Max.TreeCondensation.Exchange.exchange_finrank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Exchange.exchange_finrank_le

/-- info: 'Max.TreeCondensation.Exchange.not_rows_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Exchange.not_rows_bound

/-- info: 'Max.TreeCondensation.Exchange.not_seam_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Exchange.not_seam_bound

/-- info: 'Max.TreeCondensation.Exchange.allocation_deviations_iff_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Exchange.allocation_deviations_iff_pi
