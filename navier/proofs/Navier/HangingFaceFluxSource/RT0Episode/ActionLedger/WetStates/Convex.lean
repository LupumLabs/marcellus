import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Convex admissibility and simultaneous wetness for signed face-transfer ledgers.
All amounts and trace constraints refer to the same cumulative face vector. -/

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.WetStates

noncomputable section

variable {Face Cell L : Type*} [AddCommGroup L] [Module ℝ L]

/-- Amounts at a cumulative ledger, including the supplied initial amounts. -/
def amounts (B : L →ₗ[ℝ] (Cell → ℝ)) (m₀ : Cell → ℝ) (y : L) : Cell → ℝ := m₀ + B y

/-- Strict positivity on the specified finite active set. -/
def Wet (active : Finset Cell) (m : Cell → ℝ) : Prop := ∀ k ∈ active, 0 < m k

theorem amounts_mix (B : L →ₗ[ℝ] (Cell → ℝ)) (m₀ : Cell → ℝ) (u v : L)
    {a b : ℝ} (hab : a + b = 1) :
    amounts B m₀ (a • u + b • v) = a • amounts B m₀ u + b • amounts B m₀ v := by
  ext k
  simp only [amounts, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -(m₀ k) * hab

/-- A separate feasible realization wet at each active cell yields one common wet
realization. The nonempty-feasibility premise handles the empty active set. -/
theorem exists_wet_iff_each (B : L →ₗ[ℝ] (Cell → ℝ)) (m₀ : Cell → ℝ)
    (active : Finset Cell) {S : Set L} (convex : Convex ℝ S) (feasible : S.Nonempty)
    (nonnegative : ∀ y ∈ S, 0 ≤ amounts B m₀ y) :
    (∃ y ∈ S, Wet active (amounts B m₀ y)) ↔
      ∀ k ∈ active, ∃ y ∈ S, 0 < amounts B m₀ y k := by
  classical
  constructor
  · rintro ⟨y, hy, wet⟩ k hk
    exact ⟨y, hy, wet k hk⟩
  intro each
  rcases active.eq_empty_or_nonempty with rfl | hactive
  · obtain ⟨y, hy⟩ := feasible
    exact ⟨y, hy, by simp [Wet]⟩
  have pick (j : active) : ∃ y ∈ S, 0 < amounts B m₀ y j := each j j.property
  choose z hz wet using pick
  let w : ℝ := (active.card : ℝ)⁻¹
  have hcard : 0 < (active.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hactive
  have hw : 0 < w := inv_pos.mpr hcard
  have total : ∑ _ : active, w = 1 := by simp [w, hcard.ne']
  let y := ∑ j : active, w • z j
  refine ⟨y, convex.sum_mem (fun _ _ => hw.le) total (fun j _ => hz j), ?_⟩
  intro k hk
  have avg : amounts B m₀ y k = ∑ j : active, w * amounts B m₀ (z j) k := by
    have hconst : ∑ _ : active, w * m₀ k = m₀ k := by rw [← Finset.sum_mul, total, one_mul]
    simp only [amounts, y, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_add, Finset.sum_add_distrib, hconst]
  rw [avg]
  exact Finset.sum_pos' (fun j _ => mul_nonneg hw.le (nonnegative _ (hz j) k))
    ⟨⟨k, hk⟩, Finset.mem_univ _, mul_pos hw (wet ⟨k, hk⟩)⟩

/-- Homogeneous trace equations, the sign of every submitted face total, and an
exact zero requirement on every disabled face. The trace space may be given as
the kernel of the whole-side normal-density comparison matrix. -/
def signedCone (trace : Submodule ℝ (Face → ℝ)) (F : Face → ℝ) : Set (Face → ℝ) :=
  {d | d ∈ trace ∧ (∀ e, 0 ≤ F e * d e) ∧ ∀ e, F e = 0 → d e = 0}

theorem zero_mem_signedCone (trace : Submodule ℝ (Face → ℝ)) (F : Face → ℝ) :
    0 ∈ signedCone trace F :=
  ⟨trace.zero_mem, fun e => by simp, fun _ _ => rfl⟩

theorem convex_signedCone (trace : Submodule ℝ (Face → ℝ)) (F : Face → ℝ) :
    Convex ℝ (signedCone trace F) := by
  intro x hx y hy a b ha hb _
  refine ⟨trace.add_mem (trace.smul_mem _ hx.1) (trace.smul_mem _ hy.1), ?_, ?_⟩
  · intro e
    change 0 ≤ F e * (a * x e + b * y e)
    nlinarith only [mul_nonneg ha (hx.2.1 e), mul_nonneg hb (hy.2.1 e)]
  · intro e he
    change a * x e + b * y e = 0
    rw [hx.2.2 e he, hy.2.2 e he]
    ring

/-- A cumulative intermediate state between the specified ledgers. Both portions
satisfy the signed trace cone and all intermediate cell amounts are nonnegative. -/
def slice (trace : Submodule ℝ (Face → ℝ)) (F : Face → ℝ)
    (B : (Face → ℝ) →ₗ[ℝ] (Cell → ℝ)) (m₀ : Cell → ℝ) (lo hi : Face → ℝ) :
    Set (Face → ℝ) :=
  {y | y - lo ∈ signedCone trace F ∧ hi - y ∈ signedCone trace F ∧ 0 ≤ amounts B m₀ y}

theorem convex_slice (trace : Submodule ℝ (Face → ℝ)) (F : Face → ℝ)
    (B : (Face → ℝ) →ₗ[ℝ] (Cell → ℝ)) (m₀ : Cell → ℝ) (lo hi : Face → ℝ) :
    Convex ℝ (slice trace F B m₀ lo hi) := by
  intro u hu v hv a b ha hb hab
  have lower : (a • u + b • v) - lo = a • (u - lo) + b • (v - lo) := by
    ext e
    change a * u e + b * v e - lo e = a * (u e - lo e) + b * (v e - lo e)
    linear_combination lo e * hab
  have upper : hi - (a • u + b • v) = a • (hi - u) + b • (hi - v) := by
    ext e
    change hi e - (a * u e + b * v e) = a * (hi e - u e) + b * (hi e - v e)
    linear_combination -(hi e) * hab
  refine ⟨lower ▸ convex_signedCone trace F hu.1 hv.1 ha hb hab,
    upper ▸ convex_signedCone trace F hu.2.1 hv.2.1 ha hb hab, ?_⟩
  rw [amounts_mix B m₀ u v hab]
  intro k
  exact add_nonneg (mul_nonneg ha (hu.2.2 k)) (mul_nonneg hb (hv.2.2 k))

/-- The strict guard bound is an affine half-space on cumulative ledgers. -/
theorem convex_below (B : L →ₗ[ℝ] (Cell → ℝ)) (m₀ : Cell → ℝ) (g : Cell) (θ : ℝ) :
    Convex ℝ {y | amounts B m₀ y g < θ} := by
  intro u hu v hv a b ha hb hab
  change amounts B m₀ (a • u + b • v) g < θ
  rw [amounts_mix B m₀ u v hab]
  exact (convex_Iio θ : Convex ℝ (Set.Iio θ)) hu hv ha hb hab

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.WetStates
