import Mhd.Frontiers.RankOneKypThreshold
import Mhd.Frontiers.RankOneKypInteriorExclusion

/-! Cost saturation and coupled diagonal bounds shared by both replay proofs. -/

namespace Mhd.RankOneKypCapped

open RankOneKypSparseLift RankOneKypCostSaturation RankOneKypInteriorExclusion
open RankOneKypLowerCertificates RankOneKypTailBounds

noncomputable section

variable {s : ScaledStorage} {a b ρ C r γ : ℝ}

def gamma (C ρ : ℝ) := 120 * ρ * (7 - 5 * ρ) / C

/-- Keep the cost constraint even at a zero penalty. The fixed dual has a separate ceiling. -/
structure Candidate (C : ℝ) (s : ScaledStorage) (a b ρ : ℝ) : Prop where
  pos : 0 < C
  tests : s.tests a b 1 (gamma C ρ) ∧ s.tests a b ρ (gamma C ρ)
  cost : 300 * ρ * (ρ * (s.Z ^ 2 + s.V ^ 2) + 2 * s.T ^ 2) ≤ C
  dual : C ≤ 201 → InRotationSquare a b → ρ ≤ 103 / 100 → False

theorem candidate_of_outer {p : ReducedPoint} (ho : OuterFeasible p)
    (ha : p.A = p.W * a) (hb : p.B = p.W * b) (hc : p.cost ≤ C) :
    Candidate C (ScaledStorage.encode p) a b p.ρ := by
  have hs := saturate (C := C) (lift_outer ho ha hb) (by rwa [← RankOneKypCostSaturation.cost_eq])
  have hk := coefficient_pos ho.rho_one_le ho.rho_lt
  have hp := (mul_pos hk (sq_pos_of_pos ho.W_pos)).trans_le
    (show coefficient p.ρ * p.W ^ 2 ≤ C by rwa [← RankOneKypCostSaturation.cost_eq])
  refine ⟨hp, ?_, ho.cost_lower.trans hc, ?_⟩
  · have he : 15 / 4 / (C / coefficient p.ρ) = gamma C p.ρ := by
      rw [div_div_eq_mul_div]
      unfold gamma coefficient
      ring
    rw [← he, ← ScaledStorage.lifted_iff_tests hs.scale_pos,
      ← ScaledStorage.lifted_iff_tests hs.scale_pos]
    exact ⟨hs.first, hs.second⟩
  · intro hcap hsq hu
    exact (hc.trans hcap).not_gt (cost_gt_of_endpoint ha hb hsq
      ⟨ho.diag_one, ho.det14_one, ho.det23_one⟩ ho.rho_one_le hu (by norm_num) (by norm_num))

/-- Clear each entry by C · 10000⁴ / 40. Storage products already carry 10000². -/
def factor (C : ℝ) := 250000000000000 * C
def weight (C ρ : ℝ) := 2500000 * C * gamma C ρ

theorem factor_pos (hc : 0 < C) : 0 < factor C := mul_pos (by norm_num) hc

theorem weight_eq (hc : 0 < C) : weight C ρ = 300000000 * ρ * (7 - 5 * ρ) := by
  unfold weight gamma
  field_simp
  ring

def topSum (s : ScaledStorage) (r γ : ℝ) := 4 * r * s.Z - 2 - γ * (s.Z ^ 2 + s.V ^ 2)
def bottomSum (s : ScaledStorage) (r γ : ℝ) := 14 / 5 - 4 * r * s.Z - 2 * γ * s.T ^ 2

structure Bounded (m : Block) (s : ScaledStorage) (r γ : ℝ) : Prop where
  passes : m.passes γ
  top : m.d₁ - γ * m.u ^ 2 ≤ topSum s r γ
  bottom : m.d₂ - γ * m.v ^ 2 ≤ bottomSum s r γ

/-- Adding corresponding diagonals cancels aX and bT. The other block's
nonnegative diagonal makes each sum an upper bound. -/
theorem both (ht : s.tests a b r γ) :
    Bounded (s.block14 a b r) s r γ ∧ Bounded (s.block23 a b r) s r γ := by
  refine ⟨⟨ht.1, ?_, ?_⟩, ⟨ht.2, ?_, ?_⟩⟩
  all_goals
    simp only [ScaledStorage.tests, ScaledStorage.block14, ScaledStorage.block23,
      Block.passes, topSum, bottomSum] at ht ⊢
    linarith only [ht.1.1, ht.1.2.1, ht.2.1, ht.2.2.1]

theorem Bounded.scaled {m : Block} (hm : Bounded m s r γ) (hc : 0 < C) :
    0 ≤ factor C * (m.d₁ - γ * m.u ^ 2) ∧ 0 ≤ factor C * (m.d₂ - γ * m.v ^ 2) ∧
    0 ≤ factor C * (m.d₁ - γ * m.u ^ 2) * (factor C * (m.d₂ - γ * m.v ^ 2)) -
      (factor C * (m.off - γ * m.u * m.v)) ^ 2 := by
  obtain ⟨h₁, h₂, hd⟩ := (m.passes_iff γ).mp hm.passes
  have hf := (factor_pos hc).le
  refine ⟨mul_nonneg hf h₁, mul_nonneg hf h₂, ?_⟩
  linarith only [mul_nonneg (sq_nonneg (factor C)) hd]

end
end Mhd.RankOneKypCapped
