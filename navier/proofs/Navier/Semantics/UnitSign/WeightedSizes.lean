import Navier.Semantics.UnitSign.WeightedSizes.Scale
import Navier.Semantics.UnitSign.WeightedSizes.Corrections
import Navier.Semantics.UnitSign.WeightedSizes.TangentReplay
import Navier.Semantics.UnitSign.WeightedSizes.EndpointExact
import Navier.Semantics.UnitSign.WeightedSizes.Count
import Navier.Semantics.UnitSign.DepthLower

/-! Coefficient sizes, replay capacity, and square counts for weighted-square certificates.

Helpers in `WeightedSizes/`: `Basic` (size notions: `normSq`, `trace`, `height`), `Tangent` (S1),
`Scale` (S2), `Corrections` (S6), `Replay` (S4), `TangentReplay` (S1 with S4), `Endpoint` and
`EndpointExact` (S5), `Count` (S7). This file joins S1, S2 and S4 with the landed dyadic lower
bounds on the dip family (S3). -/

namespace Navier.Semantics.UnitSign

open Polynomial WeightedSizes

set_option autoImplicit false

/-- S3, two-sided comparison on the dip family `X^n + (a X - 1)^2`, `n ≥ 3`, `a ≥ 3` odd.
Weighted: an integral `Positive` certificate with scale `2 a^n`, square `1`, exactly
`3n/2` or `(3n + 5)/2` weighted squares (each `c₀ X^i + c₁ X^(i+1)`), every certificate
integer of absolute value `≤ 2 a^n`, and every partial sum of the schoolbook replay of its core,
in any order, of absolute value `≤ 1 + 12 a^n (a² + 1)`; every integral `Positive`-shape
certificate has scale `> a^n`. Dyadic: every valid certificate has `a^n ≤ 3 R^2 4^(L - 1)` for
its formal degree `R` and leaf count `L`, and `2 a^n ≤ 2^(n + 2 (L - 1))` at the native
degree. -/
theorem weighted_dip_separation {n a : ℕ} (hn : 3 ≤ n) (ha : 3 ≤ a) (hodd : Odd a) :
    (∃ c : IntWeightedCertificate, c.Valid (X ^ n + (C (a : ℤ) * X - 1) ^ 2) ∧
        0 < c.offset ∧ c.alpha = 0 ∧ c.beta = 0 ∧ c.square = 1 ∧
        c.scale = 2 * (a : ℤ) ^ n ∧ 2 * (c.first.length + c.second.length) = 3 * n + 5 * (n % 2) ∧
        (∀ e ∈ c.first ++ c.second, ∃ i : ℕ, ∃ c₀ c₁ : ℤ,
          e.2 = C c₀ * X ^ i + C c₁ * X ^ (i + 1)) ∧
        c.height = 2 * a ^ n ∧
        ∀ (k : ℕ) (l : List ℤ), l.Subperm (replayTerms n c.offset c.first c.second k) →
          |l.sum| ≤ 1 + 12 * (a : ℤ) ^ n * ((a : ℤ) ^ 2 + 1)) ∧
    (∀ c : IntWeightedCertificate, c.Valid (X ^ n + (C (a : ℤ) * X - 1) ^ 2) →
        0 < c.offset → c.alpha = 0 → c.beta = 0 → c.square.natDegree = 0 →
        (a : ℤ) ^ n < c.scale) ∧
    (∀ c : Certificate, c.Valid (X ^ n + (C (a : ℚ) * X - 1) ^ 2) →
        a ^ n ≤ 3 * c.degree ^ 2 * 4 ^ (c.leaves.length - 1) ∧
        (c.degree = c.cofactor.natDegree → 2 * a ^ n ≤ 2 ^ (n + 2 * (c.leaves.length - 1)))) := by
  refine ⟨?_, fun c hc hE hα hβ hS => weighted_dip_scale_lower (by omega) (by omega) hc
    ⟨hE, hα, hβ, hS⟩, fun c hc => ⟨?_, fun hnat => ?_⟩⟩
  · refine ⟨tangentCertificate n a, tangentCertificate_valid (by omega) (by omega), one_pos, rfl,
      rfl, rfl, rfl, tangent_length n a (by omega), fun e he => ?_,
      tangentCertificate_height (by omega) (by omega),
      fun k l hl => weighted_dip_replay (by omega) (by omega) k l hl⟩
    obtain ⟨i, c₀, c₁, h, -⟩ := tangent_squares (n := n) (a := a) (by omega) (by omega) e he
    exact ⟨i, c₀, c₁, h⟩
  · obtain ⟨-, l, hl, hpow, hlen⟩ := dip_certificate_elevated hn ha hodd hc
    exact hpow.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega)))
  · obtain ⟨-, l, hl, hpow, -, hlen⟩ := dip_certificate_native hn ha hodd hc hnat
    exact hpow.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.weighted_dip_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_dip_separation
