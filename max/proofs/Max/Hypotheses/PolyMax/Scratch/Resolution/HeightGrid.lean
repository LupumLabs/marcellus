import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightExponent
import Max.Hypotheses.PolyMax.Challenge.Height.Representative

/-! # A smaller common grid for the signed count spectrum

The grid meets every open label locally constant on the regular
nonneutral locus. In particular it meets a chamber attaining the
maximal equilibrium count at the original signing. Its denominator
has double logarithm at most 60 n² + 8 n ⌈log₂ n⌉ + 80 n + 16.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightGrid

open Height Sampling Challenge.Chamber HeightPolynomial HeightExponent Filter Topology

set_option autoImplicit false
noncomputable section

def denominator (n : ℕ) := mesh (4*n) (D n) (B n) (cost n)

theorem positive (n : ℕ) : 0 < denominator n := Nat.succ_pos _

theorem bound (n : ℕ) : denominator n ≤ 2 ^ (2 ^ power n) := by
  have low : 4*n * D n ≤ cost n := by
    rw [mul_comm, cost, HeightSharp.cost]
    exact Nat.mul_le_mul (by omega)
      ((Nat.le_mul_of_pos_left _ (show 0 < radix n by unfold radix; omega)).trans
        Nat.lt_two_pow_self.le)
  have h : B n + D n + 2 ≤ cost n :=
    (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  change 4*n * D n * 2^B n * 2^cost n + 1 ≤ _
  calc
    _ ≤ 2^cost n * 2^cost n * 2^cost n + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (low.trans Nat.lt_two_pow_self.le) (Nat.pow_le_pow_right (by decide) (by omega)))) _
    _ ≤ 2^cost n * 2^cost n * 2^cost n * 2 := by
      have : 0 < 2^cost n * 2^cost n * 2^cost n := by positivity
      omega
    _ = 2 ^ (cost n + cost n + cost n + 1) := by rw [pow_succ, pow_add, pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) ((show _ ≤ 4*cost n by omega).trans
      (HeightExponent.bound n))

variable {n : ℕ} {η : Slot n → ℝ}

theorem sample (hn : 0 < n) {U : (Slot n → ℝ) → Prop}
    (stable : ∀ z, AllGood z → ∀ᶠ w in 𝓝 z, U w ↔ U z)
    (inside : ‖η‖ < 1) (near : ∀ᶠ z in 𝓝 η, U z) :
    ∃ p : Slot n → ℤ, (∀ j, (p j).natAbs ≤ denominator n) ∧
      ‖grid p (denominator n)‖ < 1 ∧ AllGood (grid p (denominator n)) ∧
      U (grid p (denominator n)) := by
  obtain ⟨P, ne, deg, size, good⟩ := HeightPolynomial.polynomial hn
  have rel : ∀ F : Poly (Slot n), F.totalDegree ≤ D n → weight F ≤ 2 ^ B n →
      Peak.Relation F (cost n) := by
    intro F d b
    have h := HeightSharp.dependence (degree n) (Peak.family_degree d) (Peak.family_weight d b)
    rw [card_slot] at h
    exact h
  obtain ⟨p, bd, inner, live, ok⟩ := sample_open_of_relation rel ne deg size
    (fun z hz => stable z (good z hz)) inside near
  simp only [card_slot] at bd inner live ok
  exact ⟨p, bd, inner, good _ live, ok⟩

theorem record (hn : 0 < n) :
    ∃ p : Slot n → ℤ, (∀ j, (p j).natAbs ≤ denominator n) ∧
      ‖grid p (denominator n)‖ < 1 ∧ AllGood (grid p (denominator n)) ∧
      Record (grid p (denominator n)) := by
  obtain ⟨z, inside, g, r⟩ := exists_record hn
  exact sample hn (fun _ h => h.good.stable) inside (g.stable.mono fun _ h => h.mpr r)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightGrid
