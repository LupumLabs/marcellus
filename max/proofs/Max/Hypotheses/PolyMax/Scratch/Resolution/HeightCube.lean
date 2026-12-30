import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightDistortion
import Max.Hypotheses.PolyMax.Axial.Rolle

/-! # One determinant budget for the entire sign cube

For integer entries bounded by 2^h, with h ≥ n, take any finite set of
pairs (signing, regular physical equilibrium). If the absolute relative
determinant at each pair is at most 2^−(k+6n+12), the sum of the k's
is at most h·2^(n+4⌈log₂ n⌉+32). The k's may vary. Both signs of every
distance are included in this single bound. Coincident physical roots
on distinct sheets and repeated determinants are allowed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightCube

open HeightLabels HeightDistortion Finset Set

set_option autoImplicit false
noncomputable section

def allowance (n h : ℕ) := HeightClearance.allowance n h (bits n)

def scale (n : ℕ) := n + 4*Nat.clog 2 n + 32

variable {n h L : ℕ} {a : Fin n → Fin 3 → ℤ} {q : Fin n → ℤ}
  {t : Finset (Label n)} {S : Set (Label n)} {k : Label n → ℕ}

theorem bound (hn : 0 < n) (nh : n ≤ h) :
    allowance n h ≤ 2 * (h * 2 ^ scale n) := by
  have c := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (@Nat.lt_two_pow_self n).le
  have le : LiftCleared.bits n h (bits n) + 2 + HeightClearance.exponent n ≤
      h * 2^9 * n := by
    unfold LiftCleared.bits HeightRadial.core bits HeightClearance.exponent
    nlinarith [Nat.le_mul_of_pos_right h hn]
  unfold allowance HeightClearance.allowance FloorEigen.cost
  refine (Nat.mul_le_mul_right _ (le.trans (Nat.mul_le_mul_left _ (Nat.le_pow_clog
    (by decide : 1 < 2) n)))).trans_eq ?_
  rw [mul_assoc, ← pow_add, mul_assoc, ← pow_add, mul_left_comm 2 h, ← pow_succ']
  congr 2
  unfold scale HeightClearance.exponent
  omega

theorem raw (H : HeightData.Data a q h) (live : ∃ i, q i ≠ 0) (reg : ∀ z ∈ t, Regular a q z)
    (low : ∀ z ∈ t, (2:ℝ)^(k z + 6*n + 12) * magnitude a q z ≤ 1) :
    2 * ∑ z ∈ t, k z ≤ allowance n h := by
  obtain ⟨c, bd, inj, nz⟩ := separate live reg
  obtain ⟨Q, ne, weight, graph⟩ := FloorSigned.equation H live bd
  obtain ⟨p, anchor, hp, root⟩ := FloorSum.polynomial ne
  rw [mul_sum]
  refine FloorProduct.bits (p := p) (cost := fun z => 2 * k z) inj
    (fun z hz => tiny live z (reg z hz) bd (low z hz)) ?_ anchor (fun i => (hp i).trans ?_)
  · intro z hz
    exact root _ (nz z hz) (FloorSigned.along (s := z.1) (x := z.2) H live bd graph (reg z hz))
  · unfold allowance
    exact_mod_cast weight

theorem total (H : HeightData.Data a q h) (live : ∃ i, q i ≠ 0) (reg : ∀ z ∈ t, Regular a q z)
    (low : ∀ z ∈ t, (2:ℝ)^(k z + 6*n + 12) * magnitude a q z ≤ 1) :
    ∑ z ∈ t, k z ≤ h * 2 ^ scale n := by
  have hn : 0 < n := by obtain ⟨i, _⟩ := live; exact Nat.zero_lt_of_lt i.isLt
  exact Nat.le_of_mul_le_mul_left ((raw H live reg low).trans (bound hn H.count)) (by decide)

theorem finite (reg : ∀ z ∈ S, Regular a q z) : S.Finite :=
  Axial.finite_of_card_bound fun _ sub => count fun z hz => reg z (sub hz)

theorem population (H : HeightData.Data a q h) (live : ∃ i, q i ≠ 0)
    (reg : ∀ z ∈ S, Regular a q z)
    (low : ∀ z ∈ S, (2:ℝ)^(L+6*n+12) * magnitude a q z ≤ 1) :
    S.encard * L ≤ ((h * 2 ^ scale n : ℕ) : ℕ∞) := by
  have fin := finite reg
  have le := total H live (t := fin.toFinset) (k := fun _ => L)
    (fun z hz => reg z (fin.mem_toFinset.mp hz)) (fun z hz => low z (fin.mem_toFinset.mp hz))
  rw [sum_const, smul_eq_mul] at le
  rw [fin.encard_eq_coe_toFinset_card, ← Nat.cast_mul, ENat.coe_le_coe]
  exact le

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightCube
