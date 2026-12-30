import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakBudget
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakArea
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakRate
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBitDemand

/-! # Conditioned starts on the original sample at the angular threshold

Use the exact depth from the reached integral. The sum counts each
named start once even if their angular images coincide. Every start
with the stated inverse bound contributes a full unit to that sum.
The resulting fee is negligible relative to 2^floor(n/k).
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailCensus

open Electrostatics Level Resolution.SplitScale JointWeakFloor JointWeakEntry
open JointBitBudget JointWeakBudget RaySurface MeasureTheory Filter Set
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m d J k : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {τ : ℝ} {z : Fin m → Space}

def rows (_s : Sample p q 0 z) := Finset.univ.image z

def inverseBits (d : ℕ) := d/2-16

theorem high (hd : 32 ≤ d) : 2 * inverseBits d + 32 ≤ d := by
  unfold inverseBits
  omega

omit [NeZero n] in
theorem count (s : Sample p q 0 z) : (rows s).card = m := by
  rw [rows,Finset.card_image_of_injective _ s.inj,Finset.card_univ,Fintype.card_fin]

omit [NeZero n] in
theorem regular (s : Sample p q 0 z) (x) (hx : x ∈ rows s) : Nondegenerate p q x := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
  exact Level.zero_iff.mp (s.reg j)

theorem fee (hn : 2 ≤ n) (h : Floor p q τ) (s : Sample p q 0 z) (d : ℕ) :
    ∑ j, volume (exposed p q τ d (z j)) ≤ (JointWeakArea.budget n d : ℝ≥0∞) := by
  have cost := JointWeakArea.all hn h d (regular s)
  rw [rows,Finset.sum_image s.inj.injOn] at cost
  exact cost

theorem census (hn : 2 ≤ n) (h : Floor p q τ) (s : Sample p q 0 z) (hd : 32 ≤ d) :
    (resolved p q (inverseBits d) (rows s)).card ≤ JointWeakArea.budget n d := by
  have bound := (JointWeakBudget.lower h h.pos (regular s) (high hd)).trans
    (JointWeakArea.all hn h d (regular s))
  exact_mod_cast bound

omit [NeZero n] in
theorem polynomial (hn : 0 < n) (u : ℕ) :
    JointWeakArea.budget n (2^u) ≤ 2^225 * n^49 * 2^(6*u) := by
  have eq : cut (2*u) = 2^u := by simp [cut]
  simpa only [eq,show 3*(2*u) = 6*u by omega] using JointWeakRate.polynomial hn (2*u)

theorem affordable (hk : 0 < k) (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, 32 ≤ depth n k ∧ c * JointWeakArea.budget n (depth n k) < 2^(n/k) := by
  have pos : 0 < 8*k := by omega
  filter_upwards [SignSpread.Rate.poly (c * 2^225) (8*k) 49 pos,
    eventually_ge_atTop (5*(8*k))] with n pay big
  let u := n/(8*k)
  have high : 5 ≤ u := (Nat.le_div_iff_mul_le pos).mpr big
  have gap : 8*u ≤ n/k := by
    apply (Nat.le_div_iff_mul_le hk).mpr
    rw [mul_assoc,mul_left_comm]
    exact Nat.div_mul_le_self _ _
  refine ⟨Nat.pow_le_pow_right (by decide : 0 < 2) high,?_⟩
  apply lt_of_le_of_lt (Nat.mul_le_mul_left c (polynomial (n := n) (by omega) u))
  rw [← mul_assoc,← mul_assoc]
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ pay)
  rw [← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by change u + 6*u < n/k; omega)

theorem scale (hk : 0 < k) (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ m ≥ 2^(n/k),
      ∀ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin m → Space) (τ : ℝ),
        Floor p q τ → ∀ s : Sample p q 0 z,
          c * (resolved p q (inverseBits (depth n k)) (rows s)).card < m := by
  filter_upwards [affordable hk c,eventually_ge_atTop 2] with n cheap hn
  intro inst m many _ _ _ _ floor s
  exact (Nat.mul_le_mul_left _ (census hn floor s cheap.1)).trans_lt (cheap.2.trans_le many)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailCensus
