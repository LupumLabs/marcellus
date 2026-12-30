import Max.Hypotheses.PolyMax.Challenge.Spectrum.Dominance
import Max.Hypotheses.PolyMax.Challenge.Spectrum.Sample

/-! # A short list of sign changes works for every array

Fix the number of sites. Before seeing any positions, magnitudes or
signs, choose a list of masks. For every admissible input, strictly
more than half of this list gives at most `9*n^3 + n - 10` isolated
equilibria. The list has length `432*n^2` with repetitions.

This is a deterministic existence result. Neither a particular signing
nor the worst entry of the list is bounded by this argument.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Spectrum

open Height Chamber Finset

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {f : Fin L → Sheet.Signs n}

private def cost (u : Profile n × Profile n) (s : Sheet.Signs n) :=
  Sheet.cubic n + 1 + 4 * (u.1.count s + u.2.count s)

private theorem mean (hn : 0 < n) (u : Profile n × Profile n) :
    (∑ s, cost u s) ≤ Fintype.card (Sheet.Signs n) * ((Sheet.cubic n + 1) * 2) := by
  have card : Fintype.card (Sheet.Signs n) = 2^n := by simp [Sheet.Signs]
  unfold cost
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,← mul_sum,
    sum_add_distrib,card,← mul_assoc, mul_add]
  have a := u.1.mean hn
  have b := u.2.mean hn
  nlinarith

/-- One product budget per array. The same list works for all inputs. -/
def Controls (f : Fin L → Sheet.Signs n) : Prop :=
  ∀ (p : Fin n → Space) (q : Fin n → ℝ), Function.Injective p → (∀ i, q i ≠ 0) →
    (∏ i, (Sheet.cubic n + 1 + 8 * Sheet.tally p q (f i))) ≤
      (Sheet.cubic n + 1)^L * 2^(2*Size.bits n + L)

theorem exists_controls (hn : 0 < n) (L : ℕ) :
    ∃ f : Fin L → Sheet.Signs n, Controls f := by
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨g,all⟩ := sample L cost (mean hn)
  refine ⟨g,fun p q hp hq => ?_⟩
  obtain ⟨a,b,le⟩ := two_models hn hp hq
  have first (i : Fin L) : Sheet.cubic n + 1 + 8 * Sheet.tally p q (g i) ≤
      cost (a.profile,b.profile) (g i) := by
    change _ ≤ Sheet.cubic n + 1 + 4 * (a.profile.count (g i) + b.profile.count (g i))
    have := le (g i)
    omega
  refine ((prod_le_prod' (s := univ) fun i _ => first i).trans
    (all (a.profile,b.profile))).trans ?_
  rw [Fintype.card_prod]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul Profile.card Profile.card)).trans_eq ?_
  rw [mul_pow,pow_add,two_mul, pow_add]
  ring

theorem Controls.tail (h : Controls f) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (t : ℕ) :
    t ^ #{i | (Sheet.cubic n + 1)*t ≤ Sheet.cubic n + 1 + 8 * Sheet.tally p q (f i)} ≤
      2^(2*Size.bits n + L) :=
  Spectrum.tail (Nat.succ_pos _) (fun _ => Nat.le_add_right ..) (h p q hp hq)

def length (n : ℕ) := 4 * Size.bits n

theorem length_eq (n : ℕ) : length n = 432 * n^2 := by
  unfold length Size.bits
  ring

def Majority (f : Fin L → Sheet.Signs n) : Prop :=
  ∀ (p : Fin n → Space) (q : Fin n → ℝ), Function.Injective p → (∀ i, q i ≠ 0) →
    2 * #{i | Sheet.cubic n < Sheet.tally p q (f i)} < L

theorem Controls.majority (hn : 0 < n) (h : Controls f) (hl : L = length n) : Majority f := by
  intro p q hp hq
  have big := h.tail hp hq 9
  have eq (i : Fin L) : (Sheet.cubic n + 1)*9 ≤ Sheet.cubic n + 1 + 8 * Sheet.tally p q (f i)
      ↔ Sheet.cubic n < Sheet.tally p q (f i) := by omega
  simp only [eq] at big
  have bits : 0 < Size.bits n := by unfold Size.bits; positivity
  have small : 2 ^ (2*Size.bits n + L) < 9^(2*Size.bits n) := by
    rw [show 2*Size.bits n + L = 3*(2*Size.bits n) by unfold length at hl; omega,pow_mul]
    exact Nat.pow_lt_pow_left (by decide) (by positivity)
  have few := (Nat.pow_lt_pow_iff_right (by decide : 1 < 9)).mp (big.trans_lt small)
  unfold length at hl
  omega

theorem universal (hn : 0 < n) :
    ∃ f : Fin (length n) → Sheet.Signs n, Majority f := by
  obtain ⟨g,h⟩ := exists_controls hn (length n)
  exact ⟨g,h.majority hn rfl⟩

end
end Max.Hypotheses.PolyMax.Challenge.Spectrum
