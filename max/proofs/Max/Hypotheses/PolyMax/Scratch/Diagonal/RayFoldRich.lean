import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldPrice

/-! # Large zero samples force many hard positions on most rays

For an exponential sample, take L = floor(n/(8d)). Outside a set of
directions of outer area at most 2⁻ᴸ in the unit square, the ray is
transverse and reaches at least (1−2⁻ᴸ)m/2 distinct hard positions.
The spatial tests, thresholds and regular starts are the same across
all those directions. The conclusion requires no height or separation
bound. It does not bound the remaining hard positions.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldRich

open Level RaySurface RayAtlas RayAngle RayDirection RayFoldHard RayFoldDirections
open MeasureTheory Filter Set
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n m L d b : ℕ} {C D : ℝ}

theorem margin (le : 8*L ≤ n/d) (pos : 0 < L) (small : n ≤ 2^L)
    (large : 2^(n/d) ≤ m) : 2^L*(n+2*2^(5*L)) ≤ m := by
  have h := small.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show L ≤ 5*L by omega))
  have c : 3 ≤ 2^(2*L) := le_trans (by decide : 3 ≤ 2^2)
    (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ 2^L*(3*2^(5*L)) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 2^L*(2^(2*L)*2^(5*L)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ c)
    _ = 2^(8*L) := by rw [← pow_add,← pow_add,show L+(2*L+5*L)=8*L by omega]
    _ ≤ m := (Nat.pow_le_pow_right (by decide) le).trans large

theorem fraction (M : ℝ≥0∞) (low : (↑(2^(5*L)+1 : ℕ) : ℝ≥0∞) * M ≤ 2^(4*L)) :
    2^L * M ≤ 1 := by
  have h : (2:ℝ≥0∞)^(5*L) ≤ (↑(2^(5*L)+1 : ℕ) : ℝ≥0∞) := by
    push_cast
    exact le_self_add
  have e := (mul_le_mul_left h M).trans low
  rw [show 5*L=4*L+L by omega,pow_add,mul_assoc] at e
  exact (ENNReal.mul_le_mul_iff_right (by positivity : (2:ℝ≥0∞)^(4*L) ≠ 0)
    (by finiteness)).mp (by rwa [mul_one])

variable [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}

def Rich (s : Sample p q 0 z) (L b : ℕ) (D : ℝ) (a : Plane) :=
  Good p q (dir a) ∧ ∃ P : Finset Space, 2^L*m ≤ 2^L*(2*P.card)+m ∧
    ∀ x ∈ P, Accessible (dir a) s x ∧ Hard p q L b D x

theorem extract (hc : RayFoldPhysical.Constants C b) (hd : RayClusterModel.Constants D)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (live : (∑ i, q i) ≠ 0)
    (s : Sample p q 0 z) (many : 2^L*(n+2*2^(5*L)) ≤ m)
    (cost : RayFoldBuy.price n L b ≤ 2^(4*L)) :
    2^L * volume {a ∈ RayBudget.square | ¬Rich s L b D a} ≤ 1 := by
  obtain ⟨A⟩ := exists_atlas hp hq 0
  have sub : volume {a ∈ RayBudget.square | ¬Rich s L b D a} ≤
      volume (missed s L b (2^(5*L)) D) := by
    apply measure_mono_ae
    filter_upwards [RayPanels.generic A] with a ok
    refine fun h => ⟨h.1,?_⟩
    rintro ⟨P,size,hit⟩
    apply h.2
    refine ⟨ok,P,?_,hit⟩
    have le : m ≤ 2*P.card + (n+2*2^(5*L)) := by omega
    have up := Nat.mul_le_mul_left (2^L) le
    rw [mul_add] at up
    exact up.trans (Nat.add_le_add_left many _)
  apply (mul_le_mul_right sub _).trans
  apply fraction
  apply (RayFoldDirections.actual hc hd L _ hp hq live s).trans
  exact_mod_cast cost

omit [NeZero n] in
theorem actual (hc : RayFoldPhysical.Constants C b) (hD : RayClusterModel.Constants D)
    (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] {m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
      {z : Fin m → Space}, Function.Injective p → (∀ i, q i ≠ 0) → (∑ i, q i) ≠ 0 →
      ∀ s : Sample p q 0 z, 2^(n/d) ≤ m →
      let L := n/(8*d)
      2^L * volume {a ∈ RayBudget.square | ¬Rich s L b D a} ≤ 1 := by
  have dp : 0 < 8*d := by omega
  filter_upwards [RayFoldPrice.absorb dp b,eventually_ge_atTop (8*d)] with N h big
  intro _ M u w y inj active net s large
  have pos := Nat.div_pos big dp
  have le : 8*(N/(8*d)) ≤ N/d := (Nat.le_div_iff_mul_le hd).mpr (by
    rw [mul_assoc,mul_left_comm]; exact Nat.div_mul_le_self _ _)
  exact extract hc hD inj active net s (margin le pos h.2 large) h.1

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldRich
