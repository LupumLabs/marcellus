import Max.Hypotheses.Electrostatics.KernelJetsTailCircle
import Mathlib.Data.Nat.Choose.Central

/-! # Two-circle obstruction for high even degrees

Given the two angular mode identities and scalar Legendre data, one
positive correction works for every upper function with these modes.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Tail

set_option autoImplicit false
noncomputable section

open JetControl Cubic

def amplitude (k : ℕ) : ℝ := k.centralBinom / (4:ℝ)^k

theorem amplitude_pos (k : ℕ) : 0 < amplitude k :=
  div_pos (by exact_mod_cast Nat.centralBinom_pos k) (by positivity)

theorem amplitude_step (k : ℕ) :
    (2*(k:ℝ)+2) * amplitude (k+1) = (2*(k:ℝ)+1) * amplitude k := by
  have step : ((k:ℝ)+1) * ((k+1).centralBinom : ℝ) =
      2 * (2*(k:ℝ)+1) * (k.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  unfold amplitude
  rw [pow_succ]
  field_simp
  linear_combination 2 * step

theorem amplitude_strictAnti : StrictAnti amplitude := by
  apply strictAnti_nat_of_succ_lt
  intro k
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*(k:ℝ)+2)
  rw [amplitude_step]
  exact mul_lt_mul_of_pos_right (by linarith) (amplitude_pos k)

theorem amplitude_bound {n : ℕ} (hn : 112 ≤ n) (he : Even n) :
    (n.choose (n/2) : ℝ) / 2^n ≤ amplitude 56 := by
  have eq := Nat.two_mul_div_two_of_even he
  apply le_trans _ (amplitude_strictAnti.antitone (show 56 ≤ n/2 by omega))
  apply le_of_eq
  unfold amplitude
  rw [Nat.centralBinom, show (4:ℝ) = 2^2 by norm_num, ← pow_mul, eq]

theorem strict_deficit {n : ℕ} (hn : 112 ≤ n) :
    amplitude (n/2) * (413/2080) < 387/25600 := by
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (amplitude_strictAnti.antitone (show 56 ≤ n/2 by omega)) (by norm_num))
  rw [amplitude, Nat.centralBinom, Nat.choose_eq_factorial_div_factorial (by decide)]
  norm_num [Nat.factorial]

def sign (n : ℕ) : ℝ := (-1)^(n/2)

def height (n : ℕ) (c : ℝ) := 1 - c / ((n:ℝ)*(n+1))

variable {n : ℕ} {P Q : ℝ → ℝ} {x : ℝ}

/-- At a fixed height, the fourth mode dominates the signed zonal value. -/
structure Cap (n : ℕ) (P Q : ℝ → ℝ) (ε c : ℝ) : Prop where
  lower : 13/50 < -ε * P (height n c)
  upper : -ε * P (height n c) ≤ Q (height n c)

structure CircleData (n : ℕ) (P Q : ℝ → ℝ) : Prop where
  value : Even n → P 0 = sign n * amplitude (n/2)
  equator : Q 0 = P 0
  plus : Cap n P Q 1 10
  minus : Cap n P Q (-1) (85/4)

private theorem CircleData.cap (data : CircleData n P Q) (hn : 112 ≤ n) :
    ∃ x ∈ Set.Icc (0:ℝ) 1, 1-x^2 < 1/10 ∧
      13/50 < -sign n * P x ∧ -sign n * P x ≤ Q x := by
  obtain ⟨c, hc, h⟩ : ∃ c ∈ Set.Icc (0:ℝ) (85/4), Cap n P Q (sign n) c := by
    rcases (show sign n = 1 ∨ sign n = -1 from neg_one_pow_eq_or ℝ (n/2)) with h | h
    · rw [h]
      exact ⟨10, by norm_num, data.plus⟩
    · rw [h]
      exact ⟨85/4, by norm_num, data.minus⟩
  have hn' : (112:ℝ) ≤ n := by exact_mod_cast hn
  have hl : (12656:ℝ) ≤ (n:ℝ)*(n+1) := by nlinarith
  have hpos : 0 < (n:ℝ)*(n+1) := by linarith
  have lo := div_nonneg hc.1 hpos.le
  have hi : c / ((n:ℝ)*(n+1)) < 1/20 := (div_lt_iff₀ hpos).mpr (by linarith [hc.2])
  refine ⟨height n c, ⟨?_, ?_⟩, ?_, h.lower, h.upper⟩ <;> unfold height <;> nlinarith

def correction (n : ℕ) (q : ℝ) := amplitude (n/2) / (8*q)

theorem correction_pos (hq : 13/50 < x) (n : ℕ) : 0 < correction n x :=
  div_pos (amplitude_pos _) (by linarith)

theorem correction_lt (hn : 112 ≤ n) (hq : 13/50 < x) :
    correction n x * (413/1000) < 387/25600 := by
  apply lt_trans _ (strict_deficit hn)
  rw [correction, div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < 8*x)]
  nlinarith only [mul_pos (amplitude_pos (n/2)) (sub_pos.mpr hq)]

/-- Tune the cosine coefficient at the fixed height to cancel both modes.
The circle and density are independent of the upper function. -/
theorem CircleData.annihilator (data : CircleData n P Q) (hn : 112 ≤ n) (he : Even n) :
    ∃ x ∈ Set.Icc (0:ℝ) 1, 1-x^2 < 1/10 ∧ ∃ q d : ℝ, 13/50 < q ∧ |d| ≤ 1 ∧
      ∀ h : Ambient → ℝ, Continuous h → TwoModes P Q h →
        great h + correction n q * small d x h = 0 := by
  obtain ⟨x, hx, cap, lower, upper⟩ := data.cap hn
  let q := -sign n * P x
  have hq : 0 < q := lt_trans (by norm_num) lower
  have hQ : 0 < Q x := hq.trans_le upper
  have root : P x = -sign n * q := by
    unfold q
    rcases (show sign n = 1 ∨ sign n = -1 from neg_one_pow_eq_or ℝ (n/2)) with s | s <;>
      simp [s]
  refine ⟨x, hx, cap, q, sign n * q / Q x, lower, ?_, ?_⟩
  · rw [abs_div, abs_mul, show |sign n| = 1 from abs_neg_one_pow _, abs_of_pos hq,
      abs_of_pos hQ, one_mul]
    exact (div_le_one hQ).mpr upper
  · intro h hc trace
    obtain ⟨A, C, hg, hs⟩ := trace.moments hc hx (sign n * q / Q x)
    rw [hg, hs, data.equator, data.value he, root, correction]
    field_simp
    ring

/-- A negative value on one meridian or in the belt. No norm bound or
symmetry of the upper function is needed. -/
theorem negative {h : Ambient → ℝ} {B : ℝ} (hn : 112 ≤ n) (he : Even n)
    (hb : |B| ≤ 19/500) (hc : Continuous h) (trace : TwoModes P Q h)
    (data : CircleData n P Q) :
    ∃ u : UnitNode Ambient, (u.val 0 = 0 ∨ u.val 2 ^ 2 ≤ 1/10) ∧
      P₄ (u.val 2) + B * R u.val + h u.val < 0 := by
  by_contra! pos
  obtain ⟨x, hx, cap, q, d, lower, hd, cancel⟩ := data.annihilator hn he
  have gr := great_lower hb hc (fun u hu => pos u (Or.inl hu))
  have sm := small_lower hb hc hd
    (show 0 ≤ 1-x^2 by nlinarith [hx.1, hx.2]) cap.le (fun u hu => pos u (Or.inr hu))
  have bound := mul_le_mul_of_nonneg_left sm (correction_pos lower n).le
  linarith only [gr, bound, correction_lt hn lower, cancel h hc trace]

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Tail
