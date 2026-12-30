import Max.Hypotheses.PolyMax.Challenge
import Max.Hypotheses.PolyMax.Conditioned.Tail
import Max.Hypotheses.PolyMax.Conditioned.Typical

/-! # The cube-volume reduction for Polynomial Maxwell

R2.H2.R2 of open-math-agents asks for a transfer to independent sites
and a fifth-power count. Here the count is linear in the site count
up to logarithms at fixed confidence. Conversely an unconditional
polynomial count would give the transfer at probability one.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Volume

open Conditioned Electrostatics MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
noncomputable section

def law (m : ℕ) : Measure (Fin m → Fin 3 → ℝ) :=
  Measure.pi fun _ => Measure.pi fun _ => (volume : Measure ℝ).restrict (Icc 0 1)

/-- The event is evaluated by outer measure, so no measurability of
the entire count function is needed. -/
def frequent {m : ℕ} (q : Fin m → ℝ) (s k : ℕ) : Prop :=
  (1/2 : ℝ≥0∞)^s ≤ law m {v : Fin m → Fin 3 → ℝ |
    (k : ℕ∞) ≤ (nondegenerateEquilibria q (fun i => WithLp.toLp 2 (v i))).encard}

def Transfer (B e : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → Space),
    Function.Injective a → (∀ i, q i ≠ 0) →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    affineSpan ℝ (range a) = ⊤ → ∀ k : ℕ, (k : ℕ∞) ≤ (equilibria q a).encard →
    ∃ (m s : ℕ) (w : Fin m → ℝ), 0 < m ∧ (∀ i, w i ≠ 0) ∧
      m + s + 1 ≤ B * (n+1)^e ∧ frequent w s k

/-- The transfer step R2.H2.R2.H1. -/
def H1 : Prop := ∃ B e : ℕ, Transfer B e

def H2 : Prop :=
  ∃ C : ℕ, ∀ m s : ℕ, 0 < m → ∀ q : Fin m → ℝ, (∀ i, q i ≠ 0) →
    ∀ k : ℕ, frequent q s k → k ≤ C * (m+s+1)^5

theorem quantile :
    ∃ C : ℕ, ∀ m s : ℕ, 0 < m → ∀ q : Fin m → ℝ, (∀ i, q i ≠ 0) →
      ∀ k : ℕ, frequent q s k → k ≤ C * m * (Nat.clog 2 m + s + 1)^3 := by
  obtain ⟨C,h⟩ := tail
  refine ⟨C,?_⟩
  intro m s hm q hq k event
  by_contra! large
  have small := h m hm q hq s
  refine small.not_ge (event.trans (le_trans (measure_mono ?_)
    ((sample_config m).measure_preimage_le _)))
  intro v hv
  change (k : ℕ∞) ≤ _ at hv
  exact (ENat.coe_lt_coe.mpr large).trans_le (hv.trans (encard_le_encard
    fun _ hx => mem_iff.mp hx.1))

theorem fourth_power :
    ∃ C : ℕ, ∀ m s : ℕ, 0 < m → ∀ q : Fin m → ℝ, (∀ i, q i ≠ 0) →
      ∀ k : ℕ, frequent q s k → k ≤ C * (m+s+1)^4 := by
  obtain ⟨C,h⟩ := quantile
  refine ⟨C,?_⟩
  intro m s hm q hq k event
  have small : Nat.clog 2 m ≤ m := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  refine (h m s hm q hq k event).trans ?_
  rw [show (m+s+1)^4 = (m+s+1)*(m+s+1)^3 by ring, ← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
    (Nat.pow_le_pow_left (by omega) 3)

theorem h2 : H2 := by
  obtain ⟨C,h⟩ := fourth_power
  exact ⟨C,fun m s hm q hq k event => (h m s hm q hq k event).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide)))⟩

/-- Positive unit strengths give the full-volume test, spending one site
per requested root and one extra site. -/
theorem unit (k : ℕ) : frequent (fun _ : Fin (k+1) => 1) 0 k := by
  let m := k+1
  have full : law m univ = 1 := by
    have h := (sample_config m).measure_preimage (MeasurableSet.univ.nullMeasurableSet)
    rw [preimage_univ,measure_univ (μ := configLaw m)] at h
    exact h
  unfold frequent
  rw [pow_zero, ← full]
  apply measure_mono_ae
  filter_upwards [(sample_config m).quasiMeasurePreserving.ae (typical m (by omega))]
    with v hv
  exact fun _ => hv

theorem transfer {C d : ℕ} (h : FullSpanBound (fun n => C * n^d)) :
    Transfer (C+2) d := by
  intro n hn q a ha hq reg span k lower
  have hk := ENat.coe_le_coe.mp (lower.trans (h n hn q a ha hq reg span))
  refine ⟨k+1,0,fun _ => 1,by omega,fun _ => one_ne_zero,?_,unit k⟩
  have up : k ≤ C*(n+1)^d := hk.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left n.le_succ d))
  have pos := Nat.one_le_pow d (n+1) (by omega)
  rw [add_mul]
  omega

theorem Transfer.power {B e : ℕ} (h : Transfer B e) :
    ∃ D : ℕ, Bound (fun n => D * n^(e*4)) := by
  obtain ⟨C,count⟩ := fourth_power
  apply (power_iff_full_span _).mpr
  let D := C * (B * 2^e)^4
  refine ⟨D,?_⟩
  intro n hn q a ha hq reg span
  by_contra! large
  have next : ((D * n^(e*4) + 1 : ℕ) : ℕ∞) ≤ (equilibria q a).encard := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (ENat.add_one_le_iff (ENat.coe_ne_top _)).mpr large
  obtain ⟨m,s,w,hm,hw,cost,event⟩ := h n hn q a ha hq reg span _ next
  have le := (count m s hm w hw _ event).trans (Nat.mul_le_mul_left C
    (Nat.pow_le_pow_left (cost.trans (Nat.mul_le_mul_left B
      (Nat.pow_le_pow_left (show n+1 ≤ 2*n by omega) e))) 4))
  rw [mul_pow 2 n e,← mul_assoc B,mul_pow (B * 2^e),← mul_assoc C,← pow_mul] at le
  exact Nat.not_succ_le_self _ le

theorem polynomial_iff : PolynomialBound ↔ H1 := by
  constructor
  · intro h
    obtain ⟨C,d,h⟩ := polynomial_iff_full_span.mp h
    exact ⟨C+2,d,transfer h⟩
  · rintro ⟨B,e,h⟩
    obtain ⟨D,count⟩ := h.power
    exact ⟨D,_,count⟩

end
end Max.Hypotheses.PolyMax.Challenge.Volume
