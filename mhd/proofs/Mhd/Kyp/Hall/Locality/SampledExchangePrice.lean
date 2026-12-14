import Mhd.Kyp.Hall.Locality.SampledExchange
import Mhd.Kyp.Hall.Locality.SampledPrice

/-!
# Physical prices from one-sided critical estimates

For necessity the scalar test gets one extra degree. Sufficiency uses
the unshifted degree. Either implication works without the other side.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled.Exchange
noncomputable section

open Mhd.HallCycle Real

variable {m R h : ℕ} {l L τ : ℝ}

/-- Even a local upper bound on relative slack forces a fifth-power
lower bound on the squared rate at bounded degree offsets. -/
theorem necessary_linear [NeZero (2*m)] (hm : 3 ≤ m) {B : Storage m}
    (hs : LiveSymm B) (hw : Weak 0 l B) (hr : Radius R B)
    (hd : R/2+1 = scalarDegree m+h) (hu : R/2+1 ≤ m/2)
    (ht : (2*(h:ℝ)+3)/m ≤ τ) (hl : 0 ≤ L)
    (bound : ∀ η : ℝ, 0 ≤ η → η ≤ 1/6 → bandwidth η - fraction ≤ τ →
      1-6*η ≤ L*(bandwidth η - fraction)) :
    25*(m:ℝ)^5 < 64*l^2*π^4*L*(2*h+3) := by
  have hp : 0 < m := by omega
  have hb := (bracket hp hu).2
  have e : shift m (R/2+1) 3 = (2*(h:ℝ)+3)/m := by
    rw [hd,shift,Nat.cast_add]; ring
  rw [e] at hb
  have he := ((pass_iff m (R/2+1)).mp (by omega)).le
  have hs' := (bound _ (bestError_mem _ _).1 he (hb.trans ht)).trans
    (mul_le_mul_of_nonneg_left hb hl)
  have ht' := cost_necessary hm hs hw hr
  rw [scaledCost,mul_pow,← pow_mul] at ht'
  have ha : 0 ≤ π/m := by positivity
  have hn : 0 ≤ sin (π/m) := sin_nonneg_of_nonneg_of_le_pi ha
    (div_le_self pi_pos.le (by exact_mod_cast (show 1 ≤ m by omega)))
  have hq := pow_le_pow_left₀ hn (sin_le ha) 4
  have hx := ht'.trans_le (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left hq (sq_nonneg l)) hs'
      (by linarith only [he]) (by positivity)) (by norm_num))
  field_simp at hx
  linarith only [hx]

/-- A lower law can only be used here after adding a positive number of degrees. -/
theorem sufficient_linear (hm : 3 ≤ m) (hl : 0 < l) (hL : 0 ≤ L)
    (hu : scalarDegree m+h ≤ m/2)
    (ht : (2*(h:ℝ)+3)/m ≤ τ)
    (bound : ∀ η : ℝ, 0 ≤ η → η ≤ 1/6 → bandwidth η - fraction ≤ τ →
      L*(bandwidth η - fraction) ≤ 1-6*η)
    (pay : 25 ≤ 2*((l*sin (π/m)^2)^2 * (L*((2*(h:ℝ)-1)/m)))) :
    l ∈ localStrictRates m (2*(scalarDegree m+h)) := by
  obtain ⟨a,b⟩ := bracket (by omega : 0 < m) hu
  have e (c : ℝ) : shift m (scalarDegree m+h) c = (2*(h:ℝ)+c)/m := by
    rw [shift,Nat.cast_add]; ring
  rw [e,← sub_eq_add_neg] at a
  rw [e] at b
  have he := ((pass_iff m (scalarDegree m+h)).mp (by omega)).le
  have hq := (mul_le_mul_of_nonneg_left a.le hL).trans
    (bound _ (bestError_mem _ _).1 he (b.trans ht))
  exact cost_sufficient hm hl (pay.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hq (sq_nonneg _)) (by norm_num)))

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled.Exchange
