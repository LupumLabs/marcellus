import Mhd.Kyp.Hall.Locality.SampledCritical
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The rate cost of approaching the limiting radius

Invert the dyadic separation bound before taking limits. The five
additional sites keep the logarithm defined even below the linear law.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Real Filter Mhd.HallCycle

variable {m R : ℕ} {l : ℝ}

/-- Finite obstruction for the actual radius, including radii less
than the limiting fraction times the half-length. -/
theorem log_obstruction [NeZero (2*m)] {B : Storage m} (hm : 3 ≤ m)
    (hs : LiveSymm B) (hw : Weak 0 l B) (hb : Radius R B) :
    let b := (R:ℝ)+5-fraction*m
    0 < b ∧ log ((m:ℝ)/(64*b)) ≤ (216001+216000*(l/(m:ℝ)^2)^2)*log 2 := by
  let c := |l|/(m:ℝ)^2
  let x := 216000*(1+c^2)
  let r := ⌈x⌉₊
  let b := (R:ℝ)+5-fraction*m
  have mp : 0 < (m:ℝ) := by positivity
  have hc : |l| ≤ c*(m:ℝ)^2 := (div_mul_cancel₀ _ (by positivity : (m:ℝ)^2 ≠ 0)).symm.le
  have he := finite_separation hm hs hw hb hc (Nat.le_ceil x)
  have h : (m:ℝ)/(64*2^r) ≤ b := by
    unfold b
    rw [← one_div_mul_eq_div]
    linarith only [he]
  have hp : 0 < b := lt_of_lt_of_le (by positivity) h
  have hu : (m:ℝ)/(64*b) ≤ 2^r := by
    rw [div_le_iff₀ (by positivity)] at h ⊢
    linarith only [h]
  refine ⟨hp,(log_le_log (by positivity : 0 < (m:ℝ)/(64*b)) hu).trans ?_⟩
  rw [log_pow]
  apply mul_le_mul_of_nonneg_right _ (log_nonneg (by norm_num))
  have hr : (r:ℝ) < x+1 := Nat.ceil_lt_add_one (by unfold x; positivity)
  have hsq : c^2 = (l/(m:ℝ)^2)^2 := by rw [show c = |l/(m:ℝ)^2| by simp [c,abs_div],sq_abs]
  unfold x at hr
  linarith only [hr,hsq]

/-- At any fixed number of sites beyond the least strict radius,
the squared normalized rate is eventually at least log m / 432000. -/
theorem near_minimum (K : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (2*m)] {B : Storage m} {l : ℝ} {R : ℕ},
      LiveSymm B → Weak 0 l B → Radius R B → R ≤ strictRadius m + K →
      log (m:ℝ) / 432000 ≤ (l/(m:ℝ)^2)^2 := by
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3,ht.eventually
    (eventually_ge_atTop (2*(216001+log (64*((K:ℝ)+7)))))] with m hm hu
  intro inst B l R hs hw hb hr
  obtain ⟨hp,he⟩ := log_obstruction hm hs hw hb
  rw [log_div (by positivity) (by positivity)] at he
  have hR : (R:ℝ) ≤ strictRadius m + (K:ℝ) := by exact_mod_cast hr
  have ha := (uniform_radius hm).2.2
  have hlog := log_le_log (by positivity : 0 < 64*((R:ℝ)+5-fraction*m))
    (show 64*((R:ℝ)+5-fraction*m) ≤ 64*((K:ℝ)+7) by linarith only [hR,ha])
  have hl : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  change 2*(216001+log (64*((K:ℝ)+7))) ≤ log (m:ℝ) at hu
  linarith only [hu,he,hlog,mul_le_mul_of_nonneg_left hl
    (show 0 ≤ 216001+216000*(l/(m:ℝ)^2)^2 by positivity)]

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
