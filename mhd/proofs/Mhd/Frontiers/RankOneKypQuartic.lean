import Mhd.Frontiers.RankOneKypQuarticEndpoint
import Mhd.Frontiers.RankOneKypQuarticStatic
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Sharp global price on the entire positive square locus. -/

namespace Mhd.RankOneKypQuartic

open RankOneKypCollisionBase

noncomputable section

def c₂ (t : ℝ) : ℝ := 3136 * t * (49 - 10 * t)

def c₁ (b t : ℝ) : ℝ := 2 * b * c₂ t - t * (28000 * t - 98784)

private def c₀ (b t : ℝ) : ℝ :=
  3 * b^2 * c₂ t - 2 * b * t * (28000 * t - 98784) - 7280 * t^2 + 15876 * t

private theorem expansion (B b t : ℝ) :
    N B t = N b t + (B - b) * NB b t -
      (B - b)^2 * (c₂ t * B^2 + c₁ b t * B + c₀ b t) := by
  unfold N NB c₀ c₁ c₂
  ring

variable (r : Root)

private theorem c₀_eq : c₀ (β r) (T r) = 2025 * T r / β r ^ 2 := by
  have h := expansion 0 (β r) (T r)
  rw [benchmark_N r, benchmark_NB r] at h
  apply (eq_div_iff (pow_ne_zero _ (β_pos r).ne')).mpr
  unfold N at h
  linear_combination h

theorem endpoint_factorization (B : ℝ) :
    N B (T r) = -(B - β r)^2 *
      (c₂ (T r) * B^2 + c₁ (β r) (T r) * B + 2025 * T r / β r ^ 2) := by
  rw [expansion B (β r), benchmark_N r, benchmark_NB r, c₀_eq r]
  ring

private theorem c₁_pos : 0 < c₁ (β r) (T r) := by
  have ht := (price_bounds r).2
  have hb := (β_bounds r).1
  have h : 0 < 49 - 10 * T r := by linarith only [ht]
  have he : 0 < 2 * β r * 3136 * (49 - 10 * T r) - (28000 * T r - 98784) := by
    linarith only [mul_lt_mul_of_pos_right hb h, ht]
  unfold c₁ c₂
  linarith only [mul_pos (price_pos r) he]

theorem upper_endpoint {B : ℝ} (hB : 0 ≤ B) :
    N B (T r) ≤ 0 ∧ (N B (T r) = 0 ↔ B = β r) := by
  have ht := price_pos r
  have hb := β_pos r
  have hc₂ : 0 < c₂ (T r) := by
    unfold c₂
    exact mul_pos (by positivity) (by linarith only [(price_bounds r).2])
  have hc₁ := c₁_pos r
  have hp : 0 < c₂ (T r) * B^2 + c₁ (β r) (T r) * B + 2025 * T r / β r ^ 2 := by
    positivity
  rw [endpoint_factorization]
  refine ⟨mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hp.le, ?_⟩
  rw [mul_eq_zero, or_iff_left hp.ne', neg_eq_zero, sq_eq_zero_iff, sub_eq_zero]

/-- Both remainder coefficients suffice. No contact or frequency assumptions are required. -/
theorem square_price {A B t : ℝ} (hA : 0 < A) (hB : 0 < B) (ht : 0 < t)
    (h₀ : R₀ A B t = 0) (h₁ : R₁ A B t = 0) :
    T r ≤ t ∧ (t = T r → A = A₀ r ∧ B = β r) := by
  have hf : Feasible A B t := fun s _ => square_nonneg ht.ne' h₀ h₁ s
  have hz := (elimination hB ht h₁).mp h₀
  have hu := upper_endpoint r hB.le
  constructor
  · by_contra! hlt
    exact (below_endpoint hB.le (hf.two_lt hA hB ht).le hlt hu.1).ne hz
  · rintro rfl
    have he := hu.2.mp hz
    refine ⟨?_, he⟩
    rw [he] at h₁
    exact ((reconstruction (β_pos r) (price_pos r)).mp h₁).trans
      ((reconstruction (β_pos r) (price_pos r)).mp (benchmark_R₁ r)).symm

/-- The only square at or below the collision price is the collision itself. -/
theorem square_iff {A B t : ℝ} (hA : 0 < A) (hB : 0 < B) (ht : 0 < t) (hle : t ≤ T r) :
    R₀ A B t = 0 ∧ R₁ A B t = 0 ↔ A = A₀ r ∧ B = β r ∧ t = T r := by
  constructor
  · rintro ⟨h₀, h₁⟩
    obtain ⟨h, he⟩ := square_price r hA hB ht h₀ h₁
    have ht' := le_antisymm hle h
    exact ⟨(he ht').1, (he ht').2, ht'⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨benchmark_R₀ r, benchmark_R₁ r⟩

variable {A B t x y : ℝ}

private def Ds (A B t s : ℝ) : ℝ :=
  2 * t^2 * Q A B t s * (2 * s - L A B t) + R₁ A B t

private theorem contact_derivative (ht : t ≠ 0) (hf : Feasible A B t)
    (hx : 0 < x) (hz : D A B t x = 0) : Ds A B t x = 0 := by
  have hm : IsLocalMin (D A B t) x := by
    filter_upwards [lt_mem_nhds hx] with s hs
    exact hz.le.trans (hf s hs.le)
  apply hm.hasDerivAt_eq_zero
  have hq : HasDerivAt (Q A B t) (2 * x - L A B t) x := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using!
      (((hasDerivAt_pow 2 x).sub
        ((hasDerivAt_id' x).const_mul (L A B t))).add_const (K A B t))
  have h := (((hq.pow 2).const_mul (t^2)).add
    ((hasDerivAt_id' x).const_mul (R₁ A B t))).add_const (R₀ A B t)
  convert h using 1 <;> try rfl
  · funext s
    exact decomposition ht A B s
  · norm_num [Ds]
    ring

private theorem contact_data (ht : t ≠ 0) (hf : Feasible A B t) (hx : 0 < x)
    (hy : 0 < y) (hne : x ≠ y) (hx₀ : D A B t x = 0) (hy₀ : D A B t y = 0) :
    R₀ A B t = 0 ∧ R₁ A B t = 0 ∧ L A B t = x + y ∧ Q A B t x = 0 := by
  have hx' := contact_derivative ht hf hx hx₀
  have hy' := contact_derivative ht hf hy hy₀
  rw [decomposition ht] at hx₀ hy₀
  have hd := sub_ne_zero.mpr hne
  have hL : L A B t = x + y := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp
      (show 2 * t^2 * (x - y)^3 * (L A B t - (x + y)) = 0 from ?_)).resolve_left
      (by positivity)
    unfold Ds Q at hx' hy'
    unfold Q at hx₀ hy₀
    linear_combination 2 * hx₀ - 2 * hy₀ - (x - y) * hx' - (x - y) * hy'
  have hq : Q A B t y = Q A B t x := by unfold Q; rw [hL]; ring
  rw [hq] at hy₀
  have h₁ : R₁ A B t = 0 := by
    apply (mul_eq_zero.mp (show (x - y) * R₁ A B t = 0 from ?_)).resolve_left hd
    linear_combination hx₀ - hy₀
  unfold Ds at hx'
  rw [h₁, hL, add_zero, show 2 * x - (x + y) = x - y by ring] at hx'
  have hz := (mul_eq_zero.mp ((mul_eq_zero.mp hx').resolve_right hd)).resolve_left
    (by positivity)
  rw [hz, h₁] at hx₀
  exact ⟨by simpa using hx₀, h₁, hL, hz⟩

/-- Two distinct positive contacts exhaust the quartic degree. -/
theorem two_contacts_square (ht : t ≠ 0) (hf : Feasible A B t) (hx : 0 < x)
    (hy : 0 < y) (hne : x ≠ y) (hx₀ : D A B t x = 0) (hy₀ : D A B t y = 0) :
    R₀ A B t = 0 ∧ R₁ A B t = 0 := by
  obtain ⟨h₀, h₁, _⟩ := contact_data ht hf hx hy hne hx₀ hy₀
  exact ⟨h₀, h₁⟩

theorem two_contacts_factorization (ht : t ≠ 0) (hf : Feasible A B t) (hx : 0 < x)
    (hy : 0 < y) (hne : x ≠ y) (hx₀ : D A B t x = 0) (hy₀ : D A B t y = 0) (s : ℝ) :
    D A B t s = t^2 * (s - x)^2 * (s - y)^2 := by
  obtain ⟨h₀, h₁, hL, hz⟩ := contact_data ht hf hx hy hne hx₀ hy₀
  have hq : Q A B t s = (s - x) * (s - y) := by
    unfold Q at hz ⊢
    rw [hL] at hz ⊢
    linear_combination hz
  rw [decomposition ht, hq, h₀, h₁]
  ring

theorem two_contacts_price (hA : 0 < A) (hB : 0 < B) (ht : 0 < t) (hf : Feasible A B t)
    (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) (hx₀ : D A B t x = 0) (hy₀ : D A B t y = 0) :
    T r ≤ t ∧ (t = T r → A = A₀ r ∧ B = β r) := by
  obtain ⟨h₀, h₁⟩ := two_contacts_square ht.ne' hf hx hy hne hx₀ hy₀
  exact square_price r hA hB ht h₀ h₁

/-- Two distinct half-line contacts suffice even if a static contact is allowed. -/
theorem half_line_contacts_price (hA : 0 < A) (hB : 0 < B) (ht : 0 < t) (hf : Feasible A B t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hne : x ≠ y) (hx₀ : D A B t x = 0) (hy₀ : D A B t y = 0) :
    T r ≤ t ∧ (t = T r → A = A₀ r ∧ B = β r) := by
  by_cases hc : t ≤ 77/20
  · have hs := hf.static_pos hA hB ht hc
    apply two_contacts_price r hA hB ht hf (hx.lt_of_ne ?_) (hy.lt_of_ne ?_) hne hx₀ hy₀
    · rintro rfl; exact hs.ne' hx₀
    · rintro rfl; exact hs.ne' hy₀
  · have hu : T r < t := by linarith only [hc, (price_bounds r).2]
    exact ⟨hu.le, fun h => (hu.ne' h).elim⟩

theorem A₀_bounds : 55/100 < A₀ r ∧ A₀ r < 56/100 := by
  have hl : 746/1000 < r.A / r.W := by
    rw [lt_div_iff₀ r.W_pos]
    linarith only [r.A_bounds.1, r.W_bounds.2]
  have hu : r.A / r.W < 747/1000 := by
    rw [div_lt_iff₀ r.W_pos]
    linarith only [r.A_bounds.2, r.W_bounds.1]
  unfold A₀
  constructor
  · exact lt_trans (by norm_num) (pow_lt_pow_left₀ hl (by norm_num) (by decide : (2 : ℕ) ≠ 0))
  · exact lt_trans (pow_lt_pow_left₀ hu (div_pos r.A_pos r.W_pos).le
      (by decide : (2 : ℕ) ≠ 0)) (by norm_num)

private theorem benchmark_quadratic :
    8/5 < L (A₀ r) (β r) (T r) ∧ L (A₀ r) (β r) (T r) < 2 ∧
    0 < K (A₀ r) (β r) (T r) ∧ K (A₀ r) (β r) (T r) < 1/2 := by
  obtain ⟨ha,ha'⟩ := A₀_bounds r
  obtain ⟨hb,hb'⟩ := β_bounds r
  obtain ⟨ht,ht'⟩ := price_bounds r
  have hp := price_pos r
  have hg : 1/3 < g / T r ∧ g / T r < 2/5 := by
    rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
    unfold g
    constructor <;> linarith only [ht, ht']
  have hk : 0 < (-2 * A₀ r * g + 4 * β r * g - 1) / (2 * T r) ∧
      (-2 * A₀ r * g + 4 * β r * g - 1) / (2 * T r) < 1/10 := by
    rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    unfold g
    constructor <;> linarith only [ha, ha', hb, hb', ht]
  have hab := mul_lt_mul ha' hb'.le (β_pos r) (by norm_num)
  unfold L K
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [ha, hb, hg.2]
  · linarith only [ha', hb', hg.1]
  · exact add_pos (mul_pos (A₀_pos r) (β_pos r)) hk.1
  · linarith only [hab, hk.2]

/-- The exact endpoint realizes two positive contacts on opposite sides of one. -/
theorem benchmark_contacts : ∃ x y : ℝ, 0 < x ∧ x < 1 ∧ 1 < y ∧ y < 2 ∧
    D (A₀ r) (β r) (T r) x = 0 ∧ D (A₀ r) (β r) (T r) y = 0 := by
  let f := Q (A₀ r) (β r) (T r)
  obtain ⟨hl, hu, hk, hk'⟩ := benchmark_quadratic r
  have hc : Continuous f := by unfold f Q; fun_prop
  have h₀ : 0 < f 0 := by simpa [f, Q] using hk
  have h₁ : f 1 < 0 := by unfold f Q; linarith only [hl, hk']
  have h₂ : 0 < f 2 := by unfold f Q; linarith only [hu, hk]
  obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
    (show 0 ∈ Set.Icc (f 1) (f 0) from ⟨h₁.le, h₀.le⟩)
  obtain ⟨y, hy, hy'⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hc.continuousOn
    (show 0 ∈ Set.Icc (f 1) (f 2) from ⟨h₁.le, h₂.le⟩)
  have hd (s : ℝ) (h : f s = 0) : D (A₀ r) (β r) (T r) s = 0 := by
    rw [decomposition (price_pos r).ne', benchmark_R₀ r, benchmark_R₁ r]
    change _ * f s ^ 2 + _ + _ = _
    simp [h]
  refine ⟨x, y, hx.1.lt_of_ne ?_, hx.2.lt_of_ne ?_, hy.1.lt_of_ne ?_, hy.2.lt_of_ne ?_,
    hd x hx', hd y hy'⟩
  · rintro rfl; exact h₀.ne' hx'
  · rintro rfl; exact h₁.ne hx'
  · rintro rfl; exact h₁.ne hy'
  · rintro rfl; exact h₂.ne' hy'

/-- Each single remainder equation admits a cheaper design, even with the strict
rotation guard, three positive determinant probes and two simple positive roots of Q. -/
theorem one_remainder_insufficient :
    ∀ i : Bool, ∃ A B t : ℝ, 0 < A ∧ 0 < B ∧ 2 < t ∧ t < T r ∧
      35 * (A - B)^2 < 2 * (A + B) + 1 ∧
      0 < L A B t ∧ 0 < K A B t ∧ 4 * K A B t < L A B t ^ 2 ∧
      0 < D A B t 0 ∧ 0 < D A B t A ∧ 0 < D A B t 1 ∧
      (if i then R₀ A B t = 0 else R₁ A B t = 0) ∧ D A B t (1/8) < 0 := by
  have ht := (price_bounds r).1
  rintro (_ | _)
  · refine ⟨1781/3975, 2/5, 15/4, ?_⟩
    norm_num [L, K, D, m₁₁, m₂₂, g, R₁]
    linarith only [ht]
  · refine ⟨23/50, 2/5, 14365/3864, ?_⟩
    norm_num [L, K, D, m₁₁, m₂₂, g, R₀]
    linarith only [ht]

/-- Two contacts alone do not identify the benchmark at a higher price. -/
theorem higher_square :
    T r < 49/12 ∧ R₀ (3/7) (5/14) (49/12) = 0 ∧ R₁ (3/7) (5/14) (49/12) = 0 ∧
      ∀ s : ℝ, D (3/7) (5/14) (49/12) s = 49/14400 * (70*s^2 - 101*s + 9)^2 := by
  refine ⟨(price_bounds r).2.trans (by norm_num), ?_, ?_, ?_⟩
  · norm_num [R₀, g]
  · norm_num [R₁, g]
  · intro s
    unfold D m₁₁ m₂₂ g
    ring

end
end Mhd.RankOneKypQuartic
