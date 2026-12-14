import Mhd.Hall.Layer.LinkOrientation

/-!
# A signed mixed mass invisible to the diagonal observations

The shifted fifth Legendre polynomial perturbs the density in resistance
coordinates. The two Dirichlet solves are explicit. Their weighted moments
detect orientation only in the mixed entry of the bubble mass.
-/

namespace Mhd.HallLayer.QuinticOrientation

open LinkOrientation (Dirichlet)

noncomputable section

def quintic (x : ℝ) : ℝ := (63 * x ^ 5 - 70 * x ^ 3 + 15 * x) / 8

def profile (a y : ℝ) : ℝ := 1 + a * quintic (2 * y - 1)

def bubble (a y : ℝ) : ℝ :=
  let x := 2 * y - 1
  (1 - x ^ 2) / 8 + a * (-3 * x ^ 7 + 7 * x ^ 5 - 5 * x ^ 3 + x) / 64

def linearBubble (a y : ℝ) : ℝ :=
  let x := 2 * y - 1
  (x - x ^ 3) / 48 + a * (-27 * x ^ 8 + 56 * x ^ 6 - 30 * x ^ 4 + 1) / 1536

theorem reflected (a y : ℝ) : profile a (1 - y) = profile (-a) y := by
  unfold profile quintic
  ring

theorem profile_bounds (a : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    1 - |a| ≤ profile a y ∧ profile a y ≤ 1 + |a| := by
  have lower (x : ℝ) (hx : 0 ≤ x) : 0 ≤ 1 + quintic (2 * x - 1) := by
    rw [show 1 + quintic (2 * x - 1) = x *
      (252 * (x ^ 2 - 5 * x / 4 + 5 / 16) ^ 2 + 35 / 4 * (x - 3 / 4) ^ 2 + 15 / 32)
        by unfold quintic; ring]
    positivity
  have hq : |quintic (2 * y - 1)| ≤ 1 := by
    have h := lower (1 - y) (sub_nonneg.mpr hy.2)
    rw [show quintic (2 * (1 - y) - 1) = -quintic (2 * y - 1) by unfold quintic; ring] at h
    rw [abs_le]
    constructor <;> linarith [lower y hy.1]
  have h : |a * quintic (2 * y - 1)| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hq
  unfold profile
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  constructor <;> linarith

theorem bubble_dirichlet (a : ℝ) : Dirichlet (profile a) (bubble a) := by
  have h : deriv (bubble a) = fun y ↦
      let x := 2 * y - 1
      0 - x / 2 + a * (-21 * x ^ 6 + 35 * x ^ 4 - 15 * x ^ 2 + 1) / 32 := by
    funext y
    unfold bubble
    simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_sub, deriv_const_mul_field,
      deriv_div_const, deriv_fun_pow, deriv_const]
    norm_num
    ring
  unfold Dirichlet
  rw [h]
  refine ⟨by norm_num [bubble], by norm_num [bubble], by unfold bubble; fun_prop,
    by fun_prop, fun y ↦ ?_⟩
  unfold profile quintic
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_sub, deriv_const_mul_field,
    deriv_div_const, deriv_fun_pow, deriv_const]
  norm_num
  ring

theorem linearBubble_dirichlet (a : ℝ) :
    Dirichlet (fun y ↦ profile a y * (y - 1 / 2)) (linearBubble a) := by
  have h : deriv (linearBubble a) = fun y ↦
      let x := 2 * y - 1
      (1 - 3 * x ^ 2) / 24 + a * (-9 * x ^ 7 + 14 * x ^ 5 - 5 * x ^ 3) / 32 := by
    funext y
    unfold linearBubble
    simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_sub, deriv_const_mul_field,
      deriv_div_const, deriv_fun_pow, deriv_const]
    norm_num
    ring
  unfold Dirichlet
  rw [h]
  refine ⟨by norm_num [linearBubble], by norm_num [linearBubble], by unfold linearBubble; fun_prop,
    by fun_prop, fun y ↦ ?_⟩
  unfold profile quintic
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_sub, deriv_const_mul_field,
    deriv_div_const, deriv_fun_pow, deriv_const]
  norm_num
  ring

/-- The independent static mass entries in order 00, 01, 11. -/
def moments (a : ℝ) : ℝ × ℝ × ℝ :=
  ((∫ y in (0 : ℝ)..1, profile a y),
   (∫ y in (0 : ℝ)..1, profile a y * (y - 1 / 2)),
   (∫ y in (0 : ℝ)..1, profile a y * (y - 1 / 2) ^ 2))

/-- Keep both off-diagonal tests to check the orientation convention. -/
def compliance (a : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  ((∫ y in (0 : ℝ)..1, profile a y * bubble a y),
   (∫ y in (0 : ℝ)..1, profile a y * linearBubble a y),
   (∫ y in (0 : ℝ)..1, profile a y * (y - 1 / 2) * bubble a y),
   (∫ y in (0 : ℝ)..1, profile a y * (y - 1 / 2) * linearBubble a y))

def z00 (a : ℝ) : ℝ := ∫ y in (0 : ℝ)..1, profile a y * bubble a y ^ 2

def z01 (a : ℝ) : ℝ := ∫ y in (0 : ℝ)..1, profile a y * bubble a y * linearBubble a y

def z11 (a : ℝ) : ℝ := ∫ y in (0 : ℝ)..1, profile a y * linearBubble a y ^ 2

private theorem centered (f : ℝ → ℝ) :
    (∫ y in (0 : ℝ)..1, f y) = (∫ x in (-1 : ℝ)..1, f ((x + 1) / 2)) / 2 := by
  simp_rw [add_div]
  rw [intervalIntegral.integral_comp_div_add f (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num [smul_eq_mul]

private theorem integral_linear (a : ℝ) :
    (∫ x in (-1 : ℝ)..1, a * x) = 0 := by
  rw [intervalIntegral.integral_const_mul, integral_id]
  norm_num

-- Center the polynomial before expansion to keep odd terms separate.
local macro "integrate_centered" : tactic => `(tactic| (
  rw [centered]
  simp only [profile, quintic, bubble, linearBubble,
    show ∀ x : ℝ, 2 * ((x + 1) / 2) - 1 = x by intro x; ring]
  ring_nf
  simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_const,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      integral_pow, integral_id, integral_linear, smul_eq_mul]
  norm_num
  all_goals ring))

theorem moments_eq (a : ℝ) : moments a = (1, 0, 1 / 12) := by
  unfold moments
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> integrate_centered

set_option maxHeartbeats 2000000 in
theorem compliance_eq (a : ℝ) :
    compliance a = (1 / 12 + a ^ 2 / 2574, 0, 0, 1 / 720 + a ^ 2 / 32760) := by
  unfold compliance
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> integrate_centered

set_option maxHeartbeats 2000000 in
theorem z00_eq (a : ℝ) : z00 a = 1 / 120 + a ^ 2 / 12870 := by
  unfold z00
  integrate_centered

set_option maxHeartbeats 2000000 in
theorem z01_eq (a : ℝ) : z01 a = a * (a ^ 2 + 988) / 20540520 := by
  unfold z01
  integrate_centered

set_option maxHeartbeats 2000000 in
theorem z11_eq (a : ℝ) : z11 a = 1 / 30240 + 31 * a ^ 2 / 18378360 := by
  unfold z11
  integrate_centered

theorem z01_strictMono : StrictMono z01 := by
  intro a b hab
  rw [z01_eq, z01_eq]
  apply div_lt_div_of_pos_right _ (by norm_num)
  have h : 0 < a ^ 2 + a * b + b ^ 2 + 988 := by
    nlinarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]
  nlinarith [mul_pos (sub_pos.mpr hab) h]

theorem z01_pos_iff (a : ℝ) : 0 < z01 a ↔ 0 < a := by
  simpa only [show z01 0 = 0 by norm_num [z01_eq]] using
    (z01_strictMono.lt_iff_lt (a := 0) (b := a))

theorem profile_pos {a : ℝ} (ha : |a| < 1) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 < profile a y :=
  lt_of_lt_of_le (sub_pos.mpr ha) (profile_bounds a hy).1

/-- Both orientations are positive. Exactly the mixed bubble mass changes sign. -/
theorem collision {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    (∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < profile a y ∧ 0 < profile (-a) y) ∧
      moments a = moments (-a) ∧ compliance a = compliance (-a) ∧
      z00 a = z00 (-a) ∧ z11 a = z11 (-a) ∧ z01 (-a) = -z01 a ∧ 0 < z01 a := by
  refine ⟨fun y hy ↦ ⟨profile_pos (by rwa [abs_of_pos ha]) hy,
    profile_pos (by rwa [abs_neg, abs_of_pos ha]) hy⟩,
    by rw [moments_eq, moments_eq], by rw [compliance_eq, compliance_eq, neg_sq],
    by rw [z00_eq, z00_eq, neg_sq], by rw [z11_eq, z11_eq, neg_sq],
    ?_, (z01_pos_iff a).mpr ha⟩
  rw [z01_eq, z01_eq, neg_sq]
  ring

/-- The observer gets both diagonals and even the absolute mixed mass.
The resistance and endpoint samples can be fixed arbitrarily across the pair. -/
def unsigned (a : ℝ) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ :=
  (moments a, compliance a, z00 a, z11 a, |z01 a|)

/-- The best worst-case absolute error of any deterministic predictor on the pair. -/
theorem minimax_error {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    IsLeast (Set.range fun predict : _ → ℝ ↦
      max |predict (unsigned a) - z01 a| |predict (unsigned (-a)) - z01 (-a)|) (z01 a) := by
  obtain ⟨_, hm, hw, hz, hd, hneg, hp⟩ := collision ha ha'
  have hu : unsigned (-a) = unsigned a := by
    unfold unsigned
    rw [← hm, ← hw, ← hz, ← hd, hneg, abs_neg]
  rw [hu, hneg]
  refine ⟨⟨fun _ ↦ 0, by simp [abs_of_pos hp]⟩, ?_⟩
  rintro _ ⟨predict, rfl⟩
  rcases le_total (predict (unsigned a)) 0 with h | h
  · exact le_max_of_le_left ((show z01 a ≤ -(predict (unsigned a) - z01 a)
      by linarith).trans (neg_le_abs _))
  · exact le_max_of_le_right ((show z01 a ≤ predict (unsigned a) - -z01 a
      by linarith).trans (le_abs_self _))

open Finset Real
open LinkOrientation (modulated carrier carrier_variation)

/-- Signed part of the cubic response on a real endpoint trace. -/
def mixedForm (N : ℕ) (A v : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range N, z01 (A i) * (v (i + 1) ^ 2 - v i ^ 2)

theorem repeated {N : ℕ} (a : ℝ) {v : ℕ → ℝ} (hv : v N = v 0) :
    mixedForm N (fun _ ↦ a) v = 0 := by
  rw [mixedForm, ← mul_sum, sum_range_sub (fun i ↦ v i ^ 2), hv, sub_self, mul_zero]

/-- Keeping the sign while changing the amplitude need not cancel. -/
theorem same_sign_counterexample {a b : ℝ} (_ha : 0 < a) (hab : a < b) (_hb : b < 1) :
    mixedForm 2 (fun i ↦ if i = 0 then a else b) (fun i ↦ if i = 1 then 1 else 0) < 0 := by
  norm_num [mixedForm, Finset.sum_range_succ]
  linarith [z01_strictMono hab]

/-- The entire unsigned stack can be identical even with both exact diagonals.
The lower bound is on the unscaled cubic form, before time evolution. -/
theorem carrier_obstruction {N m : ℕ} {a θ : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hθ : 0 < θ) (hθ' : θ < π / 2) (hperiod : N * θ = m * (2 * π)) :
    let A := modulated a (carrier θ)
    let B := fun i ↦ -A i
    (∀ i, |A i| = a ∧ unsigned (A i) = unsigned (B i)) ∧
      ∀ predict : (Fin N → _) → ℝ, z01 a * (N / 2 * sin θ) ≤
        max |predict (fun i ↦ unsigned (A i.val)) - mixedForm N A (carrier θ)|
            |predict (fun i ↦ unsigned (B i.val)) - mixedForm N B (carrier θ)| := by
  intro A B
  obtain ⟨_, hm, hw, hz, hd, hneg, hp⟩ := collision ha ha'
  have hu : unsigned (-a) = unsigned a := by
    unfold unsigned
    rw [← hm, ← hw, ← hz, ← hd, hneg, abs_neg]
  have pair (i : ℕ) : |A i| = a ∧ unsigned (A i) = unsigned (B i) ∧
      z01 (A i) = -z01 (B i) := by
    dsimp only [B, A, modulated]
    split <;> simp [abs_of_pos ha, hu, hneg]
  refine ⟨fun i ↦ ⟨(pair i).1, (pair i).2.1⟩, ?_⟩
  intro predict
  have flip : mixedForm N A (carrier θ) = -mixedForm N B (carrier θ) := by
    rw [mixedForm, mixedForm, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ ↦ by rw [(pair i).2.2, neg_mul]
  have total : mixedForm N B (carrier θ) =
      z01 a * ∑ i ∈ range N, |carrier θ (i + 1) ^ 2 - carrier θ i ^ 2| := by
    rw [mixedForm, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    dsimp only [B, A, modulated]
    split
    · next h => rw [neg_neg, abs_of_nonneg (sub_nonneg.mpr h)]
    · next h => rw [hneg, abs_of_neg (sub_neg.mpr (lt_of_not_ge h)), mul_neg, neg_mul]
  rw [flip, show (fun i : Fin N ↦ unsigned (A i.val)) = (fun i ↦ unsigned (B i.val)) from
    funext fun i ↦ (pair i.val).2.1]
  have lower := mul_le_mul_of_nonneg_left (carrier_variation hθ hθ' hperiod) hp.le
  rw [← total] at lower
  apply lower.trans
  generalize predict _ = x
  rcases le_total 0 x with h | h
  · exact le_max_of_le_left ((by linarith : mixedForm N B (carrier θ) ≤
      x - -mixedForm N B (carrier θ)).trans (le_abs_self _))
  · exact le_max_of_le_right ((by linarith : mixedForm N B (carrier θ) ≤
      -(x - mixedForm N B (carrier θ))).trans (neg_le_abs _))

/-- Any interior harmonic modulus allows a common amplitude for both signs. -/
theorem admissible_amplitude {c κ C : ℝ} (hc : 0 < c) (hκ : c < κ) (hC : κ < C) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ b : ℝ, |b| ≤ a →
      ∀ y ∈ Set.Icc (0 : ℝ) 1, c < κ * profile b y ∧ κ * profile b y < C := by
  have hk := hc.trans hκ
  obtain ⟨a, ha, ha'⟩ := exists_between
    (lt_min (div_pos (sub_pos.mpr hκ) hk) (div_pos (sub_pos.mpr hC) hk))
  refine ⟨a, ha, ha'.trans_le ((min_le_left _ _).trans ((div_le_iff₀ hk).mpr (by linarith))),
    fun b hb y hy ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp (hb.trans_lt ha')
  have hl := (lt_div_iff₀ hk).mp h₁
  have hr := (lt_div_iff₀ hk).mp h₂
  obtain ⟨hl', hr'⟩ := profile_bounds b hy
  constructor
  · linarith [mul_le_mul_of_nonneg_left hl' hk.le]
  · linarith [mul_le_mul_of_nonneg_left hr' hk.le]

/-- Physical position in a unit cell as a function of resistance coordinate. -/
def position (a y : ℝ) : ℝ :=
  y + a * (42 * y ^ 6 - 126 * y ^ 5 + 140 * y ^ 4 - 70 * y ^ 3 + 15 * y ^ 2 - y)

theorem position_reflected (a y : ℝ) : position (-a) y = 1 - position a (1 - y) := by
  unfold position
  ring

private theorem position_deriv (a y : ℝ) : HasDerivAt (position a) (profile a y) y := by
  have h : Differentiable ℝ (position a) := by unfold position; fun_prop
  suffices deriv (position a) y = profile a y by
    rw [← this]
    exact (h y).hasDerivAt
  unfold position profile quintic
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_sub, deriv_const_mul_field,
    deriv_id'', deriv_pow_field]
  norm_num only
  ring

private theorem position_mono {a : ℝ} (ha : |a| < 1) :
    StrictMonoOn (position a) (Set.Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold position; fun_prop)
  intro y hy
  rw [(position_deriv a y).deriv]
  exact profile_pos ha (interior_subset hy)

/-- The material in physical coordinates, using the inverse on the cell only. -/
def material (κ a x : ℝ) : ℝ :=
  κ * profile a (Function.invFunOn (position a) (Set.Icc 0 1) x)

theorem material_position (κ : ℝ) {a y : ℝ} (ha : |a| < 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    material κ a (position a y) = κ * profile a y := by
  unfold material
  rw [(position_mono ha).injOn.leftInvOn_invFunOn hy]

theorem material_bounds {κ a c C : ℝ} (ha : |a| < 1)
    (h : ∀ y ∈ Set.Icc (0 : ℝ) 1, c < κ * profile a y ∧ κ * profile a y < C)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : c < material κ a x ∧ material κ a x < C := by
  have hs := intermediate_value_Icc (zero_le_one' ℝ) (f := position a)
    (by unfold position; fun_prop)
  obtain ⟨y, hy, rfl⟩ := hs (show x ∈ Set.Icc (position a 0) (position a 1) by
    norm_num [position]
    exact hx)
  rw [material_position κ ha hy]
  exact h y hy

private theorem physical_integral {a y : ℝ} (ha : |a| < 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (g : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..position a y, g x) =
      ∫ t in (0 : ℝ)..y, g (position a t) * profile a t := by
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := 0) (b := y)
    (f := position a) (g := g) (by unfold position; fun_prop)
    (fun t _ ↦ position_deriv a t) (by
      rw [min_eq_left hy.1, max_eq_right hy.1]
      exact fun t ht ↦ (profile_pos ha ⟨ht.1.le, ht.2.le.trans hy.2⟩).le)
  rw [show position a 0 = 0 by simp [position]] at h
  exact h.symm

/-- Every prefix has the prescribed resistance. Taking `y = 1` gives `1 / κ`. -/
theorem physical_resistance (κ : ℝ) {a y : ℝ} (ha : |a| < 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..position a y, (material κ a x)⁻¹) = y / κ := by
  rw [physical_integral ha hy]
  calc
    _ = ∫ _ in (0 : ℝ)..y, κ⁻¹ := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hy.1]
      intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hy.2⟩
      dsimp only
      rw [material_position κ ha ht', mul_inv, mul_assoc, inv_mul_cancel₀
        (profile_pos ha ht').ne', mul_one]
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, div_eq_mul_inv]

/-- Every weighted test above is a physical integral in normalized resistance. -/
theorem physical_test {κ a : ℝ} (hκ : 0 < κ) (ha : |a| < 1) (F : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..1, F (κ * ∫ s in (0 : ℝ)..x, (material κ a s)⁻¹)) =
      ∫ y in (0 : ℝ)..1, profile a y * F y := by
  have h := physical_integral ha (Set.right_mem_Icc.mpr zero_le_one)
    (fun x ↦ F (κ * ∫ s in (0 : ℝ)..x, (material κ a s)⁻¹))
  rw [show position a 1 = 1 by norm_num [position]] at h
  rw [h]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  intro y hy
  dsimp only
  rw [physical_resistance κ ha hy, mul_div_cancel₀ _ hκ.ne', mul_comm]

end

end Mhd.HallLayer.QuinticOrientation
