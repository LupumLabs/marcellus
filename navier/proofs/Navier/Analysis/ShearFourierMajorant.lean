import Navier.Analysis.ShearFourierStress
import Navier.Analysis.ShearFlow

/-!
# Testing Fourier trajectories against a three-dimensional competitor

The derivative loses one frequency weight. The competitor supplies this
weight through its form norm. After summing all absolute values, one use of
Young's inequality leaves exactly one copy of the dissipation.
-/

namespace Navier.Shear.Nonlinear.Fourier

open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {T : ℝ}

def e3 (x : Wave → Vec) : ℝ := (∑' l, ‖x l‖^2) / 2

def d3 (x : Wave → Vec) : ℝ := (∑' l, weight l * ‖x l‖^2) / 2

def dtRow (x : Wave → Vec) (g : K → Path T) (s : Set.Icc (0 : ℝ) T) (k : K) : ℝ :=
  ⟪x (0,k), g k s⟫_ℝ / 2

/-- Only the shear coupling survives on the streamwise-independent rows.
The two neighbors contribute the vertical component to the streamwise one. -/
def linRow (x : Wave → Vec) (y : Series T) (s : Set.Icc (0 : ℝ) T) (k : K) : ℝ :=
  ⟪(-d k) • x (0,k) + (-6 : ℝ) •
    !₂[x (0,k-(0,1)) 2 + x (0,k+(0,1)) 2, 0, 0], coeff k y s⟫_ℝ / 2

def driftRow (x : Wave → Vec) (y : Series T) (s : Set.Icc (0 : ℝ) T) (k : K) : ℝ :=
  linRow x y s k + (∑' l, stressTerm x y s k l).re / 2

private def radius (x : Wave → Vec) : ℝ := Real.sqrt (2 * (e3 x + d3 x))

private theorem radius_nonneg (x : Wave → Vec) : 0 ≤ radius x := Real.sqrt_nonneg _

theorem e3_nonneg (x : Wave → Vec) : 0 ≤ e3 x :=
  div_nonneg (tsum_nonneg fun _ => sq_nonneg _) (by norm_num)

theorem d3_nonneg (x : Wave → Vec) : 0 ≤ d3 x := by
  unfold d3 weight
  positivity

private theorem radius_sq (x : Wave → Vec) : radius x ^ 2 = 2 * (e3 x + d3 x) :=
  Real.sq_sqrt (mul_nonneg zero_le_two (add_nonneg (e3_nonneg _) (d3_nonneg _)))

private theorem norm_le_radius (x : Wave → Vec) (hx : Summable fun l => ‖x l‖^2) (l : Wave) :
    ‖x l‖ ≤ radius x := by
  apply Real.le_sqrt_of_sq_le
  have e := hx.le_tsum l (fun _ _ => sq_nonneg _)
  unfold e3
  linarith only [e, d3_nonneg x]

private theorem weighted_le_radius (x : Wave → Vec) (hx : Summable fun l => ‖x l‖^2)
    (hd : Summable fun l => weight l * ‖x l‖^2) (k : K) :
    wt k * ‖x (0,k)‖ ≤ radius x := by
  by_cases hk : k = 0
  · rw [hk, show wt 0 = 1 by simp [wt, d], one_mul]
    exact norm_le_radius x hx _
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, wt_sq hk, show d k = weight (0,k) by simp [weight, d]]
  have e := hd.le_tsum (0,k) (fun _ _ => by unfold weight; positivity)
  unfold d3
  linarith only [e, e3_nonneg x]

private theorem half_inner (u v : Vec) : |⟪u, v⟫_ℝ / 2| ≤ ‖u‖ * ‖v‖ := by
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [abs_real_inner_le_norm u v, abs_nonneg ⟪u, v⟫_ℝ]

private theorem dt_bound (x : Wave → Vec) (hx : Summable fun l => ‖x l‖^2)
    (hd : Summable fun l => weight l * ‖x l‖^2) (g : K → Path T)
    (s : Set.Icc (0 : ℝ) T) (k : K) :
    |dtRow x g s k| ≤ radius x * (‖g k‖ / wt k) := by
  refine (half_inner _ _).trans ?_
  rw [← mul_div_assoc, le_div_iff₀ (wt_pos k), mul_right_comm, mul_comm ‖x (0,k)‖]
  exact mul_le_mul (weighted_le_radius x hx hd k) ((g k).norm_coe_le_norm s)
    (norm_nonneg _) (radius_nonneg _)

private theorem axial_norm (z : ℂ) : ‖(!₂[z,0,0] : Vec)‖ = ‖z‖ := by
  have h : ![z,0,0] 2 = 0 := rfl
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, h]

private theorem lin_bound (x : Wave → Vec) (hx : Summable fun l => ‖x l‖^2)
    (hd : Summable fun l => weight l * ‖x l‖^2) (y : Series T)
    (s : Set.Icc (0 : ℝ) T) (k : K) :
    |linRow x y s k| ≤ 13 * radius x * ‖y k‖ := by
  have hr := radius_nonneg x
  have hwt := wt_pos k
  have hw : d k ≤ wt k ^ 2 := by
    by_cases hk : k = 0
    · simp [hk, d, wt]
    exact (wt_sq hk).symm.le
  have hdiff : d k * ‖x (0,k)‖ ≤ radius x * wt k := by
    calc
      _ ≤ wt k ^ 2 * ‖x (0,k)‖ := by gcongr
      _ = wt k * ‖x (0,k)‖ * wt k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (weighted_le_radius x hx hd k) hwt.le
  have hax (l : Wave) : ‖x l 2‖ ≤ radius x :=
    (PiLp.norm_apply_le (x l) _).trans (norm_le_radius x hx l)
  have hshift : ‖x (0,k-(0,1)) 2 + x (0,k+(0,1)) 2‖ ≤ 2 * radius x := by
    rw [two_mul]
    exact (norm_add_le _ _).trans (add_le_add (hax _) (hax _))
  unfold linRow
  refine (half_inner _ _).trans ?_
  rw [← coeff_norm k, mul_comm _ (wt k), ← mul_assoc]
  refine mul_le_mul ((norm_add_le _ _).trans ?_) ((coeff k y).norm_coe_le_norm s)
    (norm_nonneg _) (by positivity)
  rw [norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg (d_nonneg k), axial_norm,
    norm_neg, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
  linarith only [hdiff, hshift, le_mul_of_one_le_right hr (one_le_wt k)]

private theorem drift_bound (x : Wave → Vec) (hx : Summable fun l => ‖x l‖^2)
    (hd : Summable fun l => weight l * ‖x l‖^2) (y : Series T)
    (s : Set.Icc (0 : ℝ) T) (k : K) :
    |driftRow x y s k| ≤ (13 * radius x + e3 x) * ‖y k‖ := by
  rw [driftRow, add_mul, mul_comm (e3 x)]
  exact (abs_add_le _ _).trans (add_le_add (lin_bound x hx hd y s k)
    (stress_row_le x hx y s k))

theorem dt_majorant (x : Wave → Vec) (hx : Summable fun l => ‖x l‖^2)
    (hd : Summable fun l => weight l * ‖x l‖^2) (g : K → Path T)
    (hg : Summable fun k => ‖g k‖ / wt k) :
    ∃ m : K → ℝ, Summable m ∧ ∀ k s, |dtRow x g s k| ≤ m k :=
  ⟨_, hg.mul_left (radius x), fun k s => dt_bound x hx hd g s k⟩

theorem drift_majorant (x : Wave → Vec) (hx : Summable fun l => ‖x l‖^2)
    (hd : Summable fun l => weight l * ‖x l‖^2) (y : Series T) :
    ∃ m : K → ℝ, Summable m ∧ ∀ k s, |driftRow x y s k| ≤ m k :=
  ⟨_, (series_summable y).mul_left (13 * radius x + e3 x),
    fun k s => drift_bound x hx hd y s k⟩

theorem dt_summable (x : Wave → Vec) (hx : Summable fun l => ‖x l‖^2)
    (hd : Summable fun l => weight l * ‖x l‖^2) (g : K → Path T)
    (hg : Summable fun k => ‖g k‖ / wt k) (s : Set.Icc (0 : ℝ) T) :
    Summable (dtRow x g s) := by
  obtain ⟨_, hm, hb⟩ := dt_majorant x hx hd g hg
  exact hm.of_norm_bounded fun k => by rw [Real.norm_eq_abs]; exact hb k s

theorem drift_summable (x : Wave → Vec) (hx : Summable fun l => ‖x l‖^2)
    (hd : Summable fun l => weight l * ‖x l‖^2) (y : Series T) (s : Set.Icc (0 : ℝ) T) :
    Summable (driftRow x y s) := by
  obtain ⟨_, hm, hb⟩ := drift_majorant x hx hd y
  exact hm.of_norm_bounded fun k => by rw [Real.norm_eq_abs]; exact hb k s

/-- The same constant works for every finite test truncation, all times and
all three-dimensional form-domain competitors on the prescribed energy ball. -/
theorem uniform_rows (y : Series T) (g : K → Path T)
    (hg : Summable fun k => ‖g k‖ / wt k) (M : ℝ) :
    ∃ C : ℝ, ∀ (S : Finset K) (x : Wave → Vec),
      Summable (fun l => ‖x l‖^2) → Summable (fun l => weight l * ‖x l‖^2) →
      e3 x ≤ M^2 → ∀ s, (∑ k ∈ S, (|dtRow x g s k| + |driftRow x y s k|)) ≤ C + d3 x := by
  let G := ∑' k, ‖g k‖ / wt k
  refine ⟨(G + 13 * ‖y‖)^2 / 2 + M^2 * (1 + ‖y‖), ?_⟩
  intro S x hx hd hM s
  have hrad := radius_nonneg x
  have he := e3_nonneg x
  have hG : (∑ k ∈ S, ‖g k‖ / wt k) ≤ G :=
    hg.sum_le_tsum S (fun k _ => div_nonneg (norm_nonneg _) (wt_pos k).le)
  have hY : (∑ k ∈ S, ‖y k‖) ≤ ‖y‖ :=
    ((series_summable y).sum_le_tsum S (fun _ _ => norm_nonneg _)).trans_eq (tsum_norm y)
  calc
    _ ≤ ∑ k ∈ S, (radius x * (‖g k‖ / wt k) + (13 * radius x + e3 x) * ‖y k‖) :=
      Finset.sum_le_sum fun k _ =>
        add_le_add (dt_bound x hx hd g s k) (drift_bound x hx hd y s k)
    _ ≤ radius x * G + (13 * radius x + e3 x) * ‖y‖ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      gcongr
    _ ≤ _ := by
      nlinarith only [sq_nonneg (radius x - (G + 13 * ‖y‖)), radius_sq x,
        mul_le_mul_of_nonneg_right hM (show 0 ≤ 1 + ‖y‖ by positivity)]

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.dt_majorant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.dt_majorant

/-- info: 'Navier.Shear.Nonlinear.Fourier.drift_majorant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.drift_majorant

/-- info: 'Navier.Shear.Nonlinear.Fourier.dt_summable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.dt_summable

/-- info: 'Navier.Shear.Nonlinear.Fourier.drift_summable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.drift_summable

/-- info: 'Navier.Shear.Nonlinear.Fourier.uniform_rows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.uniform_rows
