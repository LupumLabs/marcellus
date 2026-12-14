import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sharp charge correction in a periodic product direction

Current `q v` is carried by the edge from `v` to `v - 1`, so the signed inflow
at `v` is `q (v + 1) - q v`. Direction-constant conductance makes zero mean
the condition selecting the cycle gradient flux. All sums count the represented
edges, including the wrap edge.

For a cycle times a finite transverse graph the proof compares the reflection-odd
part of a potential with a one-dimensional solution on half the cycle.
`sharp_balanced_inverse` gives the attained norm on all balanced inputs when the
transverse graph is symmetric and connected. `cartesian_density_bound` gives
the corresponding finite-volume estimate.
-/

namespace Mhd.PeriodicChargeCorrection

open scoped BigOperators

/-- Length of the shorter arc from zero to offset `k` in the range `0 ≤ k < n`. -/
def arcDistance (n k : ℕ) : ℕ := min k (n - k)

noncomputable def kappa (n : ℕ) : ℝ := ((n ^ 2 / 4 : ℕ) : ℝ) / n

private theorem distance_sum_step (n : ℕ) :
    (∑ k ∈ Finset.range (n + 2), arcDistance (n + 2) k) =
      (∑ k ∈ Finset.range n, arcDistance n k) + n + 1 := by
  rw [Finset.sum_range_succ']
  have inner : (∑ k ∈ Finset.range (n + 1), arcDistance (n + 2) (k + 1)) =
      ∑ k ∈ Finset.range (n + 1), (arcDistance n k + 1) := by
    apply Finset.sum_congr rfl
    intro k hk
    have := Finset.mem_range.mp hk
    unfold arcDistance
    omega
  rw [inner, Finset.sum_add_distrib, Finset.sum_range_succ (arcDistance n)]
  simp [arcDistance, Nat.add_assoc]

theorem distance_sum_halves (n : ℕ) :
    (∑ k ∈ Finset.range n, arcDistance n k) = (n / 2) * (n - n / 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [arcDistance]
  | more n ih _ =>
    rw [distance_sum_step, ih]
    have half : (n + 2) / 2 = n / 2 + 1 := by omega
    have other : n + 2 - (n / 2 + 1) = n - n / 2 + 1 := by omega
    rw [half, other, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega

private theorem half_product (n : ℕ) : (n / 2) * (n - n / 2) = n ^ 2 / 4 := by
  obtain ⟨k, rfl | rfl⟩ := n.even_or_odd'
  · have half : 2 * k / 2 = k := by omega
    rw [half, show 2 * k - k = k by omega, show (2 * k) ^ 2 = k * k * 4 by ring]
    simp
  · have half : (2 * k + 1) / 2 = k := by omega
    rw [half, show 2 * k + 1 - k = k + 1 by omega,
      show (2 * k + 1) ^ 2 = k * (k + 1) * 4 + 1 by ring]
    omega

theorem distance_sum (n : ℕ) :
    (∑ k : Fin n, (arcDistance n k.val : ℝ)) = ((n ^ 2 / 4 : ℕ) : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (arcDistance n k : ℝ))]
  exact_mod_cast (distance_sum_halves n).trans (half_product n)

open Fin.NatCast

variable {n : ℕ} [NeZero n]

private theorem nat_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)

private theorem real_pos : (0 : ℝ) < n := by exact_mod_cast (nat_pos (n := n))

private theorem cast_val (i : Fin n) : (i.val : Fin n) = i := by
  apply Fin.ext
  rw [Fin.val_natCast, Nat.mod_eq_of_lt i.isLt]

private theorem next_val (i : Fin n) : (i + 1).val = (i.val + 1) % n := by
  rw [← Fin.val_natCast (i.val + 1) n, Nat.cast_add, Nat.cast_one, cast_val]

noncomputable def incidence (q : Fin n → ℝ) (v : Fin n) : ℝ := q (v + 1) - q v

theorem incidence_balanced (q : Fin n → ℝ) : ∑ v, incidence q v = 0 := by
  change (∑ v, (q (v + 1) - q v)) = 0
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact Equiv.sum_comp (Equiv.addRight (1 : Fin n)) q

private theorem path_bound (q : Fin n → ℝ) (ε : ℝ) (localBound : ∀ i, |incidence q i| ≤ ε)
    (v : Fin n) (k : ℕ) : |q (v + (k : Fin n)) - q v| ≤ (k : ℝ) * ε := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, Nat.cast_succ, ← add_assoc, add_mul, one_mul]
    exact (abs_sub_le _ (q (v + (k : Fin n))) _).trans
      ((add_le_add (localBound (v + (k : Fin n))) ih).trans_eq (add_comm ..))

private theorem both_arcs (q : Fin n → ℝ) (ε : ℝ) (localBound : ∀ i, |incidence q i| ≤ ε)
    (v k : Fin n) : |q v - q (v + k)| ≤ (arcDistance n k.val : ℝ) * ε := by
  have first := path_bound q ε localBound v k.val
  rw [cast_val, abs_sub_comm] at first
  have second := path_bound q ε localBound (v + k) (n - k.val)
  have wrap : v + k + ((n - k.val : ℕ) : Fin n) = v := by
    calc v + k + ((n - k.val : ℕ) : Fin n) = v + ((k.val + (n-k.val) : ℕ) : Fin n) := by
          rw [Nat.cast_add, cast_val, add_assoc]
         _ = v := by rw [Nat.add_sub_of_le k.isLt.le, Fin.natCast_self, add_zero]
  rw [wrap] at second
  unfold arcDistance
  rcases le_total k.val (n - k.val) with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

/-- Mean-zero current with an inflow cap satisfies the sharp pointwise bound.
Only the two cyclic paths and their lengths enter the proof. -/
theorem flux_bound (q : Fin n → ℝ) (meanZero : ∑ i, q i = 0) (ε : ℝ)
    (localBound : ∀ i, |incidence q i| ≤ ε) (v : Fin n) : |q v| ≤ kappa n * ε := by
  have total : (∑ k : Fin n, (q v - q (v + k))) = (n : ℝ) * q v := by
    have translate : (∑ k : Fin n, q (v + k)) = ∑ k, q k := Equiv.sum_comp (Equiv.addLeft v) q
    rw [Finset.sum_sub_distrib, translate, meanZero]
    simp
  have h : (n : ℝ) * |q v| ≤ ((n ^ 2 / 4 : ℕ) : ℝ) * ε := calc
    _ = |∑ k : Fin n, (q v - q (v + k))| := by rw [total, abs_mul, abs_of_pos real_pos]
    _ ≤ ∑ k : Fin n, |q v - q (v + k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin n, (arcDistance n k.val : ℝ) * ε :=
      Finset.sum_le_sum fun k _ => both_arcs q ε localBound v k
    _ = _ := by rw [← Finset.sum_mul, distance_sum]
  calc
    |q v| ≤ ((n ^ 2 / 4 : ℕ) : ℝ) * ε / n :=
      (le_div_iff₀ real_pos).mpr ((mul_comm _ _).trans_le h)
    _ = _ := by unfold kappa; ring

/-- Signed inflow and the circulation condition defining a homogeneous cycle correction. -/
structure IsCorrection (b q : Fin n → ℝ) : Prop where
  inflow : incidence q = b
  mean_zero : ∑ i, q i = 0

private noncomputable def center (f : Fin n → ℝ) (v : Fin n) : ℝ :=
  f v - (∑ i, f i) / n

private theorem center_sum (f : Fin n → ℝ) : ∑ i, center f i = 0 := by
  simp only [center, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [ne_of_gt (real_pos (n := n))]
  ring

private theorem incidence_center (f : Fin n → ℝ) : incidence (center f) = incidence f := by
  funext v
  unfold incidence center
  ring

private noncomputable def prefixSum (b : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, b (j : Fin n)

private theorem prefixSum_full (b : Fin n → ℝ) : prefixSum b n = ∑ i, b i := by
  rw [prefixSum, ← Fin.sum_univ_eq_sum_range]
  simp only [cast_val]

/-- Integrate the balanced residual once around the cycle and remove the constant circulation. -/
noncomputable def correction (b : Fin n → ℝ) : Fin n → ℝ :=
  center (fun i => prefixSum b i.val)

theorem correction_spec (b : Fin n → ℝ) (balance : ∑ v, b v = 0) :
    IsCorrection b (correction b) := by
  refine ⟨?_, center_sum _⟩
  rw [correction, incidence_center]
  funext i
  change prefixSum b (i + 1).val - prefixSum b i.val = b i
  have step : prefixSum b (i.val + 1) = prefixSum b i.val + b i := by
    simp only [prefixSum, Finset.sum_range_succ, cast_val]
  by_cases small : i.val + 1 < n
  · rw [next_val, Nat.mod_eq_of_lt small, step]
    ring
  · have last : i.val + 1 = n := by have := i.isLt; omega
    rw [next_val, last, Nat.mod_self]
    rw [last, prefixSum_full, balance] at step
    simpa [prefixSum] using (show -prefixSum b i.val = b i by linarith only [step])

theorem correction_unique {b q : Fin n → ℝ} (h : IsCorrection b q) : q = correction b := by
  have balance : ∑ i, b i = 0 := h.inflow ▸ incidence_balanced q
  have solution := correction_spec b balance
  let g := fun i => q i - correction b i
  have mean : ∑ i, g i = 0 := by
    simp only [g, Finset.sum_sub_distrib, h.mean_zero, solution.mean_zero, sub_self]
  have cap (i : Fin n) : |incidence g i| ≤ 0 := by
    have eq : incidence g i = incidence q i - incidence (correction b) i := by
      unfold incidence g; ring
    rw [eq, h.inflow, solution.inflow, sub_self, abs_zero]
  funext i
  have bound := flux_bound g mean 0 cap i
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa only [mul_zero] using bound))

/-- For every positive constant conductance the same circulation condition
selects the flux induced by an oriented potential difference. -/
theorem gradient_iff_mean_zero (q : Fin n → ℝ) (c : ℝ) (hc : 0 < c) :
    (∃ p : Fin n → ℝ, ∀ v, q v = c * (p (v - 1) - p v)) ↔ ∑ v, q v = 0 := by
  constructor
  · rintro ⟨p, potential⟩
    have perm : (∑ v : Fin n, p (v - 1)) = ∑ v, p v := by
      simp_rw [sub_eq_add_neg]
      exact Equiv.sum_comp (Equiv.addRight (-1 : Fin n)) p
    simp_rw [potential]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, perm, sub_self, mul_zero]
  · intro mean
    let b := fun v => q v / c
    have balanced : ∑ v, b v = 0 := by simp only [b, div_eq_mul_inv, ← Finset.sum_mul, mean, zero_mul]
    let f := correction b
    refine ⟨fun v => -f (v + 1), fun v => ?_⟩
    have step : f (v + 1) - f v = q v / c := congrFun (correction_spec b balanced).inflow v
    change q v = c * (-f (v - 1 + 1) - -f (v + 1))
    rw [sub_add_cancel, neg_sub_neg, step]
    field_simp

private theorem distance_step (i : Fin n) :
    |(arcDistance n (i + 1).val : ℝ) - (arcDistance n i.val : ℝ)| ≤ 1 := by
  have ha : arcDistance n (i + 1).val ≤ arcDistance n i.val + 1 ∧
      arcDistance n i.val ≤ arcDistance n (i + 1).val + 1 := by
    rw [next_val]
    have inCycle := i.isLt
    by_cases inside : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt inside]; unfold arcDistance; omega
    · rw [show i.val + 1 = n by omega, Nat.mod_self]; unfold arcDistance; omega
  have h₁ : (arcDistance n (i + 1).val : ℝ) ≤ (arcDistance n i.val : ℝ) + 1 := by exact_mod_cast ha.1
  have h₂ : (arcDistance n i.val : ℝ) ≤ (arcDistance n (i + 1).val : ℝ) + 1 := by exact_mod_cast ha.2
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

/-- Centered distance from the chosen edge. Its signed inflow has unit cap,
with a flat antipodal step when the length is odd. -/
noncomputable def tentFlux (v : Fin n) : Fin n → ℝ :=
  center (fun i => -(arcDistance n (i - v).val : ℝ))

noncomputable def extremalResidual (v : Fin n) : Fin n → ℝ := incidence (tentFlux v)

theorem extremal_cap (v i : Fin n) : |extremalResidual v i| ≤ 1 := by
  unfold extremalResidual tentFlux
  rw [incidence_center]
  change |-(arcDistance n ((i + 1) - v).val : ℝ) - -(arcDistance n (i-v).val : ℝ)| ≤ 1
  rw [show (i+1)-v = (i-v)+1 by simp [sub_eq_add_neg, add_right_comm], neg_sub_neg, abs_sub_comm]
  exact distance_step (i-v)

theorem tent_at_origin (v : Fin n) : tentFlux v v = kappa n := by
  have translate : (∑ i : Fin n, (arcDistance n (i - v).val : ℝ)) =
      ∑ i : Fin n, (arcDistance n i.val : ℝ) := by
    simp_rw [sub_eq_add_neg]
    exact Equiv.sum_comp (Equiv.addRight (-v)) (fun i : Fin n => (arcDistance n i.val : ℝ))
  rw [tentFlux, center, sub_self, Finset.sum_neg_distrib, translate, distance_sum]
  simp [arcDistance, kappa]
  ring

theorem extremal_spec (v : Fin n) :
    (∑ i, extremalResidual v i) = 0 ∧ (∀ i, |extremalResidual v i| ≤ 1) ∧
      correction (extremalResidual v) v = kappa n := by
  have represents : IsCorrection (extremalResidual v) (tentFlux v) := ⟨rfl, center_sum _⟩
  exact ⟨incidence_balanced _, extremal_cap v, correction_unique represents ▸ tent_at_origin v⟩

/-- At every edge the sharp balanced-input infinity norm is attained by the
signed inflow of the centered distance profile. -/
theorem sharp_cycle (v : Fin n) :
    IsGreatest {x : ℝ | ∃ b : Fin n → ℝ, (∑ i, b i) = 0 ∧
      (∀ i, |b i| ≤ 1) ∧ x = |correction b v|} (kappa n) := by
  obtain ⟨balance, cap, value⟩ := extremal_spec v
  have nn : 0 ≤ kappa n := by unfold kappa; positivity
  refine ⟨⟨extremalResidual v, balance, cap, by rw [value, abs_of_nonneg nn]⟩, ?_⟩
  rintro x ⟨b, balanced, bound, rfl⟩
  have h := correction_spec b balanced
  have cap' : ∀ i, |incidence (correction b) i| ≤ 1 := by rw [h.inflow]; exact bound
  simpa only [mul_one] using flux_bound (correction b) h.mean_zero 1 cap' v

/-- An alternating residual has half its pointwise amplitude in the correction,
independently of the cycle length. -/
theorem alternating_correction (b : Fin n → ℝ) (flip : ∀ i, b (i + 1) = -b i) :
    correction b = fun i => -(b i) / 2 := by
  have translate : (∑ i : Fin n, b (i + 1)) = ∑ i, b i := Equiv.sum_comp (Equiv.addRight 1) b
  simp only [flip, Finset.sum_neg_distrib] at translate
  have balanced : ∑ i, b i = 0 := by linarith only [translate]
  symm
  apply correction_unique
  constructor
  · funext i
    change -(b (i + 1)) / 2 - -(b i) / 2 = b i
    rw [flip]
    ring
  · simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_neg_distrib, balanced, neg_zero, zero_mul]

/-- The even and odd closed forms expose the size dependence without a floor. -/
theorem kappa_even (a : ℕ) : kappa (2 * a) = (a : ℝ) / 2 := by
  unfold kappa
  rw [← half_product, show 2 * a / 2 = a by omega, show 2 * a - a = a by omega]
  by_cases za : a = 0
  · simp [za]
  · have ha : (a : ℝ) ≠ 0 := by exact_mod_cast za
    push_cast
    field_simp

theorem kappa_odd (a : ℕ) :
    kappa (2 * a + 1) = ((2 : ℝ) * a + 1) / 4 - 1 / (4 * (2 * a + 1)) := by
  unfold kappa
  rw [← half_product, show (2 * a + 1) / 2 = a by omega,
    show 2 * a + 1 - a = a + 1 by omega]
  push_cast
  have hp : 0 < (2 : ℝ) * a + 1 := by positivity
  field_simp
  ring

theorem kappa_le_quarter (k : ℕ) : kappa k ≤ (k : ℝ) / 4 := by
  obtain ⟨a, rfl | rfl⟩ := k.even_or_odd'
  · rw [kappa_even]; push_cast; linarith
  · rw [kappa_odd]; push_cast
    have : 0 ≤ 1 / (4 * ((2 : ℝ) * a + 1)) := by positivity
    linarith only [this]

/-- Represented volume is face area times spacing. This converts the incidence
cap to a flux-density bound on a side of physical length `n * h`. -/
theorem density_bound (q f : Fin n → ℝ) (A h F : ℝ) (hA : 0 < A) (hh : 0 ≤ h)
    (hF : 0 ≤ F) (sol : IsCorrection (fun i => A * h * f i) q)
    (cap : ∀ i, |f i| ≤ F) (v : Fin n) :
    |q v| / A ≤ h * kappa n * F ∧ h * kappa n * F ≤ ((n : ℝ) * h) / 4 * F := by
  have localCap (i : Fin n) : |incidence q i| ≤ A * h * F := by
    rw [sol.inflow, abs_mul, abs_of_nonneg (mul_nonneg hA.le hh)]
    exact mul_le_mul_of_nonneg_left (cap i) (mul_nonneg hA.le hh)
  refine ⟨(div_le_iff₀ hA).mpr ?_, ?_⟩
  · exact (flux_bound q sol.mean_zero _ localCap v).trans_eq (by ring)
  · have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (kappa_le_quarter n) hh) hF
    linarith only [this]

/-- At fixed unit spacing and cap, the response grows with the represented side. -/
theorem kappa_unbounded (M : ℝ) : ∃ k : ℕ, 3 ≤ k ∧ M < kappa k := by
  obtain ⟨a, ha⟩ := exists_nat_gt (2 * M)
  refine ⟨2 * (a + 2), by omega, ?_⟩
  rw [kappa_even]
  push_cast
  linarith

/-- The centered row of the cycle gradient Green operator, evaluated at edge zero. -/
noncomputable def greenRow (i : Fin n) : ℝ := ((i.val : ℝ) - ((n : ℝ) - 1) / 2) / n

private theorem green_step (i : Fin n) :
    greenRow i - greenRow (i + 1) = (if i + 1 = 0 then 1 else 0) - 1 / (n : ℝ) := by
  by_cases inside : i.val + 1 < n
  · have next : (i + 1).val = i.val + 1 := (next_val i).trans (Nat.mod_eq_of_lt inside)
    have positive : i + 1 ≠ 0 := by intro h; rw [h, Fin.val_zero] at next; omega
    rw [if_neg positive]
    unfold greenRow
    rw [next, Nat.cast_add, Nat.cast_one]
    ring
  · have last : i.val + 1 = n := by have := i.isLt; omega
    have wrapped : i + 1 = 0 := Fin.ext (by rw [next_val, last, Nat.mod_self, Fin.val_zero])
    have h : (i.val : ℝ) + 1 = n := by exact_mod_cast last
    rw [if_pos wrapped, wrapped]
    unfold greenRow
    simp only [Fin.val_zero, Nat.cast_zero]
    field_simp [ne_of_gt (real_pos (n := n))]
    linarith only [h]

omit [NeZero n] in
theorem green_reflect (i : Fin n) : greenRow i.rev = -greenRow i := by
  have hNat : i.rev.val + i.val + 1 = n := by rw [Fin.val_rev]; have := i.isLt; omega
  have h : (i.rev.val : ℝ) + i.val + 1 = n := by exact_mod_cast hNat
  unfold greenRow
  rw [← neg_div]
  congr 1
  linarith only [h]

/-- Discrete summation by parts identifies the row without inverting a matrix. -/
theorem green_pair_incidence (q : Fin n → ℝ) :
    ∑ i, greenRow i * incidence q i = q 0 - (1 / (n : ℝ)) * ∑ i, q i := by
  have translate (f : Fin n → ℝ) : (∑ i : Fin n, f (i + 1)) = ∑ i, f i :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin n)) f
  calc
    _ = ∑ i, (greenRow i * q (i + 1) - greenRow i * q i) := by simp only [incidence, mul_sub]
    _ = ∑ i, (greenRow i * q (i + 1) - greenRow (i + 1) * q (i + 1)) := by
      simp only [Finset.sum_sub_distrib]
      rw [translate (fun i => greenRow i * q i)]
    _ = ∑ i, ((if i + 1 = 0 then 1 else 0) - 1 / (n : ℝ)) * q (i + 1) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← sub_mul, green_step]
    _ = ∑ i : Fin n, ((if i = 0 then 1 else 0) - 1 / (n : ℝ)) * q i :=
      translate (fun i => ((if i = 0 then 1 else 0) - 1 / (n : ℝ)) * q i)
    _ = _ := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ite_mul, one_mul, zero_mul]
      simp

theorem green_pair (b : Fin n → ℝ) (balanced : ∑ i, b i = 0) :
    ∑ i, greenRow i * b i = correction b 0 := by
  have h := correction_spec b balanced
  simpa only [h.inflow, h.mean_zero, mul_zero, sub_zero] using green_pair_incidence (correction b)

omit [NeZero n] in
private theorem sum_reflect (f : Fin n → ℝ) : (∑ i : Fin n, f i.rev) = ∑ i, f i :=
  Equiv.sum_comp Fin.revPerm f

/-- A bounded longitudinal profile can be unbalanced after transverse averaging.
Its reflection-odd part is balanced, has the same row response, and retains its cap. -/
theorem green_bound (g : Fin n → ℝ) (ε : ℝ) (cap : ∀ i, |g i| ≤ ε) :
    |∑ i, greenRow i * g i| ≤ kappa n * ε := by
  let b := fun i : Fin n => (g i - g i.rev) / 2
  have balanced : (∑ i, b i) = 0 := by
    simp only [b, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, sum_reflect, sub_self,
      zero_mul]
  have bounded (i : Fin n) : |b i| ≤ ε := by
    obtain ⟨lo, hi⟩ := abs_le.mp (cap i)
    obtain ⟨lo', hi'⟩ := abs_le.mp (cap i.rev)
    exact abs_le.mpr ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
  have flip : (∑ i : Fin n, greenRow i * g i.rev) = -(∑ i, greenRow i * g i) := calc
    _ = ∑ i : Fin n, -(greenRow i.rev * g i.rev) := by simp only [green_reflect, neg_mul, neg_neg]
    _ = _ := by rw [Finset.sum_neg_distrib, sum_reflect (fun i => greenRow i * g i)]
  have pair : (∑ i, greenRow i * b i) = ∑ i, greenRow i * g i := calc
    _ = ∑ i : Fin n, (greenRow i * g i - greenRow i * g i.rev) * (2 : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [b]
      ring
    _ = _ := by rw [← Finset.sum_mul, Finset.sum_sub_distrib, flip]; ring
  have h := correction_spec b balanced
  have localCap : ∀ i, |incidence (correction b) i| ≤ ε := by rw [h.inflow]; exact bounded
  rw [← pair, green_pair b balanced]
  exact flux_bound _ h.mean_zero ε localCap 0

private theorem weighted_cap {ι : Type*} [Fintype ι] (a f : ι → ℝ) (ε : ℝ)
    (cap : ∀ i, |f i| ≤ ε) : |∑ i, a i * f i| ≤ (∑ i, |a i|) * ε := calc
  _ ≤ ∑ i, |a i * f i| := Finset.abs_sum_le_sum_abs _ _
  _ ≤ ∑ i, |a i| * ε := Finset.sum_le_sum fun i _ =>
    (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (cap i) (abs_nonneg _))
  _ = _ := (Finset.sum_mul ..).symm

theorem green_mass : (∑ i : Fin n, |greenRow i|) = kappa n := by
  have nn : 0 ≤ kappa n := by unfold kappa; positivity
  refine le_antisymm ?_ ?_
  · let s := fun i : Fin n => if greenRow i < 0 then (-1 : ℝ) else 1
    have hit (i : Fin n) : greenRow i * s i = |greenRow i| := by
      by_cases neg : greenRow i < 0
      · simp [s, neg, abs_of_neg neg]
      · simp [s, neg, abs_of_nonneg (le_of_not_gt neg)]
    have cap (i : Fin n) : |s i| ≤ 1 := by unfold s; split <;> norm_num
    have pos : 0 ≤ ∑ i : Fin n, |greenRow i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    simpa only [hit, abs_of_nonneg pos, mul_one] using green_bound s 1 cap
  · obtain ⟨balance, cap, value⟩ := extremal_spec (0 : Fin n)
    simpa only [green_pair _ balance, value, abs_of_nonneg nn, mul_one] using
      weighted_cap greenRow (extremalResidual (0 : Fin n)) 1 cap

variable {T : Type*} [Fintype T]

/-- One output edge of a finite Cartesian array, indexed by longitudinal and transverse coordinates. -/
noncomputable def productResponse (K b : Fin n → T → ℝ) : ℝ := ∑ i, ∑ t, K i t * b i t

def productAmplitudes (K : Fin n → T → ℝ) : Set ℝ :=
  {x | ∃ b : Fin n → T → ℝ, (∑ i, ∑ t, b i t) = 0 ∧
    (∀ i t, |b i t| ≤ 1) ∧ x = |productResponse K b|}

/-- A transverse row with one sign at each longitudinal index has the same
absolute mass as its marginal. This is the finite implication used by the
Cartesian Green-kernel argument. -/
theorem product_bound (K b : Fin n → T → ℝ)
    (marginal : ∀ i, ∑ t, K i t = greenRow i)
    (sameSign : ∀ i, (∀ t, 0 ≤ K i t) ∨ (∀ t, K i t ≤ 0))
    (ε : ℝ) (cap : ∀ i t, |b i t| ≤ ε) :
    |productResponse K b| ≤ kappa n * ε := by
  have mass (i : Fin n) : (∑ t, |K i t|) = |greenRow i| := by
    rw [← marginal]
    rcases sameSign i with pos | neg
    · simp only [abs_of_nonneg (Finset.sum_nonneg fun t _ => pos t), abs_of_nonneg (pos _)]
    · simp only [abs_of_nonpos (Finset.sum_nonpos fun t _ => neg t), abs_of_nonpos (neg _),
        Finset.sum_neg_distrib]
  calc
    _ ≤ ∑ i, |∑ t, K i t * b i t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |greenRow i| * ε := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [mass] using weighted_cap (K i) (b i) ε (cap i)
    _ = _ := by rw [← Finset.sum_mul, green_mass]

/-- The extremizing residual is constant in the transverse coordinates.
Sharpness holds even with the global balance restriction. -/
theorem sharp_product_row (K : Fin n → T → ℝ)
    (marginal : ∀ i, ∑ t, K i t = greenRow i)
    (sameSign : ∀ i, (∀ t, 0 ≤ K i t) ∨ (∀ t, K i t ≤ 0)) :
    IsGreatest (productAmplitudes K) (kappa n) := by
  obtain ⟨balanced, cap, value⟩ := extremal_spec (0 : Fin n)
  let b := fun (i : Fin n) (_ : T) => extremalResidual 0 i
  have balance : (∑ i, ∑ t, b i t) = 0 := by rw [Finset.sum_comm]; simp [b, balanced]
  have attains : productResponse K b = kappa n := by
    simp only [productResponse, b, ← Finset.sum_mul, marginal, green_pair _ balanced, value]
  have nn : 0 ≤ kappa n := by unfold kappa; positivity
  refine ⟨⟨b, balance, fun i _ => cap i, by rw [attains, abs_of_nonneg nn]⟩, ?_⟩
  rintro x ⟨f, _, bounded, rfl⟩
  simpa only [mul_one] using product_bound K f marginal sameSign 1 bounded

/-- Nonnegative transverse weights may depend on the longitudinal index.
Row normalization suffices for the sharp norm, with no transverse-size factor. -/
theorem sharp_product_weights (p : Fin n → T → ℝ) (nonneg : ∀ i t, 0 ≤ p i t)
    (normalized : ∀ i, ∑ t, p i t = 1) :
    IsGreatest (productAmplitudes (fun i t => greenRow i * p i t)) (kappa n) := by
  apply sharp_product_row
  · intro i
    rw [← Finset.mul_sum, normalized, mul_one]
  · intro i
    rcases le_total 0 (greenRow i) with pos | neg
    · exact Or.inl fun t => mul_nonneg pos (nonneg i t)
    · exact Or.inr fun t => mul_nonpos_of_nonpos_of_nonneg neg (nonneg i t)

/-- An exact longitudinal marginal alone allows arbitrarily large responses on
a fixed three-by-two array. The balanced transverse pair is invisible to that marginal. -/
theorem marginal_alone_unbounded (M : ℝ) : ∃ K : Fin 3 → Fin 2 → ℝ,
    (∀ i, ∑ t, K i t = greenRow i) ∧ ∃ x ∈ productAmplitudes K, M < x := by
  let s := fun t : Fin 2 => if t = 0 then (1 : ℝ) else -1
  let b := fun (i : Fin 3) (t : Fin 2) => if i = 1 then s t else 0
  let C := |M| + 1
  let K := fun (i : Fin 3) (t : Fin 2) => greenRow i / 2 + C * b i t
  have zeroRow (i : Fin 3) : ∑ t, b i t = 0 := by
    by_cases h : i = 1 <;> norm_num [b, s, h, Fin.sum_univ_two]
  have localCap (i : Fin 3) (t : Fin 2) : |b i t| ≤ 1 := by
    by_cases hi : i = 1 <;> by_cases ht : t = 0 <;> norm_num [b, s, hi, ht]
  have response : productResponse K b = 2 * C := by
    norm_num [productResponse, K, b, s, Fin.sum_univ_three, Fin.sum_univ_two, greenRow]
    ring
  refine ⟨K, ?_, |2 * C|, ⟨b, by simp only [zeroRow, Finset.sum_const_zero], localCap, by rw [response]⟩, ?_⟩
  · intro i
    simp only [K, Finset.sum_add_distrib, ← Finset.mul_sum, zeroRow, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · exact (lt_of_le_of_lt (le_abs_self M)
      (show |M| < 2 * C by dsimp [C]; linarith only [abs_nonneg M])).trans_le (le_abs_self _)

/-- Directional conductance `c` is constant. Transverse conductances may vary
with both transverse endpoints and stay constant along the periodic direction. -/
noncomputable def productLaplacian (c : ℝ) (w : T → T → ℝ) (u : Fin n → T → ℝ)
    (i : Fin n) (t : T) : ℝ :=
  c * ((u i t - u (i - 1) t) + (u i t - u (i + 1) t)) + ∑ s, w t s * (u i t - u i s)

private def lowerHalf (i : Fin n) : Prop := 2 * i.val + 1 ≤ n

private theorem last_on_wrap (i : Fin n) (wrap : i + 1 = 0) : i.val + 1 = n := by
  have eq := next_val i
  rw [wrap, Fin.val_zero] at eq
  by_contra h
  have inside : i.val + 1 < n := by have := i.isLt; omega
  rw [Nat.mod_eq_of_lt inside] at eq
  omega

private theorem prev_zero : (0 : Fin n) - 1 = (0 : Fin n).rev := by
  have h := last_on_wrap ((0 : Fin n) - 1) (sub_add_cancel 0 1)
  apply Fin.ext
  rw [Fin.val_rev, Fin.val_zero]
  omega

/-- On the first half of the cycle a reflection-odd subsolution is nonpositive.
The transverse graph only needs nonnegative weights. At a positive maximum of
smallest longitudinal index, the preceding neighbor is strictly smaller. -/
theorem half_strip_maximum (c : ℝ) (hc : 0 < c) (w : T → T → ℝ)
    (hw : ∀ t s, 0 ≤ w t s) (u : Fin n → T → ℝ)
    (odd : ∀ i t, u i.rev t = -u i t)
    (subsolution : ∀ i t, 2 * i.val + 1 < n → productLaplacian c w u i t ≤ 0)
    (i : Fin n) (t : T) (hi : 2 * i.val + 1 ≤ n) : u i t ≤ 0 := by
  classical
  by_contra! positive
  let H := Finset.univ.filter (fun x : Fin n × T => lowerHalf x.1)
  have mem (j : Fin n) (s : T) : (j, s) ∈ H ↔ 2 * j.val + 1 ≤ n := by simp [H, lowerHalf]
  obtain ⟨a, ha, largest⟩ := Finset.exists_max_image H (fun x => u x.1 x.2) ⟨(i,t), (mem i t).2 hi⟩
  let peaks := H.filter (fun x => u x.1 x.2 = u a.1 a.2)
  obtain ⟨⟨j,s⟩, hp, smallest⟩ := Finset.exists_min_image peaks (fun x => x.1.val)
    ⟨a, Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
  have ⟨inH, peak⟩ := Finset.mem_filter.mp hp
  change u j s = u a.1 a.2 at peak
  have half := (mem j s).1 inH
  have top (k : Fin n) (y : T) (h : 2 * k.val + 1 ≤ n) : u k y ≤ u j s :=
    (largest (k,y) ((mem k y).2 h)).trans_eq peak.symm
  have pos : 0 < u j s := positive.trans_le (top i t hi)
  have strictHalf : 2 * j.val + 1 < n := by
    by_contra h
    have fix : j.rev = j := Fin.ext (by rw [Fin.val_rev]; omega)
    have sign := odd j s
    rw [fix] at sign
    linarith only [pos, sign]
  have next : u (j + 1) s ≤ u j s := by
    have nextIndex : (j + 1).val = j.val + 1 := (next_val j).trans (Nat.mod_eq_of_lt (by omega))
    by_cases inHalf : 2 * (j + 1).val + 1 ≤ n
    · exact top (j + 1) s inHalf
    · have opposite : j + 1 = j.rev := Fin.ext (by rw [nextIndex, Fin.val_rev]; omega)
      rw [opposite, odd]
      linarith only [pos]
  have prev : u (j - 1) s < u j s := by
    by_cases atZero : j = 0
    · rw [atZero, prev_zero, odd]
      rw [atZero] at pos
      linarith only [pos]
    · have nz : j.val ≠ 0 := fun h => atZero (Fin.ext h)
      have idx : (j - 1).val < j.val := by rw [Fin.val_sub_one_of_ne_zero atZero]; omega
      have left : 2 * (j - 1).val + 1 ≤ n := by omega
      refine lt_of_le_of_ne (top _ s left) ?_
      intro eq
      have h := smallest (j - 1,s) (Finset.mem_filter.mpr ⟨(mem _ s).2 left, eq.trans peak⟩)
      exact (not_le_of_gt idx) h
  have transverse : 0 ≤ ∑ y, w s y * (u j s - u j y) :=
    Finset.sum_nonneg (fun y _ => mul_nonneg (hw s y) (sub_nonneg.mpr (top j y half)))
  have contradiction := subsolution j s strictHalf
  unfold productLaplacian at contradiction
  have rising := mul_pos hc (add_pos_of_pos_of_nonneg (sub_pos.mpr prev) (sub_nonneg.mpr next))
  linarith only [rising, transverse, contradiction]

/-- Source of the edge from zero to its predecessor, positive at the predecessor. -/
noncomputable def edgeDipole (i : Fin n) : ℝ :=
  (if i + 1 = 0 then 1 else 0) - (if i = 0 then 1 else 0)

def SolvesDipole (c : ℝ) (w : T → T → ℝ) (ρ : T → ℝ) (K : Fin n → T → ℝ) : Prop :=
  ∀ i t, productLaplacian c w K i t = c * edgeDipole i * ρ t

private theorem dipole_first_half (i : Fin n) (half : 2 * i.val + 1 ≤ n) : edgeDipole i ≤ 0 := by
  unfold edgeDipole
  by_cases wrap : i + 1 = 0
  · have last := last_on_wrap i wrap
    have zero : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    rw [if_pos wrap, if_pos zero]
    norm_num
  · rw [if_neg wrap]
    split <;> norm_num

theorem dipole_sameSign (c : ℝ) (hc : 0 < c) (w : T → T → ℝ) (hw : ∀ t s, 0 ≤ w t s)
    (ρ : T → ℝ) (hρ : ∀ t, 0 ≤ ρ t) (K : Fin n → T → ℝ) (odd : ∀ i t, K i.rev t = -K i t)
    (solves : SolvesDipole c w ρ K) (i : Fin n) : (∀ t, 0 ≤ K i t) ∨ (∀ t, K i t ≤ 0) := by
  have lap (j : Fin n) (t : T) (h : 2 * j.val + 1 ≤ n) : productLaplacian c w K j t ≤ 0 := by
    rw [solves]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc.le (dipole_first_half j h)) (hρ t)
  have sign := half_strip_maximum c hc w hw K odd (fun j t h => lap j t h.le)
  by_cases h : 2 * i.val + 1 ≤ n
  · exact Or.inr fun t => sign i t h
  · have revHalf : 2 * i.rev.val + 1 ≤ n := by rw [Fin.val_rev]; have := i.isLt; omega
    exact Or.inl fun t => by have bound := sign i.rev t revHalf; rw [odd] at bound; linarith

private theorem transverse_sum (w : T → T → ℝ) (sym : ∀ t s, w t s = w s t) (u : T → ℝ) :
    ∑ t, ∑ s, w t s * (u t - u s) = 0 := by
  have flip : (∑ t, ∑ s, w t s * (u t - u s)) = -(∑ t, ∑ s, w t s * (u t - u s)) := calc
    _ = ∑ s, ∑ t, w t s * (u t - u s) := Finset.sum_comm
    _ = ∑ s, ∑ t, -(w s t * (u s - u t)) := by
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro t _
      rw [sym t s]
      ring
    _ = _ := by simp only [Finset.sum_neg_distrib]
  linarith only [flip]

omit [NeZero n] in
private theorem odd_sum_zero (u : Fin n → ℝ) (odd : ∀ i, u i.rev = -u i) : ∑ i, u i = 0 := by
  have h := sum_reflect u
  simp only [odd, Finset.sum_neg_distrib] at h
  linarith only [h]

private theorem flat_zero (u : Fin n → ℝ) (mean : ∑ i, u i = 0) (flat : ∀ i, incidence u i = 0)
    (i : Fin n) : u i = 0 := by
  have cap (j : Fin n) : |incidence u j| ≤ 0 := by rw [flat, abs_zero]
  exact abs_nonpos_iff.mp (by simpa only [mul_zero] using flux_bound u mean 0 cap i)

private theorem harmonic_zero (u : Fin n → ℝ) (mean : ∑ i, u i = 0)
    (harm : ∀ i, (u i - u (i - 1)) + (u i - u (i + 1)) = 0) (i : Fin n) : u i = 0 := by
  let d := fun j => u (j - 1) - u j
  have total : ∑ j, d j = 0 := by
    simp only [d, Finset.sum_sub_distrib, sub_eq_zero]
    simp_rw [sub_eq_add_neg]
    exact Equiv.sum_comp (Equiv.addRight (-1 : Fin n)) u
  have dh (j : Fin n) : incidence d j = 0 := by
    change u (j + 1 - 1) - u (j + 1) - (u (j - 1) - u j) = 0
    rw [add_sub_cancel_right]
    linarith only [harm j]
  apply flat_zero u mean _ i
  intro j
  have h := flat_zero d total dh (j + 1)
  change u (j + 1 - 1) - u (j + 1) = 0 at h
  rw [add_sub_cancel_right] at h
  unfold incidence
  linarith only [h]

private theorem green_laplacian (i : Fin n) :
    (greenRow i - greenRow (i - 1)) + (greenRow i - greenRow (i + 1)) = edgeDipole i := by
  have prev := green_step (i - 1)
  rw [sub_add_cancel] at prev
  unfold edgeDipole
  linarith only [prev, green_step i]

/-- Summing a reflected product dipole row over a symmetric transverse graph
cancels its transverse Laplacian and yields exactly the centered cycle row. -/
theorem dipole_marginal (c : ℝ) (hc : 0 < c) (w : T → T → ℝ) (sym : ∀ t s, w t s = w s t)
    (ρ : T → ℝ) (normalized : ∑ t, ρ t = 1) (K : Fin n → T → ℝ)
    (odd : ∀ i t, K i.rev t = -K i t) (solves : SolvesDipole c w ρ K) (i : Fin n) :
    ∑ t, K i t = greenRow i := by
  let m := fun j => ∑ t, K j t
  have lap (j : Fin n) : (m j - m (j - 1)) + (m j - m (j + 1)) = edgeDipole j := by
    have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun t _ => solves j t)
    simp only [productLaplacian, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      transverse_sum w sym, normalized, mul_one, add_zero] at total
    exact mul_left_cancel₀ hc.ne' total
  let g := fun j => m j - greenRow j
  have meanM : ∑ j, m j = 0 := odd_sum_zero m (fun j => by simp only [m, odd, Finset.sum_neg_distrib])
  have mean : ∑ j, g j = 0 := by
    simp only [g, Finset.sum_sub_distrib, meanM, odd_sum_zero greenRow green_reflect, sub_self]
  apply sub_eq_zero.mp (harmonic_zero g mean _ i)
  intro j
  dsimp only [g]
  linarith only [lap j, green_laplacian j]

/-- An exact reflection-odd discrete dipole solution gives the attained sharp
norm on a cycle times any transverse graph with symmetric nonnegative weights. -/
theorem sharp_dipole_row (c : ℝ) (hc : 0 < c) (w : T → T → ℝ) (hw : ∀ t s, 0 ≤ w t s)
    (sym : ∀ t s, w t s = w s t) (ρ : T → ℝ) (hρ : ∀ t, 0 ≤ ρ t) (normalized : ∑ t, ρ t = 1)
    (K : Fin n → T → ℝ) (odd : ∀ i t, K i.rev t = -K i t) (solves : SolvesDipole c w ρ K) :
    IsGreatest (productAmplitudes K) (kappa n) :=
  sharp_product_row K (dipole_marginal c hc w sym ρ normalized K odd solves)
    (dipole_sameSign c hc w hw ρ hρ K odd solves)

/-- Longitudinal current induced by any represented product potential. -/
noncomputable def potentialFlux (c : ℝ) (p : Fin n → T → ℝ) (i : Fin n) (t : T) : ℝ :=
  c * (p (i - 1) t - p i t)

private theorem lap_linear (c : ℝ) (w : T → T → ℝ) (a d : ℝ) (p f : Fin n → T → ℝ)
    (i : Fin n) (t : T) :
    productLaplacian c w (fun j s => a * p j s + d * f j s) i t =
      a * productLaplacian c w p i t + d * productLaplacian c w f i t := by
  unfold productLaplacian
  have inner : (∑ s, w t s * ((a * p i t + d * f i t) - (a * p i s + d * f i s))) =
      a * ∑ s, w t s * (p i t - p i s) + d * ∑ s, w t s * (f i t - f i s) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [inner]
  ring

private theorem lap_reflect (c : ℝ) (w : T → T → ℝ) (p : Fin n → T → ℝ) (i : Fin n) (t : T) :
    productLaplacian c w (fun j s => p j.rev s) i t = productLaplacian c w p i.rev t := by
  simp only [productLaplacian, Fin.rev_sub, Fin.rev_add]
  ring

private noncomputable def reflectedDifference (p : Fin n → T → ℝ) (i : Fin n) (t : T) : ℝ :=
  p i t - p i.rev t

private theorem lap_reflectedDifference (c : ℝ) (w : T → T → ℝ) (p : Fin n → T → ℝ)
    (i : Fin n) (t : T) : productLaplacian c w (reflectedDifference p) i t =
      productLaplacian c w p i t - productLaplacian c w p i.rev t := by
  unfold reflectedDifference
  simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg, lap_reflect] using
    lap_linear c w 1 (-1) p (fun j s => p j.rev s) i t

private theorem lift_laplacian (c : ℝ) (w : T → T → ℝ) (p q : Fin n → ℝ)
    (grad : ∀ j, q j = c * (p (j - 1) - p j)) (i : Fin n) (t : T) :
    productLaplacian c w (fun j _ => p j) i t = incidence q i := by
  simp only [productLaplacian, incidence, grad, add_sub_cancel_right, sub_self, mul_zero,
    Finset.sum_const_zero, add_zero]
  ring

private noncomputable def halfWave (i : Fin n) : ℝ :=
  if 2 * i.val + 1 < n then 1 else if n < 2 * i.val + 1 then -1 else 0

omit [NeZero n] in
private theorem halfWave_odd (i : Fin n) : halfWave i.rev = -halfWave i := by
  unfold halfWave
  rw [Fin.val_rev]
  have := i.isLt
  split_ifs <;> norm_num <;> omega

private theorem flux_at_zero (c : ℝ) (hc : 0 < c) (w : T → T → ℝ) (hw : ∀ t s, 0 ≤ w t s)
    (p : Fin n → T → ℝ) (ε : ℝ) (cap : ∀ i t, |productLaplacian c w p i t| ≤ ε) (t : T) :
    |potentialFlux c p 0 t| ≤ kappa n * ε := by
  let q := correction (halfWave (n := n))
  have sol := correction_spec (halfWave (n := n)) (odd_sum_zero _ halfWave_odd)
  obtain ⟨φ, grad⟩ := (gradient_iff_mean_zero q c hc).2 sol.mean_zero
  have unit (i : Fin n) : |incidence q i| ≤ 1 := by
    change |incidence (correction halfWave) i| ≤ 1
    rw [sol.inflow]
    unfold halfWave
    split_ifs <;> norm_num
  have reference : |q 0| ≤ kappa n := by simpa only [mul_one] using flux_bound q sol.mean_zero 1 unit 0
  have hε := (abs_nonneg _).trans (cap 0 t)
  let lift := fun (j : Fin n) (_ : T) => φ j
  have hLift (j : Fin n) (s : T) : productLaplacian c w lift j s = halfWave j :=
    (lift_laplacian c w φ q grad j s).trans (congrFun sol.inflow j)
  have compare (a : ℝ) (orient : ∀ j s, |a * productLaplacian c w p j s| ≤ ε) :
      -a * potentialFlux c p 0 t ≤ kappa n * ε := by
    let f := fun (j : Fin n) (s : T) => a * p j s + (-ε) * lift j s
    have odd (j : Fin n) (s : T) : reflectedDifference f j.rev s = -reflectedDifference f j s := by
      simp only [reflectedDifference, Fin.rev_rev, neg_sub]
    have subsol (j : Fin n) (s : T) (h : 2 * j.val + 1 < n) :
        productLaplacian c w (reflectedDifference f) j s ≤ 0 := by
      have wave : halfWave j = 1 := if_pos h
      rw [lap_reflectedDifference, show productLaplacian c w f j s = _ from lap_linear c w a (-ε) p lift j s,
        show productLaplacian c w f j.rev s = _ from lap_linear c w a (-ε) p lift j.rev s,
        hLift, hLift, halfWave_odd, wave]
      linarith only [(abs_le.mp (orient j s)).2, (abs_le.mp (orient j.rev s)).1]
    have half : 2 * (0 : Fin n).val + 1 ≤ n := by rw [Fin.val_zero]; have := nat_pos (n := n); omega
    have h := half_strip_maximum c hc w hw _ odd subsol 0 t half
    change (a * p 0 t + -ε * φ 0) - (a * p (0 : Fin n).rev t + -ε * φ (0 : Fin n).rev) ≤ 0 at h
    rw [← prev_zero] at h
    have hh := mul_nonpos_of_nonneg_of_nonpos hc.le h
    calc
      _ ≤ ε * (-q 0) := by rw [grad]; unfold potentialFlux; linarith only [hh]
      _ ≤ ε * kappa n := mul_le_mul_of_nonneg_left (neg_le.mp (abs_le.mp reference).1) hε
      _ = _ := mul_comm ..
  have down := compare 1 (fun i s => by simpa only [one_mul] using cap i s)
  have up := compare (-1) (fun i s => by simpa only [neg_one_mul, abs_neg] using cap i s)
  exact abs_le.mpr ⟨by linarith only [down], by linarith only [up]⟩

/-- The actual longitudinal flux of any product potential obeys the sharp
bound directly from its discrete Laplacian. Directed nonnegative transverse
weights suffice for this comparison. -/
theorem cartesian_flux_bound (c : ℝ) (hc : 0 < c) (w : T → T → ℝ) (hw : ∀ t s, 0 ≤ w t s)
    (p : Fin n → T → ℝ) (ε : ℝ) (cap : ∀ i t, |productLaplacian c w p i t| ≤ ε)
    (v : Fin n) (t : T) : |potentialFlux c p v t| ≤ kappa n * ε := by
  let shifted := fun (j : Fin n) (s : T) => p (v + j) s
  have bound (j : Fin n) (s : T) : |productLaplacian c w shifted j s| ≤ ε := by
    simpa only [productLaplacian, shifted, add_assoc, add_sub_assoc] using cap (v + j) s
  simpa only [potentialFlux, shifted, ← add_sub_assoc, add_zero] using flux_at_zero c hc w hw shifted ε bound t

/-- On every edge, the sharp norm is attained even after restricting to
potentials whose actual product Laplacian is balanced and bounded by one. -/
theorem sharp_cartesian_flux (c : ℝ) (hc : 0 < c) (w : T → T → ℝ) (hw : ∀ t s, 0 ≤ w t s)
    (v : Fin n) (t : T) :
    IsGreatest {x : ℝ | ∃ p : Fin n → T → ℝ, (∑ j, ∑ s, productLaplacian c w p j s) = 0 ∧
      (∀ j s, |productLaplacian c w p j s| ≤ 1) ∧ x = |potentialFlux c p v t|} (kappa n) := by
  obtain ⟨φ, grad⟩ := (gradient_iff_mean_zero (tentFlux v) c hc).2 (center_sum _)
  have lap (j : Fin n) (s : T) : productLaplacian c w (fun k _ => φ k) j s = extremalResidual v j :=
    lift_laplacian c w φ (tentFlux v) grad j s
  obtain ⟨balanced, cap, _⟩ := extremal_spec v
  have nn : 0 ≤ kappa n := by unfold kappa; positivity
  refine ⟨⟨fun k _ => φ k, ?_, fun j s => (lap j s) ▸ cap j, ?_⟩, ?_⟩
  · simp_rw [lap]
    rw [Finset.sum_comm]
    simp [balanced]
  · simp only [potentialFlux, ← grad, tent_at_origin, abs_of_nonneg nn]
  · rintro x ⟨p, _, bounded, rfl⟩
    simpa only [mul_one] using cartesian_flux_bound c hc w hw p 1 bounded v t

/-- Product flux density for represented cell volume `A * h` and side length `n * h`. -/
theorem cartesian_density_bound (c : ℝ) (hc : 0 < c) (w : T → T → ℝ) (hw : ∀ t s, 0 ≤ w t s)
    (p f : Fin n → T → ℝ) (A h F : ℝ) (hA : 0 < A) (hh : 0 ≤ h) (hF : 0 ≤ F)
    (units : ∀ i t, productLaplacian c w p i t = A * h * f i t) (cap : ∀ i t, |f i t| ≤ F)
    (i : Fin n) (t : T) : |potentialFlux c p i t| / A ≤ h * kappa n * F ∧
      h * kappa n * F ≤ ((n : ℝ) * h) / 4 * F := by
  have localCap (j : Fin n) (s : T) : |productLaplacian c w p j s| ≤ A * h * F := by
    rw [units, abs_mul, abs_of_nonneg (mul_nonneg hA.le hh)]
    exact mul_le_mul_of_nonneg_left (cap j s) (mul_nonneg hA.le hh)
  refine ⟨(div_le_iff₀ hA).mpr ?_, ?_⟩
  · exact (cartesian_flux_bound c hc w hw p _ localCap i t).trans_eq (by ring)
  · have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (kappa_le_quarter n) hh) hF
    linarith only [this]

theorem laplacian_balanced (c : ℝ) (w : T → T → ℝ) (sym : ∀ t s, w t s = w s t)
    (p : Fin n → T → ℝ) : ∑ i, ∑ t, productLaplacian c w p i t = 0 := by
  let d := fun (i : Fin n) (t : T) => c * ((p i t - p (i - 1) t) + (p i t - p (i + 1) t))
  have rows (t : T) : ∑ i, d i t = 0 := by
    convert incidence_balanced (fun i => potentialFlux c p i t) using 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [d, incidence, potentialFlux, add_sub_cancel_right]
    ring
  calc
    _ = ∑ i, ∑ t, d i t := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [productLaplacian, Finset.sum_add_distrib, transverse_sum w sym, add_zero, d]
    _ = ∑ t, ∑ i, d i t := Finset.sum_comm
    _ = 0 := by simp only [rows, Finset.sum_const_zero]

/-- Connectivity through positive transverse conductances. -/
def ConnectedWeights (w : T → T → ℝ) : Prop := ∀ t s, Relation.ReflTransGen (fun x y => 0 < w x y) t s

private theorem transverse_harmonic_constant [Nonempty T] (w : T → T → ℝ) (hw : ∀ t s, 0 ≤ w t s)
    (conn : ConnectedWeights w) (g : T → ℝ) (harm : ∀ t, ∑ s, w t s * (g t - g s) = 0) :
    ∃ m : ℝ, ∀ t, g t = m := by
  classical
  obtain ⟨top, _, maxAt⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
  have bound (x : T) : g x ≤ g top := maxAt x (Finset.mem_univ x)
  have step {x y : T} (atTop : g x = g top) (edge : 0 < w x y) : g y = g top := by
    have nn (z : T) (_ : z ∈ Finset.univ) : 0 ≤ w x z * (g x - g z) :=
      mul_nonneg (hw x z) (sub_nonneg.mpr ((bound z).trans_eq atTop.symm))
    have h := (Finset.sum_eq_zero_iff_of_nonneg nn).mp (harm x) y (Finset.mem_univ y)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left edge.ne')).symm.trans atTop
  refine ⟨g top, fun y => ?_⟩
  induction conn top y with
  | refl => rfl
  | tail _ edge ih => exact step ih edge

private theorem product_harmonic_zero [Nonempty T] (c : ℝ) (hc : 0 < c) (w : T → T → ℝ)
    (hw : ∀ t s, 0 ≤ w t s) (conn : ConnectedWeights w) (p : Fin n → T → ℝ)
    (balanced : ∑ i, ∑ t, p i t = 0) (harm : ∀ i t, productLaplacian c w p i t = 0) :
    p = 0 := by
  have zeroFlux (i : Fin n) (t : T) : potentialFlux c p i t = 0 := by
    have cap (j : Fin n) (s : T) : |productLaplacian c w p j s| ≤ 0 := by rw [harm, abs_zero]
    exact abs_nonpos_iff.mp (by simpa only [mul_zero] using cartesian_flux_bound c hc w hw p 0 cap i t)
  have longitudinal (i : Fin n) (t : T) : p i t = p 0 t := by
    have cap (j : Fin n) : |incidence (fun k => p k t) j| ≤ 0 := by
      have h := zeroFlux (j + 1) t
      rw [potentialFlux, add_sub_cancel_right] at h
      have eq := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc.ne')
      simp only [incidence, eq, sub_self, abs_zero, le_refl]
    have h := path_bound (fun k => p k t) 0 cap 0 i.val
    rw [cast_val, zero_add, mul_zero] at h
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
  have transverse (t : T) : ∑ s, w t s * (p 0 t - p 0 s) = 0 := by
    have h := harm 0 t
    simpa only [productLaplacian, longitudinal, sub_self, add_zero, mul_zero, zero_add] using h
  obtain ⟨m, constant⟩ := transverse_harmonic_constant w hw conn (p 0) transverse
  have global (i : Fin n) (t : T) : p i t = m := (longitudinal i t).trans (constant t)
  simp only [global, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at balanced
  have hn : (n : ℝ) ≠ 0 := (real_pos (n := n)).ne'
  have ht : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have zm := (mul_eq_zero.mp ((mul_eq_zero.mp balanced).resolve_left hn)).resolve_left ht
  funext j s
  exact (global j s).trans zm

private def balancedSpace (n : ℕ) (T : Type*) [Fintype T] : Submodule ℝ (Fin n → T → ℝ) where
  carrier := {p | (∑ j, ∑ t, p j t) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change (∑ j, ∑ t, (x j t + y j t)) = 0
    simp only [Finset.sum_add_distrib, show (∑ j, ∑ t, x j t) = 0 from hx,
      show (∑ j, ∑ t, y j t) = 0 from hy, zero_add]
  smul_mem' := by
    intro a x hx
    change (∑ j, ∑ t, a * x j t) = 0
    simp only [← Finset.mul_sum, show (∑ j, ∑ t, x j t) = 0 from hx, mul_zero]

private noncomputable def balancedLaplacian (c : ℝ) (w : T → T → ℝ) (sym : ∀ t s, w t s = w s t) :
    balancedSpace n T →ₗ[ℝ] balancedSpace n T where
  toFun p := ⟨productLaplacian c w p.val, laplacian_balanced c w sym p.val⟩
  map_add' p f := by
    apply Subtype.ext
    funext i t
    change productLaplacian c w (fun j s => p.val j s + f.val j s) i t =
      productLaplacian c w p.val i t + productLaplacian c w f.val i t
    simpa only [one_mul] using lap_linear c w 1 1 p.val f.val i t
  map_smul' a p := by
    apply Subtype.ext
    funext i t
    change productLaplacian c w (fun j s => a * p.val j s) i t = a * productLaplacian c w p.val i t
    simpa only [zero_mul, add_zero] using lap_linear c w a 0 p.val p.val i t

/-- Every prescribed balanced product residual has exactly one mean-zero
potential. Symmetry preserves total mass and positive-path connectivity fixes the gauge. -/
theorem existsUnique_balanced_potential [Nonempty T] (c : ℝ) (hc : 0 < c) (w : T → T → ℝ)
    (hw : ∀ t s, 0 ≤ w t s) (sym : ∀ t s, w t s = w s t) (conn : ConnectedWeights w)
    (b : Fin n → T → ℝ) (balance : ∑ i, ∑ t, b i t = 0) :
    ∃! p : Fin n → T → ℝ, (∑ i, ∑ t, p i t) = 0 ∧ productLaplacian c w p = b := by
  let L := balancedLaplacian (n := n) c w sym
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr _)
    intro p kernel
    apply Subtype.ext
    change p.val = 0
    apply product_harmonic_zero c hc w hw conn p.val p.property
    intro i t
    exact congrFun (congrFun (congrArg Subtype.val kernel) i) t
  obtain ⟨p, hp⟩ := LinearMap.surjective_of_injective inj ⟨b, balance⟩
  refine ⟨p, ⟨p.property, congrArg Subtype.val hp⟩, ?_⟩
  rintro q ⟨mean, solve⟩
  exact congrArg Subtype.val (inj (show L ⟨q, mean⟩ = L p from (Subtype.ext solve).trans hp.symm))

theorem flux_congr_laplacian (c : ℝ) (hc : 0 < c) (w : T → T → ℝ) (hw : ∀ t s, 0 ≤ w t s)
    (p f : Fin n → T → ℝ) (same : productLaplacian c w p = productLaplacian c w f)
    (i : Fin n) (t : T) : potentialFlux c p i t = potentialFlux c f i t := by
  let d := fun (j : Fin n) (s : T) => p j s - f j s
  have cap (j : Fin n) (s : T) : |productLaplacian c w d j s| ≤ 0 := by
    have h := lap_linear c w 1 (-1) p f j s
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg, same, sub_self] at h
    rw [show productLaplacian c w d j s = 0 from h, abs_zero]
  have z : potentialFlux c d i t = 0 :=
    abs_nonpos_iff.mp (by simpa only [mul_zero] using cartesian_flux_bound c hc w hw d 0 cap i t)
  unfold potentialFlux d at *
  linarith only [z]

/-- The exact norm applies to any solver that returns a potential for every
balanced input. Its choice of constant gauge has no effect on the output. -/
theorem sharp_balanced_solver (c : ℝ) (hc : 0 < c) (w : T → T → ℝ) (hw : ∀ t s, 0 ≤ w t s)
    (solve : (b : Fin n → T → ℝ) → (∑ j, ∑ s, b j s) = 0 → Fin n → T → ℝ)
    (correct : ∀ b hb, productLaplacian c w (solve b hb) = b) (i : Fin n) (t : T) :
    IsGreatest {x : ℝ | ∃ (b : Fin n → T → ℝ) (hb : (∑ j, ∑ s, b j s) = 0),
      (∀ j s, |b j s| ≤ 1) ∧ x = |potentialFlux c (solve b hb) i t|} (kappa n) := by
  obtain ⟨p, balance, cap, attained⟩ := (sharp_cartesian_flux c hc w hw i t).1
  let b := productLaplacian c w p
  have eq := flux_congr_laplacian c hc w hw (solve b balance) p (correct b balance) i t
  refine ⟨⟨b, balance, cap, attained.trans (congrArg abs eq.symm)⟩, ?_⟩
  rintro x ⟨b, hb, bounded, rfl⟩
  have bound (j : Fin n) (s : T) : |productLaplacian c w (solve b hb) j s| ≤ 1 := by
    rw [correct]
    exact bounded j s
  simpa only [mul_one] using cartesian_flux_bound c hc w hw (solve b hb) 1 bound i t

section CenteredInverse

variable [Nonempty T] (c : ℝ) (hc : 0 < c) (w : T → T → ℝ) (hw : ∀ t s, 0 ≤ w t s)
  (sym : ∀ t s, w t s = w s t) (conn : ConnectedWeights w)

/-- Centered inverse on the whole balanced product space. -/
noncomputable def centeredPotential (b : Fin n → T → ℝ) (hb : (∑ j, ∑ s, b j s) = 0) : Fin n → T → ℝ :=
  (existsUnique_balanced_potential c hc w hw sym conn b hb).exists.choose

theorem centeredPotential_spec (b : Fin n → T → ℝ) (hb : (∑ j, ∑ s, b j s) = 0) :
    let p := centeredPotential c hc w hw sym conn b hb
    (∑ j, ∑ s, p j s) = 0 ∧ productLaplacian c w p = b :=
  (existsUnique_balanced_potential c hc w hw sym conn b hb).exists.choose_spec

/-- Exact balanced-input infinity norm of the centered inverse followed by
the physical longitudinal flux, on each edge of a connected symmetric product. -/
theorem sharp_balanced_inverse (i : Fin n) (t : T) :
    IsGreatest {x : ℝ | ∃ (b : Fin n → T → ℝ) (hb : (∑ j, ∑ s, b j s) = 0),
      (∀ j s, |b j s| ≤ 1) ∧ x = |potentialFlux c (centeredPotential c hc w hw sym conn b hb) i t|}
      (kappa n) :=
  sharp_balanced_solver c hc w hw (centeredPotential c hc w hw sym conn)
    (fun b hb => (centeredPotential_spec c hc w hw sym conn b hb).2) i t

end CenteredInverse

/-- info: 'Mhd.PeriodicChargeCorrection.sharp_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sharp_cycle

/-- info: 'Mhd.PeriodicChargeCorrection.gradient_iff_mean_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gradient_iff_mean_zero

/-- info: 'Mhd.PeriodicChargeCorrection.kappa_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kappa_unbounded

/-- info: 'Mhd.PeriodicChargeCorrection.sharp_product_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sharp_product_row

/-- info: 'Mhd.PeriodicChargeCorrection.marginal_alone_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms marginal_alone_unbounded

/-- info: 'Mhd.PeriodicChargeCorrection.half_strip_maximum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms half_strip_maximum

/-- info: 'Mhd.PeriodicChargeCorrection.sharp_dipole_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sharp_dipole_row

/-- info: 'Mhd.PeriodicChargeCorrection.cartesian_flux_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cartesian_flux_bound

/-- info: 'Mhd.PeriodicChargeCorrection.cartesian_density_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cartesian_density_bound

/-- info: 'Mhd.PeriodicChargeCorrection.existsUnique_balanced_potential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms existsUnique_balanced_potential

/-- info: 'Mhd.PeriodicChargeCorrection.sharp_balanced_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sharp_balanced_inverse

end Mhd.PeriodicChargeCorrection
