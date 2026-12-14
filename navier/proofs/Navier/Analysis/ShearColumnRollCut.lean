import Navier.Analysis.ShearColumnRollLocality

/-!
# A certified finite observation of the infinite roll

Use the inner half of a window for the passive norm. Every retained row
is separated from boundary errors by the same minimum number of links.
The distance from the seed controls the discarded norm independently.
-/

namespace Navier.Shear.Nonlinear.Column.RollLadder

open Real Set LadderPath

set_option autoImplicit false
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] {c : Response H}
  {T k t : ℝ} {m n : ℕ} {p : RollLadder c T k}

/-- Boundary rows need no evolution law. The cap must hold on every row,
including the interior, for the entire slab. -/
structure Window (p : RollLadder c T k) (n : ℕ) where
  v : ℤ → ℝ → ℝ
  W : ℝ → ℝ
  cap : ∀ i, |i| ≤ (n:ℤ) → ∀ s ∈ Icc 0 T, |v i s| ≤ 1
  seed : ∀ i, |i| < (n:ℤ) → v i 0 = if i = 1 then 1 else 0
  row : ∀ i, |i| < (n:ℤ) → ∀ s ∈ Icc 0 T, HasDerivAt (v i)
    (-(i:ℝ)^2 * v i s + k*exp s*(v (i+1) s - v (i-1) s)) s
  start : W 0 = 0
  source : ∀ t ∈ Icc 0 T, HasDerivAt W (6 * exp (-t) * (cos (p.phase t) * v 0 t)) t

namespace Window

def forced (w : Window p n) := w.W T + 6 * exp (-T) * (cos (p.phase T) * w.v 0 T)

def mass (w : Window p n) (m : ℕ) := exp (-T)^2 * (w.v 0 T ^ 2 +
  ∑ i ∈ Finset.range m, (w.v (i+1) T ^ 2 + w.v (-(i+1)) T ^ 2))

theorem interior (w : Window p n) (ht : t ∈ Icc 0 T) {j : ℤ} (hj : |j| + m ≤ (n:ℤ)) :
    |p.q j t - w.v j t| ≤ radius k T m := by
  have dist (i : ℤ) : |i| ≤ |i-j| + |j| := by simpa using abs_sub_le i j 0
  refine (p.locality w.v m j (fun i hi => w.cap i (by have := dist i; omega))
    (fun i hi => (w.seed i (by have := dist i; omega)).trans (p.seed i).symm)
    (fun i hi => w.row i (by have := dist i; omega)) ht).trans ?_
  have hk : 0 ≤ k := p.coupling.symm ▸ mul_nonneg (exp_pos _).le c.nonneg
  have := sub_nonneg.mpr (one_le_exp_iff.mpr ht.1)
  unfold radius
  gcongr
  exact ht.2

theorem forced_error (w : Window p n) (ht : 0 ≤ T) (depth : m ≤ n) :
    |c.forced - w.forced| ≤ 6 * radius k T m := by
  let R := radius k T m
  let f := fun s => 6 * exp (-s) * (cos (p.phase s) * p.q 0 s)
  let g := fun s => 6 * exp (-s) * (cos (p.phase s) * w.v 0 s)
  have rate (s : ℝ) (hs : s ∈ Icc 0 T) : |f s - g s| ≤ 6 * exp (-s) * R := by
    unfold f g
    rw [← mul_sub, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 6 * exp (-s)), abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans
        (w.interior (m := m) hs (by simpa using depth))) (by positivity)
  let F := fun s => 6 * (1 - exp (-s)) * R
  have dF (s : ℝ) : HasDerivAt F (6 * exp (-s) * R) s :=
    ((((decay s).const_sub 1).const_mul 6).mul_const R).congr_deriv (by ring)
  have upper : p.W T - w.W T ≤ F T := by
    apply compare (f := fun s => p.W s - w.W s) (right_mem_Icc.mpr ht)
      (by simp [F, p.start, w.start])
    exact fun s hs => ⟨_, _, (p.source s hs).sub (w.source s hs), dF s, (abs_le.mp (rate s hs)).2⟩
  have lower : w.W T - p.W T ≤ F T := by
    apply compare (f := fun s => w.W s - p.W s) (right_mem_Icc.mpr ht)
      (by simp [F, p.start, w.start])
    exact fun s hs => ⟨_, _, (w.source s hs).sub (p.source s hs), dF s, by
      change g s - f s ≤ _
      linarith only [(abs_le.mp (rate s hs)).1]⟩
  rw [p.forced]
  change |p.W T + f T - (w.W T + g T)| ≤ 6 * R
  unfold F at upper lower
  obtain ⟨lo, hi⟩ := abs_le.mp (rate T (right_mem_Icc.mpr ht))
  rw [abs_le]
  constructor <;> linarith only [lo, hi, upper, lower]

end Window

private def pair (p : RollLadder c T k) (i : ℕ) :=
  p.q (i+1) T ^ 2 + p.q (-(i+1)) T ^ 2

private theorem far (p : RollLadder c T k) (ht : 0 ≤ T) (i : ℕ) :
    pair p i ≤ 2 * radius k T i := by
  have away (j : ℤ) (hj : (i:ℤ) ≤ |1-j|) : p.q j T ^ 2 ≤ radius k T i := by
    have small := p.locality (fun _ _ => 0) i j (by simp) (fun a ha => by
      have h : a ≠ 1 := by rintro rfl; omega
      simp [p.seed, h]) (fun _ _ s _ => by simpa using hasDerivAt_const s (0:ℝ))
      (right_mem_Icc.mpr ht)
    rw [sub_zero] at small
    rw [← sq_abs, sq]
    exact (mul_le_of_le_one_right (abs_nonneg _) (p.bounded (right_mem_Icc.mpr ht) j)).trans small
  unfold pair
  rw [two_mul]
  exact add_le_add (away (i+1) (by rw [le_abs]; omega)) (away (-(i+1)) (by rw [le_abs]; omega))

private theorem geometric (hk : 0 ≤ k) (ht : 0 ≤ T)
    (wide : 2*(2*k*(exp T-1)) ≤ m+1) (i : ℕ) :
    radius k T (i+m) ≤ radius k T m * (1/2)^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have recurrence (j : ℕ) : (j+1:ℝ) * radius k T (j+1) = 2*k*(exp T-1) * radius k T j := by
      simp only [radius, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
      field_simp
    rw [Nat.succ_add, pow_succ, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 1/2))
    apply le_of_mul_le_mul_left _ (show 0 < ((i+m:ℕ):ℝ)+1 by positivity)
    rw [recurrence]
    have h : 2*(2*k*(exp T-1)) ≤ ((i+m:ℕ):ℝ)+1 := by
      push_cast
      linarith [(Nat.cast_nonneg (α := ℝ) i)]
    linarith only [mul_le_mul_of_nonneg_right h (radius_nonneg hk ht (i+m))]

private theorem tail (p : RollLadder c T k) (ht : 0 ≤ T) (wide : 2*(2*k*(exp T-1)) ≤ m+1) :
    Summable (pair p) ∧ |∑' i : ℕ, pair p (i+m)| ≤ 4 * radius k T m := by
  have hk : 0 ≤ k := p.coupling.symm ▸ mul_nonneg (exp_pos _).le c.nonneg
  have pos (i : ℕ) : 0 ≤ pair p (i+m) := by unfold pair; positivity
  have cap (i : ℕ) : pair p (i+m) ≤ 2 * radius k T m * (1/2)^i := by
    rw [mul_assoc]
    exact (p.far ht _).trans (mul_le_mul_of_nonneg_left (geometric hk ht wide i) (by norm_num))
  have geo := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (2 * radius k T m)
  have sum := Summable.of_nonneg_of_le pos cap geo
  refine ⟨(summable_nat_add_iff m).mp sum, ?_⟩
  rw [abs_of_nonneg (tsum_nonneg pos)]
  refine (sum.tsum_le_tsum cap geo).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

namespace Window

theorem mass_error (w : Window p (2*m)) (ht : 0 ≤ T)
    (wide : 2*(2*k*(exp T-1)) ≤ m+1) :
    |‖c.passive‖^2 - w.mass m| ≤ (6+4*m) * radius k T m := by
  let R := radius k T m
  have square (j : ℤ) (hj : |j| ≤ (m:ℤ)) : |p.q j T ^ 2 - w.v j T ^ 2| ≤ 2 * R := by
    have d := w.interior (m := m) (j := j) (right_mem_Icc.mpr ht) (by omega)
    have a := (abs_add_le _ _).trans (add_le_add (p.bounded (right_mem_Icc.mpr ht) j)
      (w.cap j (by omega) T (right_mem_Icc.mpr ht)))
    rw [sq_sub_sq, abs_mul]
    norm_num at a
    exact mul_le_mul a d (abs_nonneg _) (by norm_num)
  let b := fun i : ℕ => w.v (i+1) T ^ 2 + w.v (-(i+1)) T ^ 2
  have head : |∑ i ∈ Finset.range m, (pair p i - b i)| ≤ m * (4*R) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ Finset.range m, 4*R := by
        apply Finset.sum_le_sum
        intro i hi
        have := Finset.mem_range.mp hi
        unfold pair b
        rw [add_sub_add_comm]
        exact (abs_add_le _ _).trans ((add_le_add (square (i+1) (by rw [abs_le]; omega))
          (square (-(i+1)) (by rw [abs_le]; omega))).trans_eq (by ring))
      _ = _ := by simp
  obtain ⟨sum, endCap⟩ := p.tail ht wide
  rw [p.passive, mass, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (show exp (-T)^2 ≤ 1 by
    rw [← one_pow 2]; exact pow_le_pow_left₀ (exp_pos _).le (exp_le_one_iff.mpr (by linarith)) _)).trans ?_
  change |p.q 0 T ^ 2 + ∑' i, pair p i - (w.v 0 T ^ 2 + ∑ i ∈ Finset.range m, b i)| ≤ _
  rw [← sum.sum_add_tsum_nat_add m, add_sub_add_comm, add_sub_right_comm, ← Finset.sum_sub_distrib]
  refine (abs_add_le _ _).trans ((add_le_add (square 0 (by simp))
    ((abs_add_le _ _).trans (add_le_add head endCap))).trans_eq ?_)
  unfold R
  ring

/-- Error in the scalar-optimized intercept at slope 0.192. The transverse
spend cancels because the same roll and drift are used on both sides. -/
theorem price_error (w : Window p (2*m)) (ht : 0 ≤ T)
    (wide : 2*(2*k*(exp T-1)) ≤ m+1) :
    |c.forced + ‖c.passive‖^2 / 0.768 - (w.forced + w.mass m / 0.768)| ≤
      (6 + (6+4*m)/0.768) * radius k T m := by
  rw [add_sub_add_comm, ← sub_div]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 0.768)]
  exact (add_le_add (w.forced_error ht (show m ≤ 2*m by omega))
    (div_le_div_of_nonneg_right (w.mass_error ht wide) (by norm_num))).trans_eq (by ring)

/-- Covers the entire unresolved spend range s < 14.45 since b² ≤ s. -/
theorem peak_error (w : Window p (2*24)) (peak : LinearPeak T) (hb : c.roll ≤ 3.81) :
    |c.forced + ‖c.passive‖^2 / 0.768 - (w.forced + w.mass 24 / 0.768)| ≤ 0.000000014 := by
  have hk : 0 ≤ k := p.coupling.symm ▸ mul_nonneg (exp_pos _).le c.nonneg
  have pos := sub_nonneg.mpr (one_le_exp_iff.mpr peak.mem.1)
  have cap : 2*k*(exp T-1) ≤ 3.64 := by
    rw [p.coupling]
    linarith only [hb, mul_le_mul_of_nonneg_right peak.coordinate.1.le c.nonneg,
      congrArg (fun x => x*c.roll) (cancel T)]
  refine (w.price_error peak.mem.1 (by norm_num; linarith)).trans ?_
  unfold radius
  refine le_trans (b := (6 + (6+4*(24:ℕ))/0.768) * (2 * (3.64^24 / (Nat.factorial 24:ℝ)))) ?_ ?_
  · gcongr
  · norm_num [Nat.factorial]

end Window
end
end Navier.Shear.Nonlinear.Column.RollLadder

/-- info: 'Navier.Shear.Nonlinear.Column.RollLadder.Window.price_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.RollLadder.Window.price_error

/-- info: 'Navier.Shear.Nonlinear.Column.RollLadder.Window.peak_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.RollLadder.Window.peak_error
