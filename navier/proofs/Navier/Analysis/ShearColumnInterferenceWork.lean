import Navier.Analysis.ShearColumnInterferenceSign
import Mathlib.Analysis.PSeries

/-!
# Return in the center detector and uniqueness of bounded paths

The center row of the compressed problem is zero. The dual testing that
component alone has multiplier 6 exp(-t). Its work on C*Y is minus the
forced reading. The passive mass part of the price is separate.

Both examples have a common, summable uniform majorant for the time
derivative and the second spatial derivatives. Boundedness alone suffices
for uniqueness of their Fourier equations over the time range here.

The two velocities differ by the translation y ↦ y+π. This also reverses
the fixed detector, which is why phase matters here. Reoptimizing over
translations removes this particular ambiguity. The launch spend is
1/50, well below the difficult price regime.
-/

namespace Navier.Shear.Nonlinear.Column.Interference

open Real Set MeasureTheory
set_option autoImplicit false
noncomputable section
variable {T t a b : ℝ}

/-- The exterior return to the center, in the sign convention X' = M X - C*Y.
All four arguments of the scalar path here are exterior rows. -/
def Path.feedback (p : Path T a b) (s : ℝ) :=
  -(a * heat T 16 s * (p.q 4 s - p.q (-4) s) +
    b * heat T 49 s * (p.q 7 s - p.q (-7) s))

def Path.work (p : Path T a b) :=
  ∫ s in (0 : ℝ)..T, 6 * exp (-s) * p.feedback s

theorem Path.work_eq (p : Path T a b) (hT : 0 ≤ T) : p.work = -p.forced := by
  have hc (i : ℤ) : ContinuousOn (p.q i) (Icc 0 T) :=
    fun s hs => (p.row i s hs).continuousAt.continuousWithinAt
  have wc : ContinuousOn (fun s => 6 * exp (-s) * p.feedback s) (Icc 0 T) := by
    unfold feedback heat
    fun_prop
  have cc : ContinuousOn (fun s => 6 * exp (-s) * p.q 0 s) (Icc 0 T) := by fun_prop
  have wi := wc.intervalIntegrable_of_Icc hT (μ := volume)
  have ci := cc.intervalIntegrable_of_Icc hT (μ := volume)
  have d (s : ℝ) (h : s ∈ Ioo 0 T) :
      HasDerivAt (fun r => 6 * exp (-r) * p.q 0 r)
        (-(6 * exp (-s) * p.feedback s + 6 * exp (-s) * p.q 0 s)) s := by
    refine (((LadderPath.decay s).const_mul 6).mul (p.row 0 s (Ioo_subset_Icc_self h))).congr_deriv ?_
    norm_num [feedback, K]
    ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT cc d (wi.add ci).neg
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_add wi ci, p.start] at eq
  norm_num [seed] at eq
  unfold work forced
  linarith only [eq]

private theorem edges {u : ℤ → ℝ} {M : ℝ} {j : ℤ} (ht : t ∈ Icc 0 T)
    (ha : |a| ≤ 1/10) (hb : |b| ≤ 1/10)
    (hu : ∀ i : ℤ, |(i:ℝ)-j| ≤ 7 → |u i| ≤ M) :
    |K (a * heat T 16 t) (b * heat T 49 t) u j| ≤ 0.4*M := by
  have one (m : ℤ) (hm : |(m:ℝ)| ≤ 7) (d c : ℝ) (hd : 0 ≤ d) (h : |c| ≤ 1/10) :
      |c * heat T d t * (u (j+m) - u (j-m))| ≤ 1/10 * (M+M) := by
    rw [abs_mul, abs_mul, abs_of_pos (heat_pos _ _ _)]
    refine mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) (heat_cap hd ht)).trans h)
      ((abs_sub _ _).trans (add_le_add (hu _ ?_) (hu _ ?_))) (abs_nonneg _) (by norm_num)
    · simpa using hm
    · simpa using hm
  exact (abs_add_le _ _).trans ((add_le_add (one 4 (by norm_num) 16 a (by norm_num) ha)
    (one 7 (by norm_num) 49 b (by norm_num) hb)).trans_eq (by ring))

private theorem row_cap {x g : ℝ → ℝ} {B D : ℝ}
    (dx : ∀ s ∈ Icc 0 T, HasDerivAt x (-D * x s + g s) s)
    (hg : ∀ s ∈ Icc 0 T, |g s| ≤ B) (hi : x 0 = 0) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (h : t ∈ Icc 0 T) : |x t| ≤ B*t := by
  rw [abs_le]
  constructor
  · refine below (D := D) (x := fun s => -(B*s)) h (by simp [hi])
      (fun s hs => ⟨_, _, ((hasDerivAt_id' s).const_mul B).neg, dx s hs, ?_⟩)
    linarith only [(abs_le.mp (hg s hs)).1, mul_nonneg hd (mul_nonneg hb hs.1)]
  refine below (D := D) (y := fun s => B*s) h (by simp [hi])
    (fun s hs => ⟨_, _, dx s hs, (hasDerivAt_id' s).const_mul B, ?_⟩)
  linarith only [(abs_le.mp (hg s hs)).2, mul_nonneg hd (mul_nonneg hb hs.1)]

def Path.Bounded (p : Path T a b) := ∃ M : ℝ, ∀ j s, s ∈ Icc 0 T → |p.q j s| ≤ M

theorem Path.unique (p r : Path T a b) (hT : T ≤ 1) (ha : |a| ≤ 1/10) (hb : |b| ≤ 1/10)
    (hp : p.Bounded) (hr : r.Bounded) (j : ℤ) (ht : t ∈ Icc 0 T) : p.q j t = r.q j t := by
  obtain ⟨M,hm⟩ := hp
  obtain ⟨N,hn⟩ := hr
  have hmn : 0 ≤ M + N := add_nonneg ((abs_nonneg _).trans (hm j t ht))
    ((abs_nonneg _).trans (hn j t ht))
  have step (n : ℕ) (j : ℤ) (s : ℝ) (hs : s ∈ Icc 0 T) :
      |p.q j s - r.q j s| ≤ (0.4:ℝ)^n * (M + N) := by
    induction n generalizing j s with
    | zero => simpa using (abs_sub _ _).trans (add_le_add (hm j s hs) (hn j s hs))
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      refine le_trans (row_cap (x := fun v => p.q j v - r.q j v)
        (g := fun v => K (a * heat T 16 v) (b * heat T 49 v) (fun i => p.q i v - r.q i v) j)
        (D := (j:ℝ)^2) (B := 0.4*(0.4^n * (M+N))) (fun v hv => ?_)
        (fun v hv => edges hv ha hb (fun i _ => ih i v hv))
        (by simp [p.start, r.start]) (by positivity) (sq_nonneg _) hs)
        (mul_le_of_le_one_right (by positivity) (hs.2.trans hT))
      exact ((p.row j v hv).sub (r.row j v hv)).congr_deriv (by unfold K; ring)
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 0.4) (by norm_num : (0.4:ℝ) < 1)).mul_const (M+N)
  rw [zero_mul] at lim
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto' lim (fun n => step n j t ht)))


private theorem base (p : Normal T) (j : ℤ) (h : t ∈ Icc 0 T) :
    |p.path.q j t| ≤ 3 / (1 + (j:ℝ)^2) := by
  have pos : 0 < 1 + (j:ℝ)^2 := by positivity
  have wt : 0 ≤ weight j := by unfold weight; split <;> norm_num
  have ge : 1 + (j:ℝ)^2 ≤ damp j := by
    unfold damp weight
    split <;> linarith
  have first : |heat T (weight j) t * p.u j t| ≤ 1 / (1 + (j:ℝ)^2) := by
    rw [abs_mul, abs_of_pos (heat_pos _ _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (heat_cap wt h)).trans
      ((p.spatial j h).trans (div_le_div₀ (by norm_num) (by norm_num) pos ge))
  have second : |exp (-t) * seed j| ≤ 2 / (1 + (j:ℝ)^2) := by
    by_cases hj : j = 1
    · subst j
      norm_num [seed, abs_of_pos (exp_pos _)]
      exact h.1
    rw [seed, if_neg hj, mul_zero, abs_zero]
    positivity
  exact (abs_add_le _ _).trans ((add_le_add first second).trans_eq (by ring))

private theorem source (p : Normal T) (j : ℤ) (h : t ∈ Icc 0 T) :
    |K (1/10 * heat T 16 t) (1/10 * heat T 49 t) (fun i => p.path.q i t) j| ≤
      120 / (1 + (j:ℝ)^2) := by
  refine (edges (M := 300 / (1 + (j:ℝ)^2)) h (by norm_num) (by norm_num) ?_).trans_eq (by ring)
  intro i hi
  refine (base p i h).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have dist := sq_le_sq.mpr (show |(i:ℝ)-j| ≤ |(7:ℝ)| by simpa using hi)
  linarith only [dist, sq_nonneg (2*(i:ℝ)-j), sq_nonneg (i:ℝ)]

private theorem laplace (p : Normal T) (j : ℤ) (h : t ∈ Icc 0 T) :
    (j:ℝ)^2 * |p.path.q j t| ≤ 120 / (1 + (j:ℝ)^2) := by
  by_cases hj : j = 0
  · simp [hj]
  by_cases hs : j = 1
  · subst j
    have bd := base p 1 h
    norm_num at bd ⊢
    linarith
  have pos : 0 < (j:ℝ)^2 := by positivity
  rw [mul_comm, ← le_div_iff₀ pos]
  refine barrier (g := fun s => K (1/10 * heat T 16 s) (1/10 * heat T 49 s)
    (fun i => p.path.q i s) j) (D := (j:ℝ)^2) (p.path.row j) (fun s h' => ?_)
    (by simp [Path.start, seed, hs]) (by positivity) h
  rw [mul_div_cancel₀ _ pos.ne']
  exact source p j h'

private theorem major_summable : Summable (fun j : ℤ => 400 / (1 + (j:ℝ)^2)) := by
  have inv : Summable (fun j : ℤ => 1 / (j:ℝ)^2) := Real.summable_one_div_int_pow.mpr (by norm_num)
  have pt : Summable (fun j : ℤ => if j = 0 then (400:ℝ) else 0) :=
    (hasSum_ite_eq 0 (400:ℝ)).summable
  refine (pt.add (inv.mul_left 400)).of_nonneg_of_le (fun _ => by positivity) (fun j => ?_)
  by_cases h : j = 0
  · simp [h]
  rw [if_neg h, zero_add, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (le_add_of_nonneg_left zero_le_one)

/-- A common summable majorant on the whole closed slab. -/
def Path.Regular (p : Path T a b) :=
  ∃ w : ℤ → ℝ, Summable w ∧ ∀ (j : ℤ) s, s ∈ Icc 0 T →
    (1 + (j:ℝ)^2) * |p.q j s| + |deriv (p.q j) s| ≤ w j

theorem Normal.regular (p : Normal T) : p.path.Regular := by
  refine ⟨_, major_summable, fun j s hs => ?_⟩
  rw [(p.path.row j s hs).deriv]
  have b := laplace p j hs
  have rate := (abs_add_le (-(j:ℝ)^2 * p.path.q j s) _).trans (add_le_add le_rfl (source p j hs))
  simp only [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (j:ℝ))] at rate
  have e : 3 / (1 + (j:ℝ)^2) + 3 * (120 / (1 + (j:ℝ)^2)) ≤ 400 / (1 + (j:ℝ)^2) := by
    field_simp
    norm_num
  linarith only [e, base p j hs, rate, b]

theorem Path.Regular.flip {p : Path T a b} (h : p.Regular) : p.flip.Regular := by
  obtain ⟨w,hw,cap⟩ := h
  refine ⟨w, hw, fun j s hs => ?_⟩
  have eq : |phase j| = 1 := by unfold phase; split <;> norm_num
  rw [show p.flip.q j = fun t => phase j * p.q j t by rfl,
    ((p.row j s hs).const_mul (phase j)).deriv, abs_mul, abs_mul, eq, one_mul, one_mul]
  simpa only [(p.row j s hs).deriv] using cap j s hs

theorem Normal.bounded (p : Normal T) : p.path.Bounded := by
  refine ⟨3, fun j s hs => (base p j hs).trans ?_⟩
  exact div_le_self (by norm_num) (le_add_of_nonneg_right (sq_nonneg _))

theorem Path.Bounded.flip {p : Path T a b} (h : p.Bounded) : p.flip.Bounded := by
  obtain ⟨M,hm⟩ := h
  refine ⟨M, fun j s hs => ?_⟩
  have eq : |phase j| = 1 := by unfold phase; split <;> norm_num
  simpa only [Path.flip, abs_mul, eq, one_mul] using hm j s hs

/-- Signed transport work per coordinate. On the retained rows it is
exactly the passive pairing with the exterior return, since PKP = 0. -/
def Path.passiveWork (p : Path T a b) (t : ℝ) (j : ℤ) :=
  -p.q j t * K (a * heat T 16 t) (b * heat T 49 t) (fun i => p.q i t) j

theorem Path.flip_passiveWork (p : Path T a b) (t : ℝ) (j : ℤ) :
    p.flip.passiveWork t j = p.passiveWork t j := by
  unfold passiveWork flip
  dsimp only
  rw [neg_mul b, phase_K _ _ (fun i => p.q i t)]
  linarith only [congrArg (fun x => x * p.q j t *
    K (a * heat T 16 t) (b * heat T 49 t) (fun i => p.q i t) j) (phase_sq j)]

theorem Path.mass_summable (p : Path T a b) (reg : p.Regular) (bd : p.Bounded)
    (h : t ∈ Icc 0 T) : Summable (fun j => p.q j t ^ 2) := by
  obtain ⟨w,hw,cap⟩ := reg
  obtain ⟨M,hm⟩ := bd
  refine (hw.mul_left M).of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => ?_)
  have abs : |p.q j t| ≤ w j := by
    linarith only [cap j t h, abs_nonneg (deriv (p.q j) t),
      mul_nonneg (sq_nonneg (j:ℝ)) (abs_nonneg (p.q j t))]
  rw [← sq_abs, sq]
  exact mul_le_mul (hm j t h) abs (abs_nonneg _) ((abs_nonneg _).trans (hm j t h))

/-- Price in the signed Fourier normalization. -/
def Path.price (p : Path T a b) :=
  p.forced + exp (-T)^2 * (∑' j, p.q j T ^ 2) / 0.768 - 0.192 * (a^2 + b^2)

theorem Path.flip_price (p : Path T a b) :
    p.flip.price - p.price = -2 * p.forced := by
  unfold price
  rw [flip_forced, tsum_congr (p.same_mass T)]
  ring

/-- A pair of regular solutions with opposite detector work. Even recording
all modal energies and every coordinate's passive transport work at all
times does not resolve the sign. The two-time Gramian equality holds by
`gram_flip` for every diagonal propagation. -/
theorem opposite_work (lo : 1/2 ≤ T) (hi : T ≤ 2/3) :
    ∃ (p : Path T (1/10) (1/10)) (r : Path T (1/10) (-(1/10))),
      p.Regular ∧ r.Regular ∧ p.Bounded ∧ r.Bounded ∧
      (∀ t j, p.q j t ^ 2 = r.q j t ^ 2) ∧
      (∀ t j, p.passiveWork t j = r.passiveWork t j) ∧
      0.000000001 ≤ p.work ∧ r.work ≤ -0.000000001 ∧
      0.000000002 ≤ r.price - p.price := by
  have hT : 0 ≤ T := by linarith
  obtain ⟨p⟩ := normal_exists hT
  refine ⟨p.path, p.path.flip, p.regular, p.regular.flip, p.bounded, p.bounded.flip,
    fun t j => (p.path.same_mass t j).symm, fun t j => (p.path.flip_passiveWork t j).symm, ?_⟩
  rw [Path.work_eq _ hT, Path.work_eq _ hT, Path.flip_forced, Path.flip_price]
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [negative_forced p lo hi]


/-- Data allowed to the estimator. The retained transport is identically
zero by `compression`. The two velocity magnitudes also determine the entire
velocity energy and enstrophy histories, since the two heat rates are fixed. -/
structure Data where
  horizon : ℝ
  amplitudes : ℝ × ℝ
  kernel : ℝ → ℝ → (ℤ → ℝ) → (ℤ → ℝ) → ℤ → ℝ
  mass : ℝ → ℤ → ℝ
  passive : ℝ → ℤ → ℝ

def Path.data (p : Path T a b) : Data where
  horizon := T
  amplitudes := (|a|, |b|)
  kernel t s := gram (a * heat T 16 t) (b * heat T 49 t)
    (a * heat T 16 s) (b * heat T 49 s)
  mass t j := p.q j t ^ 2
  passive := p.passiveWork

theorem Path.data_flip (p : Path T a b) : p.flip.data = p.data := by
  unfold data
  congr 1
  · rw [abs_neg]
  · funext t s w q
    rw [neg_mul b, neg_mul b, gram_flip]
  · funext t j
    exact p.same_mass t j
  · funext t j
    exact p.flip_passiveWork t j

/-- Even a nonlinear estimator using all of these data incurs an absolute
error at least 10⁻⁹ on one of the two regular paths. -/
theorem minimax (lo : 1/2 ≤ T) (hi : T ≤ 2/3) (estimate : Data → ℝ) :
    ∃ b : ℝ, |b| = 1/10 ∧ ∃ p : Path T (1/10) b,
      p.Regular ∧ p.Bounded ∧ 0.000000001 ≤ |estimate p.data - p.work| := by
  have hT : 0 ≤ T := by linarith
  obtain ⟨p⟩ := normal_exists hT
  rcases le_total (estimate p.path.data) 0 with hn | hp
  · refine ⟨1/10, by norm_num, p.path, p.regular, p.bounded, ?_⟩
    rw [Path.work_eq _ hT]
    exact le_trans (by linarith only [hn, negative_forced p lo hi]) (neg_le_abs _)
  refine ⟨-(1/10), by norm_num, p.path.flip, p.regular.flip, p.bounded.flip, ?_⟩
  rw [Path.data_flip, Path.work_eq _ hT, Path.flip_forced]
  exact le_trans (by linarith only [hp, negative_forced p lo hi]) (le_abs_self _)

end
end Navier.Shear.Nonlinear.Column.Interference

/-- info: 'Navier.Shear.Nonlinear.Column.Interference.opposite_work' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Interference.opposite_work

/-- info: 'Navier.Shear.Nonlinear.Column.Interference.Path.unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Interference.Path.unique

/-- info: 'Navier.Shear.Nonlinear.Column.Interference.minimax' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Interference.minimax
