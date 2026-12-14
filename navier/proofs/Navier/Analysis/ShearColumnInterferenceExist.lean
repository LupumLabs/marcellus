import Navier.Analysis.ShearColumnInterference
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Parity weights for the 4,7 shear

Subtract the free detector and divide the remainder by exp(d (t-T)).
Take d = 16 on odd rows and d = 49 on even rows. After this change,
both transports still have bounded coefficients, and the diagonal
damping is at least 16. A contraction on the entire integer lattice
suffices for the equal launch amplitudes 1/10 used here.
-/

namespace Navier.Shear.Nonlinear.Column.Interference

open Real Set
open scoped BoundedContinuousFunction NNReal
set_option autoImplicit false
noncomputable section

variable {T t : ℝ}

def weight (j : ℤ) : ℝ := if j%2 = 0 then 49 else 16
def jump (j : ℤ) : ℝ := if j%2 = 0 then 16 else 82
def damp (j : ℤ) := (j:ℝ)^2 + weight j
def initialDrive (j : ℤ) := seed (j+4) - seed (j-4) + (seed (j+7) - seed (j-7))

def drive (T : ℝ) (u : ℤ → ℝ) (j : ℤ) (t : ℝ) :=
  (heat T 16 t * (u (j+4) - u (j-4)) +
   heat T (jump j) t * (u (j+7) - u (j-7)) + exp (-t) * initialDrive j) / 10

theorem heat_cap {d : ℝ} (hd : 0 ≤ d) (ht : t ∈ Icc 0 T) : heat T d t ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hd (sub_nonpos.mpr ht.2))

theorem heat_pos (T d t : ℝ) : 0 < heat T d t := exp_pos _

theorem damp_ge (j : ℤ) : 16 ≤ damp j := by
  unfold damp weight
  split <;> linarith only [sq_nonneg (j:ℝ)]

theorem transport_bound {u : ℤ → ℝ} {M : ℝ} (hu : ∀ i, |u i| ≤ M)
    (ht : t ∈ Icc 0 T) (j : ℤ) :
    |heat T 16 t * (u (j+4)-u (j-4)) + heat T (jump j) t * (u (j+7)-u (j-7))| ≤ 4*M := by
  have edge (d : ℝ) (hd : 0 ≤ d) (m : ℤ) :
      |heat T d t * (u (j+m)-u (j-m))| ≤ M + M := by
    rw [abs_mul, abs_of_pos (heat_pos _ _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (heat_cap hd ht)).trans
      ((abs_sub _ _).trans (add_le_add (hu _) (hu _)))
  refine (abs_add_le _ _).trans ((add_le_add (edge 16 (by norm_num) 4)
    (edge (jump j) (by unfold jump; split <;> norm_num) 7)).trans_eq ?_)
  ring

private theorem initial_le (j : ℤ) : |initialDrive j| ≤ 1 := by
  unfold initialDrive seed
  split_ifs <;> first | norm_num1; done | omega

private theorem drive_le {u : ℤ → ℝ} {M : ℝ} (hu : ∀ i, |u i| ≤ M)
    (ht : t ∈ Icc 0 T) (j : ℤ) : |drive T u j t| ≤ (4*M+1)/10 := by
  rw [drive, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 10)]
  refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans
    (add_le_add (transport_bound hu ht j) ?_)) (by norm_num)
  rw [abs_mul, abs_of_pos (exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr ht.1))).trans
    (initial_le j)

/-- A normalized solution. The cap concerns the error from free heat,
after division by the parity-dependent exponential. -/
structure Normal (T : ℝ) where
  u : ℤ → ℝ → ℝ
  start : ∀ j, u j 0 = 0
  row : ∀ j t, t ∈ Icc 0 T → HasDerivAt (u j)
    (-damp j * u j t + drive T (fun i => u i t) j t) t
  cap : ∀ j t, t ∈ Icc 0 T → |u j t| ≤ 0.0065

private abbrev Space (T : ℝ) := ℤ →ᵇ Icc (0 : ℝ) T →ᵇ ℝ

private def ev (ht : 0 ≤ T) (f : Space T) (s : ℝ) (i : ℤ) :=
  f i (projIcc 0 T ht s)

private theorem ev_le (ht : 0 ≤ T) (f : Space T) (s : ℝ) (i : ℤ) :
    |ev ht f s i| ≤ ‖f‖ := ((f i).norm_coe_le_norm _).trans (f.norm_coe_le_norm i)

private def src (ht : 0 ≤ T) (f : Space T) (j : ℤ) (s : ℝ) :=
  drive T (ev ht f s) j s

private def step (ht : 0 ≤ T) (f : Space T) (j : ℤ) (s : ℝ) :=
  exp (-(damp j * s)) * ∫ r in (0 : ℝ)..s, exp (damp j * r) * src ht f j r

private theorem step_d (ht : 0 ≤ T) (f : Space T) (j : ℤ) (s : ℝ) :
    HasDerivAt (step ht f j) (-damp j * step ht f j s + src ht f j s) s := by
  have e (i : ℤ) : Continuous fun r => ev ht f r i := (f i).continuous.comp continuous_projIcc
  have hc : Continuous fun r => exp (damp j * r) * src ht f j r := by
    unfold src drive heat
    fun_prop
  have di := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  refine ((((hasDerivAt_id' s).const_mul (damp j)).neg.exp).mul di).congr_deriv ?_
  unfold step
  have h : exp (-(damp j * s)) * exp (damp j * s) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  simp only [Pi.neg_apply]
  linarith only [congrArg (fun z => z * src ht f j s) h]

/-- Compare two damped rows directly, allowing a time-dependent barrier. -/
theorem below {x y : ℝ → ℝ} {D : ℝ} (ht : t ∈ Icc 0 T) (hi : x 0 ≤ y 0)
    (h : ∀ s ∈ Icc 0 T, ∃ dx dy, HasDerivAt x dx s ∧ HasDerivAt y dy s ∧
      dx + D*x s ≤ dy + D*y s) : x t ≤ y t := by
  let F := fun s => exp (D*s) * (x s - y s)
  have cap : F t ≤ F 0 := by
    apply LadderPath.dec ht.1
    intro s hs
    obtain ⟨dx,dy,hx,hy,hb⟩ := h s ⟨hs.1, hs.2.trans ht.2⟩
    refine ⟨_, (((hasDerivAt_id' s).const_mul D).exp).mul (hx.sub hy), ?_⟩
    linarith only [mul_le_mul_of_nonneg_left hb (exp_pos (D*s)).le]
  have endpt : F t ≤ 0 := cap.trans (by simpa [F] using hi)
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right endpt (exp_pos _))

theorem barrier {x g : ℝ → ℝ} {B D : ℝ}
    (dx : ∀ s ∈ Icc 0 T, HasDerivAt x (-D * x s + g s) s)
    (hg : ∀ s ∈ Icc 0 T, |g s| ≤ D*B) (hi : x 0 = 0) (hb : 0 ≤ B) (h : t ∈ Icc 0 T) :
    |x t| ≤ B := by
  rw [abs_le]
  constructor
  · refine below (D := D) (x := fun _ => -B) h (by rw [hi]; exact neg_nonpos.mpr hb)
      (fun s hs => ⟨_, _, hasDerivAt_const _ _, dx s hs, ?_⟩)
    linarith only [(abs_le.mp (hg s hs)).1]
  refine below (D := D) (y := fun _ => B) h (by rw [hi]; exact hb)
    (fun s hs => ⟨_, _, dx s hs, hasDerivAt_const _ _, ?_⟩)
  linarith only [(abs_le.mp (hg s hs)).2]

private theorem step_le (ht : 0 ≤ T) (f : Space T) (j : ℤ) (h : t ∈ Icc 0 T) :
    |step ht f j t| ≤ (4*‖f‖+1)/160 := by
  refine barrier (g := src ht f j) (D := damp j) (fun s _ => step_d ht f j s)
    (fun s hs => ?_) (by simp [step]) (by positivity) h
  refine (drive_le (ev_le ht f s) hs j).trans ?_
  linarith only [damp_ge j, mul_le_mul_of_nonneg_right (damp_ge j) (norm_nonneg f)]

private theorem step_dist (ht : 0 ≤ T) (f g : Space T) (j : ℤ) (h : t ∈ Icc 0 T) :
    |step ht f j t - step ht g j t| ≤ 1/40 * ‖f-g‖ := by
  refine barrier (x := fun s => step ht f j s - step ht g j s)
    (g := fun s => src ht f j s - src ht g j s) (D := damp j)
    (fun s _ => ((step_d ht f j s).sub (step_d ht g j s)).congr_deriv (by ring))
    (fun s hs => ?_) (by simp [step]) (by positivity) h
  have cap := transport_bound (ev_le ht (f-g) s) hs j
  rw [abs_le] at cap ⊢
  simp only [src, drive, ev, BoundedContinuousFunction.sub_apply] at cap ⊢
  constructor <;> linarith only [cap, mul_le_mul_of_nonneg_right (damp_ge j) (norm_nonneg (f-g))]

private def update (ht : 0 ≤ T) (f : Space T) : Space T :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun j => BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t : Icc (0 : ℝ) T => step ht f j t)
      ((continuous_iff_continuousAt.mpr fun t =>
        (step_d ht f j t).continuousAt).comp continuous_subtype_val)
      ((4*‖f‖+1)/160) (fun t => step_le ht f j t.property))
    ((4*‖f‖+1)/160) (fun j => (BoundedContinuousFunction.norm_le (by positivity)).mpr
      fun t => step_le ht f j t.property)

private theorem contraction (ht : 0 ≤ T) :
    ContractingWith (⟨1/40, by norm_num⟩ : ℝ≥0) (update ht) := by
  refine ⟨show (1:ℝ)/40 < 1 by norm_num, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  change ‖update ht f - update ht g‖ ≤ (1:ℝ)/40 * ‖f-g‖
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun j =>
    (BoundedContinuousFunction.norm_le (by positivity)).mpr fun t => ?_
  exact step_dist ht f g j t.property

theorem normal_exists (ht : 0 ≤ T) : Nonempty (Normal T) := by
  let f := (contraction ht).fixedPoint (update ht)
  have fix : update ht f = f := (contraction ht).fixedPoint_isFixedPt
  have eq (s : ℝ) (hs : s ∈ Icc 0 T) (i : ℤ) : ev ht f s i = step ht f i s := by
    rw [ev, projIcc_of_mem _ hs]
    exact (congrArg (fun g : Space T => g i ⟨s,hs⟩) fix).symm
  have cap : ‖f‖ ≤ (4*‖f‖+1)/160 := by
    have hu : ‖update ht f‖ ≤ (4*‖f‖+1)/160 :=
      (BoundedContinuousFunction.norm_le (by positivity)).mpr fun j =>
      (BoundedContinuousFunction.norm_le (by positivity)).mpr fun t =>
      step_le ht f j t.property
    rwa [fix] at hu
  refine ⟨step ht f, by simp [step], fun j s hs => ?_, fun j s hs => ?_⟩
  · refine (step_d ht f j s).congr_deriv ?_
    rw [src, funext (eq s hs)]
  rw [← eq s hs]
  exact (ev_le ht f s j).trans (by linarith only [cap])

def Normal.coeff (p : Normal T) (j : ℤ) (s : ℝ) :=
  heat T (weight j) s * p.u j s + exp (-s) * seed j

private theorem heat_mul (T t a b : ℝ) :
    heat T a t * heat T b t = heat T (a+b) t := by
  unfold heat
  rw [← exp_add, add_mul]

private theorem drive_seed (T t : ℝ) (j : ℤ) :
    heat T (weight j) t * initialDrive j =
      heat T 16 t * (seed (j+4) - seed (j-4)) +
      heat T 49 t * (seed (j+7) - seed (j-7)) := by
  unfold initialDrive seed weight
  split_ifs <;> first | ring1 | omega

private theorem drive_eq (p : Normal T) (j : ℤ) (s : ℝ) :
    heat T (weight j) s * drive T (fun i => p.u i s) j s =
      K (1/10 * heat T 16 s) (1/10 * heat T 49 s) (fun i => p.coeff i s) j := by
  have four (i : ℤ) (h : i % 2 = j % 2) : weight i = weight j := by simp [weight, h]
  have seven (i : ℤ) (h : i % 2 ≠ j % 2) :
      heat T 49 s * heat T (weight i) s = heat T (weight j) s * heat T (jump j) s := by
    rw [heat_mul, heat_mul]
    congr 1
    unfold weight jump
    split_ifs <;> first | norm_num1; done | omega
  unfold drive K Normal.coeff
  dsimp only
  rw [four (j+4) (by omega), four (j-4) (by omega)]
  linarith only [congrArg (fun a => a * exp (-s)) (drive_seed T s j),
    congrArg (fun a => a * p.u (j+7) s) (seven (j+7) (by omega)),
    congrArg (fun a => a * p.u (j-7) s) (seven (j-7) (by omega))]

/-- Recover the original, unweighted heat and transport equations. -/
def Normal.path (p : Normal T) : Path T (1/10) (1/10) where
  q := p.coeff
  start j := by simp [coeff, p.start]
  row j s hs := by
    refine (((heat_d T (weight j) s).mul (p.row j s hs)).add
      ((LadderPath.decay s).mul_const (seed j))).congr_deriv ?_
    rw [← drive_eq]
    unfold damp coeff
    by_cases h : j = 1
    · subst j
      norm_num
      ring
    simp only [seed, if_neg h]
    ring

/-- The uniform estimate gains two powers on every row before removal
of the exponential weight. -/
theorem Normal.spatial (p : Normal T) (j : ℤ) (h : t ∈ Icc 0 T) :
    |p.u j t| ≤ 0.103 / damp j := by
  have d : 0 < damp j := by linarith only [damp_ge j]
  refine barrier (g := fun s => drive T (fun i => p.u i s) j s)
    (D := damp j) (p.row j) (fun s hs => ?_) (p.start j) (by positivity) h
  rw [mul_div_cancel₀ _ d.ne']
  exact (drive_le (fun i => p.cap i s hs) hs j).trans (by norm_num)

end
end Navier.Shear.Nonlinear.Column.Interference

/-- info: 'Navier.Shear.Nonlinear.Column.Interference.normal_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Interference.normal_exists
