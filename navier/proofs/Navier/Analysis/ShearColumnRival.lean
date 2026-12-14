import Navier.Analysis.ShearColumnPassive
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.FinCases

/-!
#. Both first sidebands still allow an overshoot

Truncate the reverse scalar adjoint for a single decaying sinusoidal roll
to (j,1) with j = -1,0,1. In the normalization of PassivePath, write L
for the middle mode, P for the detector and M for its opposite sideband.
Both skew links have the same rate k exp(t), with k = 0.94. Thus the roll
norm at launch is k exp(T). The sum P + M decays freely. In the variables

    D = exp(t) (P - M),    F = W + 6 exp(-t) L

the remaining system is triangular up to a two-dimensional oscillator.
We solve it on the full time slab and enclose the output by successive
integrations of explicit exponential polynomials. No time stepping enters
the proof. The discarded edges to j = ±2 matter. This is a counterexample
to an estimate on the compression. The full column remains open.
-/

namespace Navier.Shear.Nonlinear.Column.Rival

open Set Real

set_option autoImplicit false
noncomputable section

variable {T t : ℝ}

private theorem inc {g : ℝ → ℝ}
    (h : ∀ s ∈ Icc 0 T, ∃ v, HasDerivWithinAt g v (Icc 0 T) s ∧ 0 ≤ v) :
    MonotoneOn g (Icc 0 T) := by
  choose v hv hp using h
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun s hs => (hv s hs).continuousWithinAt)
  · intro s hs
    exact (hv s (interior_subset hs)).differentiableWithinAt.mono interior_subset
  · intro s hs
    rw [((hv s (interior_subset hs)).hasDerivAt (mem_interior_iff_mem_nhds.mp hs)).deriv]
    exact hp s (interior_subset hs)

private theorem compare {g h : ℝ → ℝ} (h0 : g 0 ≤ h 0)
    (d : ∀ s ∈ Icc 0 T, ∃ u v, HasDerivWithinAt g u (Icc 0 T) s ∧
      HasDerivWithinAt h v (Icc 0 T) s ∧ u ≤ v) (ht : t ∈ Icc 0 T) : g t ≤ h t := by
  have m : MonotoneOn (fun s => h s - g s) (Icc 0 T) := by
    apply inc
    intro s hs
    obtain ⟨_, _, a, b, c⟩ := d s hs
    exact ⟨_, b.sub a, sub_nonneg.mpr c⟩
  exact sub_nonneg.mp ((sub_nonneg.mpr h0).trans
    (m (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1))

private theorem horizon (peak : LinearPeak T) : exp T ∈ Icc 1.91227756 1.91227757 := by
  constructor
  · apply le_of_mul_le_mul_left _ (exp_pos (-T))
    rw [← exp_add, neg_add_cancel, exp_zero]
    linarith only [peak.coordinate.2]
  · apply le_of_mul_le_mul_left _ (exp_pos (-T))
    rw [← exp_add, neg_add_cancel, exp_zero]
    linarith only [peak.coordinate.1]

/-- The compressed oscillator in coordinates with the heat factor removed. -/
structure Orbit (T : ℝ) where
  L : ℝ → ℝ
  D : ℝ → ℝ
  F : ℝ → ℝ
  initial : L 0 = 0 ∧ D 0 = 1 ∧ F 0 = 0
  bound : ∀ t ∈ Icc 0 T, D t ≤ 1
  low : ∀ t ∈ Icc 0 T, HasDerivWithinAt L (0.94 * D t) (Icc 0 T) t
  diff : ∀ t ∈ Icc 0 T, HasDerivWithinAt D (-1.88 * exp t ^ 2 * L t) (Icc 0 T) t
  gain : ∀ t ∈ Icc 0 T, HasDerivWithinAt F (5.64 * exp (-t) * D t) (Icc 0 T) t

/- Clipping makes the vector field bounded for the existence argument.
The first lower iterate for D already proves clipping never acts. -/
private def clip (x : ℝ) := min (max x 0) 1
private def factor (t : ℝ) : Fin 3 → ℝ := ![0.94, -1.88 * exp t ^ 2, 5.64 * exp (-t)]
private def pick : Fin 3 → Fin 3 := ![1, 0, 1]
private def field (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :=
  factor t i * clip (x (pick i))

private theorem clips (x : ℝ) : clip x ∈ Icc 0 1 :=
  ⟨le_min (le_max_right ..) zero_le_one, min_le_right ..⟩

private theorem factors (peak : LinearPeak T) (ht : t ∈ Icc 0 T) (i : Fin 3) :
    |factor t i| ≤ 8 := by
  have b := pow_le_pow_left₀ (exp_pos t).le
    ((exp_le_exp.mpr ht.2).trans (horizon peak).2) 2
  have a := exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)
  fin_cases i
  · change |(0.94 : ℝ)| ≤ 8
    norm_num
  · change |-1.88 * exp t ^ 2| ≤ 8
    rw [abs_mul, abs_of_nonneg (sq_nonneg (exp t))]
    norm_num
    linarith only [b]
  · change |5.64 * exp (-t)| ≤ 8
    rw [abs_of_pos (by positivity)]
    linarith only [a]

private theorem picard (peak : LinearPeak T) :
    IsPicardLindelof field (⟨0, left_mem_Icc.mpr peak.mem.1⟩ : Icc (0 : ℝ) T)
      ![0, 1, 0] 8 0 8 8 where
  lipschitzOnWith := by
    intro t ht
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x _ y _
    apply dist_pi_le_iff'.mpr
    intro i
    have lip : LipschitzWith 1 clip := (LipschitzWith.id.max_const 0).min_const 1
    have d := lip.dist_le_mul (x (pick i)) (y (pick i))
    rw [NNReal.coe_one, one_mul] at d
    rw [NNReal.coe_ofNat, Real.dist_eq, field, field, ← mul_sub, abs_mul]
    exact mul_le_mul (factors peak ht i) (d.trans (dist_le_pi_dist x y (pick i)))
      (abs_nonneg _) (by norm_num)
  continuousOn := by
    intro x _
    apply continuousOn_pi.mpr
    intro i
    unfold field
    apply ContinuousOn.mul _ continuousOn_const
    fin_cases i
    · exact continuousOn_const
    · change ContinuousOn (fun t => -1.88 * exp t ^ 2) _
      fun_prop
    · change ContinuousOn (fun t => 5.64 * exp (-t)) _
      fun_prop
  norm_le := by
    intro t ht x _
    rw [NNReal.coe_ofNat]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)).mpr
    intro i
    rw [Real.norm_eq_abs, field, abs_mul, abs_of_nonneg (clips _).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (clips _).2).trans (factors peak ht i)
  mul_max_le := by
    simp only [NNReal.coe_ofNat, NNReal.coe_zero, sub_zero, max_eq_left peak.mem.1]
    linarith only [peak.mem.2]

private def jet (n : ℕ) (a b t : ℝ) := (a + b * t) * exp t ^ n

private theorem jetD (n : ℕ) (a b t : ℝ) :
    HasDerivAt (jet n a b) ((b + n * (a + b * t)) * exp t ^ n) t := by
  refine ((((hasDerivAt_id' t).const_mul b).const_add a).mul
    ((hasDerivAt_exp t).fun_pow n)).congr_deriv ?_
  cases n
  · simp
  · simp only [Nat.add_sub_cancel]
    ring

private def l1 (t : ℝ) := 0.94 * t
private def d2 := fun t => 0.5582 + jet 2 0.4418 (-0.8836) t

private theorem l1D (t : ℝ) : HasDerivAt l1 0.94 t := by
  exact ((hasDerivAt_id' t).const_mul (0.94 : ℝ)).congr_deriv (by ring)

private theorem d2D (t : ℝ) : HasDerivAt d2 (-1.88 * exp t ^ 2 * l1 t) t := by
  refine ((jetD 2 0.4418 (-0.8836) t).const_add 0.5582).congr_deriv ?_
  unfold l1
  ring

private theorem d2pos (peak : LinearPeak T) (ht : t ∈ Icc 0 T) : 0 ≤ d2 t := by
  have a := mul_le_mul_of_nonneg_right peak.time.2.le (sq_nonneg (exp t))
  have b := pow_le_pow_left₀ (exp_pos t).le
    ((exp_le_exp.mpr ht.2).trans (horizon peak).2) 2
  unfold d2 jet
  linarith only [a, b, mul_le_mul_of_nonneg_right ht.2 (sq_nonneg (exp t))]

/-- The exact time-varying oscillator has a trajectory on the entire slab. -/
theorem exists_orbit (peak : LinearPeak T) : Nonempty (Orbit T) := by
  obtain ⟨x, init, ode⟩ := (picard peak).exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  let L (s : ℝ) := x s 0
  let D (s : ℝ) := x s 1
  let F (s : ℝ) := x s 2
  have start : L 0 = 0 ∧ D 0 = 1 ∧ F 0 = 0 := by
    change x 0 = _ at init
    unfold L D F
    rw [init]
    exact ⟨rfl, rfl, rfl⟩
  have dl (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt L (0.94 * clip (D s)) (Icc 0 T) s :=
    (hasDerivWithinAt_pi.mp (ode s hs)) 0
  have dd (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt D (-1.88 * exp s ^ 2 * clip (L s)) (Icc 0 T) s :=
    (hasDerivWithinAt_pi.mp (ode s hs)) 1
  have ls (s : ℝ) (hs : s ∈ Icc 0 T) : 0 ≤ L s ∧ L s ≤ l1 s := by
    constructor
    · rw [← start.1]
      exact inc (g := L) (fun u hu => ⟨_, dl u hu, mul_nonneg (by norm_num) (clips _).1⟩)
        (left_mem_Icc.mpr peak.mem.1) hs hs.1
    · apply compare (by simp [start.1, l1]) _ hs
      exact fun u hu => ⟨_, _, dl u hu, (l1D u).hasDerivWithinAt,
        mul_le_of_le_one_right (by norm_num) (clips _).2⟩
  have cl (s : ℝ) (hs : s ∈ Icc 0 T) : clip (L s) = L s := by
    obtain ⟨a, b⟩ := ls s hs
    unfold l1 at b
    rw [clip, max_eq_left a, min_eq_left (by linarith only [b, hs.2, peak.mem.2])]
  have cd (s : ℝ) (hs : s ∈ Icc 0 T) : clip (D s) = D s := by
    have lo : d2 s ≤ D s := by
      apply compare (by norm_num [d2, jet, start.2.1]) _ hs
      intro u hu
      refine ⟨_, _, (d2D u).hasDerivWithinAt, dd u hu, ?_⟩
      rw [cl u hu]
      exact mul_le_mul_of_nonpos_left (ls u hu).2
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
    have hi : D s ≤ 1 := by
      apply compare (h := fun _ => 1) start.2.1.le _ hs
      exact fun u hu => ⟨_, _, dd u hu, (hasDerivAt_const u 1).hasDerivWithinAt,
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
          (sq_nonneg _)) (clips _).1⟩
    rw [clip, max_eq_left ((d2pos peak hs).trans lo), min_eq_left hi]
  refine ⟨⟨L, D, F, start, ?_, ?_, ?_, ?_⟩⟩
  · intro s hs
    rw [← cd s hs]
    exact (clips _).2
  · exact fun s hs => (dl s hs).congr_deriv (by rw [cd s hs])
  · exact fun s hs => (dd s hs).congr_deriv (by rw [cl s hs])
  · intro s hs
    have df : HasDerivWithinAt F (5.64 * exp (-s) * clip (D s)) (Icc 0 T) s :=
      (hasDerivWithinAt_pi.mp (ode s hs)) 2
    rwa [cd s hs] at df

/- Alternating Picard bounds. Each identity is checked by differentiation.
The index counts powers of k after collecting equal exponentials. -/
private def l3 (t : ℝ) :=
    jet 0 (-103823/250000) (131177/250000) t +
    jet 2 (103823/250000) (-103823/250000) t

private theorem l3D (t : ℝ) : HasDerivAt l3 (0.94 * d2 t) t := by
  refine ((jetD 0 (-103823/250000) (131177/250000) t).add
    (jetD 2 (103823/250000) (-103823/250000) t)).congr_deriv ?_
  unfold d2 jet
  ring

private def d4 (t : ℝ) :=
    jet 0 (60699681/100000000) 0 t +
    jet 2 (15924681/25000000) (-6165319/12500000) t +
    jet 4 (-4879681/20000000) (4879681/25000000) t

private theorem d4D (t : ℝ) : HasDerivAt d4 (-1.88 * exp t ^ 2 * l3 t) t := by
  refine (((jetD 0 (60699681/100000000) 0 t).add
    (jetD 2 (15924681/25000000) (-6165319/12500000) t)).add
    (jetD 4 (-4879681/20000000) (4879681/25000000) t)).congr_deriv ?_
  unfold l3 jet
  ring

private def l5 (t : ℝ) :=
    jet 0 (-3464884979/10000000000) (2852885007/5000000000) t +
    jet 2 (103823/250000) (-289769993/1250000000) t +
    jet 4 (-688035021/10000000000) (229345007/5000000000) t

private theorem l5D (t : ℝ) : HasDerivAt l5 (0.94 * d4 t) t := by
  refine (((jetD 0 (-3464884979/10000000000) (2852885007/5000000000) t).add
    (jetD 2 (103823/250000) (-289769993/1250000000) t)).add
    (jetD 4 (-688035021/10000000000) (229345007/5000000000) t)).congr_deriv ?_
  unfold d4 jet
  ring

private def d6 (t : ℝ) :=
    jet 0 (2720706429671/4500000000000) 0 t +
    jet 2 (148467594671/250000000000) (-134085595329/250000000000) t +
    jet 4 (-111212809671/500000000000) (13619189671/125000000000) t +
    jet 6 (10779215329/450000000000) (-10779215329/750000000000) t

private theorem d6D (t : ℝ) : HasDerivAt d6 (-1.88 * exp t ^ 2 * l5 t) t := by
  refine ((((jetD 0 (2720706429671/4500000000000) 0 t).add
    (jetD 2 (148467594671/250000000000) (-134085595329/250000000000) t)).add
    (jetD 4 (-111212809671/500000000000) (13619189671/125000000000) t)).add
    (jetD 6 (10779215329/450000000000) (-10779215329/750000000000) t)).congr_deriv ?_
  unfold l5 jet
  ring

private def l7 (t : ℝ) :=
    jet 0 (-473332326490093/1350000000000000) (127873202194537/225000000000000) t +
    jet 2 (20257976879537/50000000000000) (-6302022980463/25000000000000) t +
    jet 4 (-2933551984537/50000000000000) (640101914537/25000000000000) t +
    jet 6 (5572854325093/1350000000000000) (-506623120463/225000000000000) t

private theorem l7D (t : ℝ) : HasDerivAt l7 (0.94 * d6 t) t := by
  refine ((((jetD 0 (-473332326490093/1350000000000000) (127873202194537/225000000000000) t).add
    (jetD 2 (20257976879537/50000000000000) (-6302022980463/25000000000000) t)).add
    (jetD 4 (-2933551984537/50000000000000) (640101914537/25000000000000) t)).add
    (jetD 6 (5572854325093/1350000000000000) (-506623120463/225000000000000) t)).congr_deriv ?_
  unfold d6 jet
  ring


private def f7 (t : ℝ) :=
  -9185568214213/3662109375000 + exp (-t) * (
    jet 0 (-127873202194537/37500000000000) 0 t +
    jet 2 (3983999979/625000000) (-18906068941389/6250000000000) t +
    jet 4 (-18241413821759/37500000000000) (640101914537/3125000000000) t +
    jet 6 (3546361843241/117187500000000) (-506623120463/31250000000000) t)

private theorem decay (t : ℝ) : HasDerivAt (fun s => exp (-s)) (-exp (-t)) t := by
  simpa using (hasDerivAt_id' t).neg.exp

private theorem f7D (t : ℝ) : HasDerivAt f7 (5.64 * exp (-t) * d6 t) t := by
  have h := (((jetD 0 (-127873202194537/37500000000000) 0 t).add
    (jetD 2 (3983999979/625000000) (-18906068941389/6250000000000) t)).add
    (jetD 4 (-18241413821759/37500000000000) (640101914537/3125000000000) t)).add
    (jetD 6 (3546361843241/117187500000000) (-506623120463/31250000000000) t)
  refine (((decay t).mul h).const_add (-9185568214213/3662109375000)).congr_deriv ?_
  unfold d6 jet
  simp only [Pi.add_apply]
  ring

namespace Orbit

variable (o : Orbit T)

private theorem iterates (ht : t ∈ Icc 0 T) :
    l7 t ≤ o.L t ∧ d6 t ≤ o.D t ∧ f7 t ≤ o.F t := by
  have a (s : ℝ) (hs : s ∈ Icc 0 T) : o.L s ≤ l1 s := by
    apply compare (by simp [o.initial.1, l1]) _ hs
    exact fun u hu => ⟨_, _, o.low u hu, (l1D u).hasDerivWithinAt,
      mul_le_of_le_one_right (by norm_num) (o.bound u hu)⟩
  have neg (u : ℝ) : -1.88 * exp u ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
  have b (s : ℝ) (hs : s ∈ Icc 0 T) : d2 s ≤ o.D s := by
    apply compare (by norm_num [d2, jet, o.initial.2.1]) _ hs
    exact fun u hu => ⟨_, _, (d2D u).hasDerivWithinAt, o.diff u hu,
      mul_le_mul_of_nonpos_left (a u hu) (neg u)⟩
  have c (s : ℝ) (hs : s ∈ Icc 0 T) : l3 s ≤ o.L s := by
    apply compare (by norm_num [l3, jet, o.initial.1]) _ hs
    exact fun u hu => ⟨_, _, (l3D u).hasDerivWithinAt, o.low u hu,
      mul_le_mul_of_nonneg_left (b u hu) (by norm_num)⟩
  have d (s : ℝ) (hs : s ∈ Icc 0 T) : o.D s ≤ d4 s := by
    apply compare (by norm_num [d4, jet, o.initial.2.1]) _ hs
    exact fun u hu => ⟨_, _, o.diff u hu, (d4D u).hasDerivWithinAt,
      mul_le_mul_of_nonpos_left (c u hu) (neg u)⟩
  have e (s : ℝ) (hs : s ∈ Icc 0 T) : o.L s ≤ l5 s := by
    apply compare (by norm_num [l5, jet, o.initial.1]) _ hs
    exact fun u hu => ⟨_, _, o.low u hu, (l5D u).hasDerivWithinAt,
      mul_le_mul_of_nonneg_left (d u hu) (by norm_num)⟩
  have f (s : ℝ) (hs : s ∈ Icc 0 T) : d6 s ≤ o.D s := by
    apply compare (by norm_num [d6, jet, o.initial.2.1]) _ hs
    exact fun u hu => ⟨_, _, (d6D u).hasDerivWithinAt, o.diff u hu,
      mul_le_mul_of_nonpos_left (e u hu) (neg u)⟩
  refine ⟨?_, f t ht, ?_⟩
  · apply compare (by norm_num [l7, jet, o.initial.1]) _ ht
    exact fun u hu => ⟨_, _, (l7D u).hasDerivWithinAt, o.low u hu,
      mul_le_mul_of_nonneg_left (f u hu) (by norm_num)⟩
  · apply compare (by norm_num [f7, jet, o.initial.2.2]) _ ht
    exact fun u hu => ⟨_, _, (f7D u).hasDerivWithinAt, o.gain u hu,
      mul_le_mul_of_nonneg_left (f u hu) (by positivity)⟩

private theorem monomials (peak : LinearPeak T) (n : ℕ) :
    1.91227756 ^ n ≤ exp T ^ n ∧ exp T ^ n ≤ 1.91227757 ^ n ∧
    0.64829497290 * 1.91227756 ^ n ≤ T * exp T ^ n ∧
    T * exp T ^ n ≤ 0.64829497291 * 1.91227757 ^ n := by
  have lo := pow_le_pow_left₀ (by norm_num) (horizon peak).1 n
  have hi := pow_le_pow_left₀ (exp_pos _).le (horizon peak).2 n
  exact ⟨lo, hi, mul_le_mul peak.time.1.le lo (by positivity) peak.mem.1,
    mul_le_mul peak.time.2.le hi (by positivity) (by norm_num)⟩

/-- Lower enclosures on the same orbit, with no independent maximization. -/
theorem endpoints (peak : LinearPeak T) :
    0.46968 ≤ o.L T ∧ 0.19068 ≤ o.D T ∧ 2.18014 ≤ o.F T := by
  obtain ⟨l, d, f⟩ := o.iterates (right_mem_Icc.mpr peak.mem.1)
  obtain ⟨a, b, c, e⟩ := monomials peak 2
  obtain ⟨g, h, i, j⟩ := monomials peak 4
  obtain ⟨k, m, n, p⟩ := monomials peak 6
  refine ⟨le_trans ?_ l, le_trans ?_ d, le_trans ?_ f⟩
  · unfold l7 jet
    linarith only [peak.time.1, a, e, h, i, k, p]
  · unfold d6 jet
    linarith only [a, e, h, i, k, p]
  · unfold f7 jet
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul peak.coordinate.1.le
      (show 8.96555 ≤ _ by linarith only [a, e, h, i, k, p]) (by norm_num) (exp_pos _).le))
    norm_num

end Orbit

def roll (T : ℝ) := 0.94 * exp T
def rate (T t : ℝ) := exp (-T) * roll T * exp t

private theorem rate_eq (T t : ℝ) : rate T t = 0.94 * exp t := by
  rw [rate, roll, mul_left_comm, ← exp_add, neg_add_cancel, exp_zero, mul_one]

namespace Orbit

variable (o : Orbit T)

def P (t : ℝ) := exp (-t) * (1 + o.D t) / 2
def M (t : ℝ) := exp (-t) * (1 - o.D t) / 2
def W (t : ℝ) := o.F t - 6 * exp (-t) * o.L t
def E (t : ℝ) := o.L t ^ 2 + o.P t ^ 2 + o.M t ^ 2

theorem start : o.P 0 = 1 ∧ o.M 0 = 0 ∧ o.L 0 = 0 ∧ o.W 0 = 0 := by
  norm_num [P, M, W, o.initial.1, o.initial.2.1, o.initial.2.2]

/-- The same prescribed rate appears at all four entries of the skew block.
The source uses the signed middle coordinate of this very trajectory. -/
theorem equations (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt o.P (-o.P t - rate T t * o.L t) (Icc 0 T) t ∧
    HasDerivWithinAt o.M (-o.M t + rate T t * o.L t) (Icc 0 T) t ∧
    HasDerivWithinAt o.L (rate T t * (o.P t - o.M t)) (Icc 0 T) t ∧
    HasDerivWithinAt o.W (6 * exp (-t) * o.L t) (Icc 0 T) t := by
  have a := (decay t).hasDerivWithinAt (s := Icc 0 T)
  have b := o.diff t ht
  have c := o.low t ht
  rw [rate_eq]
  refine ⟨((a.mul (b.const_add 1)).div_const 2).congr_deriv ?_,
    ((a.mul (b.const_sub 1)).div_const 2).congr_deriv ?_, c.congr_deriv ?_,
    ((o.gain t ht).sub ((a.const_mul 6).mul c)).congr_deriv ?_⟩
  · unfold P
    rw [exp_neg]
    field_simp
    ring
  · unfold M
    rw [exp_neg]
    field_simp
    ring
  · unfold P M
    rw [exp_neg]
    field_simp
    ring
  · ring

theorem dissipation (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt o.E (-2 * (o.P t ^ 2 + o.M t ^ 2)) (Icc 0 T) t := by
  obtain ⟨a, b, c, _⟩ := o.equations ht
  refine (((c.fun_pow 2).add (a.fun_pow 2)).add (b.fun_pow 2)).congr_deriv ?_
  norm_num
  ring

/-- On zero extension to the whole nearest-neighbor ladder, these are
the squared residuals of the two omitted equations at j = ±2. Their
sum is uniformly positive even if both retained links are exact. -/
theorem omitted (t : ℝ) :
    (rate T t * o.P t)^2 + (rate T t * o.M t)^2 = 0.4418 * (1 + o.D t ^ 2) ∧
    0.4418 ≤ (rate T t * o.P t)^2 + (rate T t * o.M t)^2 := by
  have eq : (rate T t * o.P t)^2 + (rate T t * o.M t)^2 = 0.4418 * (1 + o.D t ^ 2) := by
    rw [rate_eq, P, M, exp_neg]
    field_simp
    ring
  exact ⟨eq, by rw [eq]; linarith only [sq_nonneg (o.D t)]⟩

private theorem energy_eq (t : ℝ) :
    o.E t = o.L t ^ 2 + exp (-t)^2 * (1 + o.D t ^ 2) / 2 := by
  unfold E P M
  ring

/-- The scalar input coordinate is along the final adjoint. -/
def response : Response ℝ where
  spend := roll T ^ 2
  roll := roll T
  forced := o.F T
  passive := exp (-T) * √(o.E T)
  nonneg := by unfold roll; positivity
  budget := le_rfl

/-- The compression also realizes every differential and endpoint
hypothesis of the earlier passive estimate. -/
def path : PassivePath o.response T where
  E := o.E
  L := o.L
  W := o.W
  energy := fun t ht => (o.dissipation ht).continuousWithinAt
  low := fun t ht => (o.low t ht).continuousWithinAt
  source := fun t ht => (o.equations ht).2.2.2.continuousWithinAt
  initial := by norm_num [E, o.start.1, o.start.2.1, o.start.2.2.1, o.start.2.2.2]
  projection := by
    intro t _
    unfold E
    linarith only [sq_nonneg (o.P t), sq_nonneg (o.M t)]
  rates := by
    intro t ht
    have h := Ico_subset_Icc_self ht
    have m : Icc 0 T ∈ nhdsWithin t (Ici t) :=
      Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)
    obtain ⟨_, _, l, w⟩ := o.equations h
    let r := √(o.P t ^ 2 + o.M t ^ 2)
    have sq : r^2 = o.P t ^ 2 + o.M t ^ 2 := sq_sqrt (by positivity)
    refine ⟨_, _, _, r, (o.dissipation h).mono_of_mem_nhdsWithin m,
      l.mono_of_mem_nhdsWithin m, w.mono_of_mem_nhdsWithin m, by rw [sq], ?_, le_rfl⟩
    have b : o.P t - o.M t ≤ 2 * r := by
      apply le_of_sq_le_sq _ (by unfold r; positivity)
      linarith only [sq, sq_nonneg (o.P t + o.M t), sq_nonneg (o.P t), sq_nonneg (o.M t)]
    have k : 0 ≤ rate T t := by rw [rate_eq]; positivity
    change rate T t * _ ≤ 2 * exp (-T) * roll T * exp t * r
    exact (mul_le_mul_of_nonneg_left b k).trans_eq (by unfold rate; ring)
  passive := by
    have pos : 0 ≤ o.E T := by unfold E; positivity
    simp only [response, Real.norm_eq_abs, sq_abs, mul_pow, sq_sqrt pos]
  forced := by
    simp only [response, W, sub_add_cancel]
    exact le_rfl

end Orbit

/-- The scalar energy exactly fills the unused part of budget four. -/
def launch (T : ℝ) := √(4 - roll T ^ 2)

private theorem launch_bound (peak : LinearPeak T) :
    0.87683 ≤ launch T ∧ roll T ^ 2 + launch T ^ 2 = 4 := by
  have cap : 0.87683 ^ 2 ≤ 4 - roll T ^ 2 := by
    unfold roll
    linarith only [pow_le_pow_left₀ (exp_pos _).le (horizon peak).2 2]
  refine ⟨le_sqrt_of_sq_le cap, ?_⟩
  rw [launch, sq_sqrt ((sq_nonneg _).trans cap), add_sub_cancel]

namespace Orbit

variable (o : Orbit T)

private theorem passive_lower (peak : LinearPeak T) :
    0.314763 ≤ exp (-T) * √(o.E T) := by
  obtain ⟨l, d, _⟩ := o.endpoints peak
  have a := pow_le_pow_left₀ (by norm_num) peak.coordinate.1.le 2
  have e : 0.46968 ^ 2 + 0.52293663821004 ^ 2 * (1 + 0.19068 ^ 2) / 2 ≤ o.E T := by
    rw [o.energy_eq]
    refine add_le_add (pow_le_pow_left₀ (by norm_num) l 2) ?_
    exact div_le_div_of_nonneg_right (mul_le_mul a
      (add_le_add_right (pow_le_pow_left₀ (by norm_num) d 2) _) (by positivity)
      (sq_nonneg _)) (by norm_num)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt (by unfold E; positivity)]
  exact le_trans (by norm_num) (mul_le_mul a e (by positivity) (sq_nonneg _))

theorem score (peak : LinearPeak T) :
    o.response.energy (launch T) = 4 ∧
    2.45613 < o.response.amplitude (launch T) := by
  obtain ⟨h, e⟩ := launch_bound peak
  constructor
  · simpa only [Response.energy, response, Real.norm_eq_abs, sq_abs] using e
  · simp only [Response.amplitude, response, Real.inner_apply]
    have a := mul_le_mul (o.passive_lower peak) h (by norm_num) (by positivity)
    linarith only [a, (o.endpoints peak).2.2]

/-- Explicit scalar coefficients along the adjoint. No relaxation of
the scalar launch space is needed to obtain the overshoot. -/
theorem coefficients (peak : LinearPeak T) :
    ∃ x y z : ℝ, roll T ^ 2 + x^2 + y^2 + z^2 = 4 ∧
      2.45613 < o.F T + exp (-T) * (o.L T * x + o.P T * y + o.M T * z) := by
  have pos : 0 < o.E T := by rw [energy_eq]; positivity
  let r := launch T / √(o.E T)
  have eq : r * √(o.E T) = launch T := div_mul_cancel₀ _ (sqrt_pos.mpr pos).ne'
  have sq := sq_sqrt pos.le
  refine ⟨r * o.L T, r * o.P T, r * o.M T, ?_, ?_⟩
  · calc
      _ = roll T ^ 2 + r^2 * o.E T := by unfold E; ring
      _ = 4 := by rw [← sq, ← mul_pow, eq, (launch_bound peak).2]
  · apply (o.score peak).2.trans_eq
    simp only [Response.amplitude, response, Real.inner_apply]
    calc
      _ = o.F T + exp (-T) * (r * o.E T) := by
        rw [← eq]
        conv_rhs => rw [← sq]
        ring
      _ = _ := by unfold E; ring

end Orbit

/-- Existence, exact budget, and failure of the proposed line for the
two-sided compression. Together with Orbit.omitted this separates the
first conjugate coupling from the next pair of outgoing edges. -/
theorem violates (peak : LinearPeak T) :
    ∃ o : Orbit T, Nonempty (PassivePath o.response T) ∧
      o.response.energy (launch T) = 4 ∧ 2.45613 < o.response.amplitude (launch T) ∧
      ¬o.response.Supports 1.68 0.192 := by
  obtain ⟨o⟩ := exists_orbit peak
  obtain ⟨e, s⟩ := o.score peak
  refine ⟨o, ⟨o.path⟩, e, s, fun h => ?_⟩
  have cap := h (launch T)
  rw [e] at cap
  linarith only [cap, s]

namespace Orbit

variable (o : Orbit T)

/-- Excess of the compressed, scalar-optimized price. -/
def excess := o.F T + exp (-T)^2 * o.E T / 0.768 - (1.68 + 0.192 * roll T ^ 2)

theorem excess_gt (peak : LinearPeak T) : 0.00876 < o.excess := by
  have q := pow_le_pow_left₀ (by norm_num) (o.passive_lower peak) 2
  rw [mul_pow, sq_sqrt (by unfold E; positivity)] at q
  have b := pow_le_pow_left₀ (exp_pos _).le (horizon peak).2 2
  unfold excess roll
  ring_nf
  linarith only [b, q, (o.endpoints peak).2.2]

/-- Signed correction against the three retained coefficients. The new
response can have a different scalar launch space. -/
def correction (f l p m : ℝ) :=
  o.F T - f + 2 * exp (-T)^2 / 0.768 *
    (o.L T * (o.L T - l) + o.P T * (o.P T - p) + o.M T * (o.M T - m))

/-- Cost of the discrepancy in retained coefficients and of the entire
exterior, whose scaled norm is r. -/
def discrepancy (l p m r : ℝ) :=
  exp (-T)^2 / 0.768 * ((o.L T - l)^2 + (o.P T - p)^2 + (o.M T - m)^2 + r^2)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {c : Response H} {l p m r : ℝ}

/-- Exact signed target at this spend. Restoring an exterior energy
penalty alone cannot close the gap. The retained modes or forcing must
also change in the favorable direction. -/
theorem return_iff (spend : c.spend = roll T ^ 2)
    (mass : ‖c.passive‖^2 = exp (-T)^2 * (l^2 + p^2 + m^2 + r^2)) :
    c.Supports 1.68 0.192 ↔
      o.excess + o.discrepancy l p m r ≤ o.correction c.forced l p m := by
  rw [c.supports_iff (by norm_num), Response.Reduced, mass, spend]
  unfold excess discrepancy correction E
  ring_nf
  constructor <;> intro h <;> linarith only [h]

theorem return_needed (peak : LinearPeak T) (spend : c.spend = roll T ^ 2)
    (mass : ‖c.passive‖^2 = exp (-T)^2 * (l^2 + p^2 + m^2 + r^2))
    (support : c.Supports 1.68 0.192) :
    0.00876 + o.discrepancy l p m r < o.correction c.forced l p m :=
  lt_of_lt_of_le (add_lt_add_left (o.excess_gt peak) _) ((o.return_iff spend mass).mp support)

/-- A test on just the three retained equations recovers the signed
correction. Here x, y, z are the replacement middle, detector and opposite
sideband. The missing edges subtract u and v from the two sideband rates.
The reverse test a, b, d charges their signed work into J. All differential
identities refer to the same replacement path. -/
theorem correction_eq_work (ht : 0 ≤ T)
    {x y z w u v a b d J : ℝ → ℝ}
    (initial : x 0 = 0 ∧ y 0 = 1 ∧ z 0 = 0 ∧ w 0 = 0 ∧ J 0 = 0)
    (terminal : a T = 6 * exp (-T) + 2 * exp (-T)^2 / 0.768 * o.L T ∧
      b T = 2 * exp (-T)^2 / 0.768 * o.P T ∧ d T = 2 * exp (-T)^2 / 0.768 * o.M T)
    (replacement : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt x (rate T t * (y t - z t)) (Icc 0 T) t ∧
      HasDerivWithinAt y (-y t - rate T t * x t - u t) (Icc 0 T) t ∧
      HasDerivWithinAt z (-z t + rate T t * x t - v t) (Icc 0 T) t ∧
      HasDerivWithinAt w (6 * exp (-t) * x t) (Icc 0 T) t)
    (test : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt a (rate T t * (b t - d t) - 6 * exp (-t)) (Icc 0 T) t ∧
      HasDerivWithinAt b (b t - rate T t * a t) (Icc 0 T) t ∧
      HasDerivWithinAt d (d t + rate T t * a t) (Icc 0 T) t)
    (work : ∀ t ∈ Icc 0 T, HasDerivWithinAt J (b t * u t + d t * v t) (Icc 0 T) t) :
    o.correction (w T + 6 * exp (-T) * x T) (x T) (y T) (z T) = J T := by
  let g (s : ℝ) := o.W s - w s + a s * (o.L s - x s) +
    b s * (o.P s - y s) + d s * (o.M s - z s)
  have h (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt g (b s * u s + d s * v s) (Icc 0 T) s := by
    obtain ⟨hx, hy, hz, hw⟩ := replacement s hs
    obtain ⟨ha, hb, hd⟩ := test s hs
    obtain ⟨hp, hm, hl, hW⟩ := o.equations hs
    refine ((((hW.sub hw).add (ha.mul (hl.sub hx))).add (hb.mul (hp.sub hy))).add
      (hd.mul (hm.sub hz))).congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  have start : g 0 = J 0 := by
    obtain ⟨hx, hy, hz, hw, hj⟩ := initial
    obtain ⟨hp, hm, hl, hW⟩ := o.start
    simp [g, hx, hy, hz, hw, hj, hp, hm, hl, hW]
  have stop : g T = J T := le_antisymm
    (compare start.le (fun s hs => ⟨_, _, h s hs, work s hs, le_rfl⟩) (right_mem_Icc.mpr ht))
    (compare start.ge (fun s hs => ⟨_, _, work s hs, h s hs, le_rfl⟩) (right_mem_Icc.mpr ht))
  rw [← stop]
  unfold g correction W
  rw [terminal.1, terminal.2.1, terminal.2.2]
  ring

end Orbit

end
end Navier.Shear.Nonlinear.Column.Rival

/-- info: 'Navier.Shear.Nonlinear.Column.Rival.exists_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Rival.exists_orbit

/-- info: 'Navier.Shear.Nonlinear.Column.Rival.Orbit.start' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Rival.Orbit.start

/-- info: 'Navier.Shear.Nonlinear.Column.Rival.Orbit.equations' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Rival.Orbit.equations

/-- info: 'Navier.Shear.Nonlinear.Column.Rival.Orbit.dissipation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Rival.Orbit.dissipation

/-- info: 'Navier.Shear.Nonlinear.Column.Rival.Orbit.omitted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Rival.Orbit.omitted

/-- info: 'Navier.Shear.Nonlinear.Column.Rival.Orbit.path' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Rival.Orbit.path

/-- info: 'Navier.Shear.Nonlinear.Column.Rival.Orbit.endpoints' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Rival.Orbit.endpoints

/-- info: 'Navier.Shear.Nonlinear.Column.Rival.Orbit.score' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Rival.Orbit.score

/-- info: 'Navier.Shear.Nonlinear.Column.Rival.Orbit.coefficients' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Rival.Orbit.coefficients

/-- info: 'Navier.Shear.Nonlinear.Column.Rival.violates' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Rival.violates

/-- info: 'Navier.Shear.Nonlinear.Column.Rival.Orbit.excess_gt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Rival.Orbit.excess_gt

/-- info: 'Navier.Shear.Nonlinear.Column.Rival.Orbit.return_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Rival.Orbit.return_iff

/-- info: 'Navier.Shear.Nonlinear.Column.Rival.Orbit.return_needed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Rival.Orbit.return_needed

/-- info: 'Navier.Shear.Nonlinear.Column.Rival.Orbit.correction_eq_work' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Rival.Orbit.correction_eq_work
