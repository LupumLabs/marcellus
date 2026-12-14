import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.SlabRegularity.Bounds

/-! # Conditioning does not bound the velocity

On the diagonal segment take `G_N = k_N(x₁) I`, `k_N(s) = 1 + 1/(1 + N s)`. For every `N ≥ 0`,
`λ = 1`, `Λ = 2` and `N` is a Lipschitz constant of `G_N` there; take `h = 1`. Every path admissible
on `[0, 1]` along the diagonal from `(0, 0)` to `(1, 1)` has metric length `Φ(1)`,
`Φ(σ) = ∫₀^σ √(2 k_N)`, so by Cauchy and Schwarz its action is at least `Φ(1)²`. The route
`t ↦ (σ*(t), σ*(t))`, with the constant speed clock `σ*(t) = Φ⁻¹(Φ(1) t)`, has energy `Φ(1)²` at
every time, so it is a minimizer. By constant energy every minimizer from `(0, 0)` to `(1, 1)` has
`Φ(σ(t)) = Φ(1) t` for its first coordinate `σ`, and on the diagonal it is the route. For `N ≥ 1`
the route's component rate is `Φ(1)/2` at time `0` and `Φ(1)/√3` when the state reaches `1/N`, at
a time at most `2/(N Φ(1))`. A Lipschitz velocity representative is continuous, so it equals this
rate on `[0, 1]`, and since `Φ(1)² ≥ 2` its Lipschitz constant on `[0, 1]` is at least `N/10`.
-/

open MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.SlabRegularity

open PotentialLower (Coord rate AC Cell)
open Navier.Semantics.MeanOscillation (sqNorm subset_closure_of_ae)

noncomputable section

/-- Lipschitz maps preserve absolute continuity. -/
theorem acOn_comp_lipschitz {Φ : ℝ → ℝ} {K : NNReal} (hΦ : LipschitzWith K Φ) {f : ℝ → ℝ}
    {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => Φ (f t)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := hf (ε / (K + 1)) (by positivity)
  refine ⟨δ, hδ, fun E hE hsum => ?_⟩
  have := H E hE hsum
  calc ∑ i ∈ Finset.range E.1, dist (Φ (f (E.2 i).1)) (Φ (f (E.2 i).2))
      ≤ ∑ i ∈ Finset.range E.1, K * dist (f (E.2 i).1) (f (E.2 i).2) :=
        Finset.sum_le_sum fun i _ => hΦ.dist_le_mul _ _
    _ = K * ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2) := by
        rw [Finset.mul_sum]
    _ ≤ K * (ε / (K + 1)) := by gcongr
    _ < (K + 1) * (ε / (K + 1)) := by gcongr; linarith
    _ = ε := by field_simp

/-! ## The family -/

/-- `k_N(s) = 1 + 1 / (1 + N s)` for `s ≥ 0`, frozen for `s < 0`. -/
def kN (N s : ℝ) : ℝ := 1 + 1 / (1 + N * max s 0)

/-- `G_N(x) = k_N(x₁) I`. On the diagonal `λ = 1`, `Λ = 2` for every `N ≥ 0`, and `N` is a Lipschitz
constant of `G_N` there. -/
def diagMetric (N : ℝ) : SlabMetric := ⟨fun x => kN N x.1, fun _ => 0, fun x => kN N x.1⟩

/-- The diagonal segment from `(0, 0)` to `(1, 1)`. -/
def diagonal : Set Coord := {x | x.1 = x.2 ∧ x.1 ∈ Icc (0 : ℝ) 1}

section Family

variable {N : ℝ}

theorem kN_den (hN : 0 ≤ N) (s : ℝ) : 1 ≤ 1 + N * max s 0 := by
  have := le_max_right s 0
  nlinarith

theorem kN_bounds (hN : 0 ≤ N) (s : ℝ) : 1 ≤ kN N s ∧ kN N s ≤ 2 := by
  have d := kN_den hN s
  have p : 0 < 1 / (1 + N * max s 0) := by positivity
  have q : 1 / (1 + N * max s 0) ≤ 1 := by rw [div_le_one (by linarith)]; exact d
  simp only [kN]
  constructor <;> linarith

theorem kN_continuous (hN : 0 ≤ N) : Continuous (kN N) := by
  refine continuous_const.add (continuous_const.div
    (continuous_const.add (continuous_const.mul (continuous_id.max continuous_const))) fun s => ?_)
  have := kN_den hN s
  linarith

theorem diagMetric_energy (x v : Coord) : (diagMetric N).energy x v = kN N x.1 * sqNorm v := by
  simp only [diagMetric, SlabMetric.energy, SlabMetric.form, sqNorm]
  ring

theorem diagonal_convex : Convex ℝ diagonal := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, hx.1, hy.1]
  · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
    nlinarith [hx.2.1, hy.2.1]
  · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
    nlinarith [hx.2.2, hy.2.2]

/-- **R6, fixed conditioning.** For `N ≥ 0`, on the diagonal `G_N` has `λ = 1`, `Λ = 2`, and `N`
is a valid Lipschitz bound for it there. -/
theorem diagMetric_hypotheses (hN : 0 ≤ N) :
    Elliptic (diagMetric N) diagonal 1 2 ∧ LipschitzMetric (diagMetric N) diagonal N := by
  have kc : Continuous fun x : Coord => kN N x.1 := (kN_continuous hN).comp continuous_fst
  refine ⟨⟨one_pos, fun x _ v => ?_, fun x _ v => ?_, kc.continuousOn, continuousOn_const,
    kc.continuousOn⟩, fun x hx y hy u v => ?_⟩
  · rw [diagMetric_energy]
    have := (kN_bounds hN x.1).1
    nlinarith [sqNorm_nonneg v]
  · rw [diagMetric_energy]
    have := (kN_bounds hN x.1).2
    nlinarith [sqNorm_nonneg v]
  · have e : (diagMetric N).form x u v - (diagMetric N).form y u v =
        (kN N x.1 - kN N y.1) * (u.1 * v.1 + u.2 * v.2) := by
      simp only [diagMetric, SlabMetric.form]
      ring
    rw [e, abs_mul]
    have dx := kN_den hN x.1
    have dy := kN_den hN y.1
    have mx : max x.1 0 = x.1 := max_eq_left hx.2.1
    have my : max y.1 0 = y.1 := max_eq_left hy.2.1
    have kd : |kN N x.1 - kN N y.1| ≤ N * |x.1 - y.1| := by
      have e2 : kN N x.1 - kN N y.1 = N * (y.1 - x.1) / ((1 + N * x.1) * (1 + N * y.1)) := by
        simp only [kN, mx, my]
        rw [mx] at dx
        rw [my] at dy
        field_simp
        ring
      rw [mx] at dx
      rw [my] at dy
      rw [e2, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 + N * x.1) * (1 + N * y.1)),
        abs_mul, abs_of_nonneg hN, abs_sub_comm]
      exact div_le_self (by positivity) (by nlinarith)
    have h1 : |x.1 - y.1| ≤ norm2 (x - y) := by
      refine abs_le_of_sq_le_sq ?_ (norm2_nonneg _)
      rw [norm2_sq]
      simp only [sqNorm, Prod.fst_sub, Prod.snd_sub]
      nlinarith [sq_nonneg (x.2 - y.2)]
    calc |kN N x.1 - kN N y.1| * |u.1 * v.1 + u.2 * v.2|
        ≤ (N * norm2 (x - y)) * (norm2 u * norm2 v) :=
          mul_le_mul (kd.trans (mul_le_mul_of_nonneg_left h1 hN)) (abs_dot_le u v)
            (abs_nonneg _) (by have := norm2_nonneg (x - y); positivity)
      _ = N * norm2 (x - y) * norm2 u * norm2 v := by ring

/-! ## The metric arclength along the diagonal -/

/-- `√(2 k_N)`, the metric speed density along the diagonal. -/
def rootk (N s : ℝ) : ℝ := Real.sqrt (2 * kN N s)

/-- `Φ(σ) = ∫₀^σ √(2 k_N)`. -/
def Phi (N σ : ℝ) : ℝ := ∫ u in (0 : ℝ)..σ, rootk N u

theorem rootk_continuous (hN : 0 ≤ N) : Continuous (rootk N) :=
  (continuous_const.mul (kN_continuous hN)).sqrt

theorem rootk_bounds (hN : 0 ≤ N) (s : ℝ) : Real.sqrt 2 ≤ rootk N s ∧ rootk N s ≤ 2 := by
  obtain ⟨k₁, k₂⟩ := kN_bounds hN s
  constructor
  · exact Real.sqrt_le_sqrt (by linarith)
  · rw [rootk, Real.sqrt_le_left (by norm_num)]
    linarith

theorem rootk_pos (hN : 0 ≤ N) (s : ℝ) : 0 < rootk N s :=
  (Real.sqrt_pos.2 (by norm_num)).trans_le (rootk_bounds hN s).1

theorem Phi_hasDerivAt (hN : 0 ≤ N) (σ : ℝ) : HasDerivAt (Phi N) (rootk N σ) σ :=
  ((rootk_continuous hN).integral_hasStrictDerivAt 0 σ).hasDerivAt

theorem Phi_sub (hN : 0 ≤ N) (x y : ℝ) : Phi N y - Phi N x = ∫ u in x..y, rootk N u := by
  simp only [Phi]
  exact intervalIntegral.integral_interval_sub_left
    ((rootk_continuous hN).intervalIntegrable (μ := volume) _ _)
    ((rootk_continuous hN).intervalIntegrable (μ := volume) _ _)

theorem Phi_grow (hN : 0 ≤ N) {x y : ℝ} (hxy : x ≤ y) :
    Real.sqrt 2 * (y - x) ≤ Phi N y - Phi N x ∧ Phi N y - Phi N x ≤ 2 * (y - x) := by
  rw [Phi_sub hN]
  have ii := (rootk_continuous hN).intervalIntegrable (μ := volume) x y
  constructor
  · have := intervalIntegral.integral_mono_on hxy intervalIntegrable_const ii
      fun u _ => (rootk_bounds hN u).1
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
  · have := intervalIntegral.integral_mono_on hxy ii intervalIntegrable_const
      fun u _ => (rootk_bounds hN u).2
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this

theorem Phi_zero : Phi N 0 = 0 := by simp [Phi]

theorem Phi_strictMono (hN : 0 ≤ N) : StrictMono (Phi N) := fun x y hxy => by
  have := (Phi_grow hN hxy.le).1
  have : 0 < Real.sqrt 2 * (y - x) := mul_pos (Real.sqrt_pos.2 (by norm_num)) (by linarith)
  linarith

theorem Phi_lipschitz (hN : 0 ≤ N) : LipschitzWith 2 (Phi N) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq]
  push_cast
  rcases le_total x y with hxy | hxy
  · obtain ⟨g₁, g₂⟩ := Phi_grow hN hxy
    have := mul_nonneg (Real.sqrt_nonneg 2) (sub_nonneg.2 hxy)
    rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]
    exact g₂
  · obtain ⟨g₁, g₂⟩ := Phi_grow hN hxy
    have := mul_nonneg (Real.sqrt_nonneg 2) (sub_nonneg.2 hxy)
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact g₂

theorem Phi_surjective (hN : 0 ≤ N) : Function.Surjective (Phi N) := by
  intro y
  have c : Continuous (Phi N) := (Phi_lipschitz hN).continuous
  have s2 : 1 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have lo : Phi N (-|y|) ≤ y := by
    have := (Phi_grow hN (by linarith [abs_nonneg y] : -|y| ≤ 0)).1
    rw [Phi_zero] at this
    nlinarith [neg_abs_le y, abs_nonneg y]
  have hi : y ≤ Phi N |y| := by
    have := (Phi_grow hN (abs_nonneg y)).1
    rw [Phi_zero] at this
    nlinarith [le_abs_self y, abs_nonneg y]
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by linarith [abs_nonneg y]) c.continuousOn ⟨lo, hi⟩
  exact ⟨t, ht⟩

/-- The metric length of the diagonal. -/
def lenN (N : ℝ) : ℝ := Phi N 1

theorem lenN_bounds (hN : 0 ≤ N) : Real.sqrt 2 ≤ lenN N ∧ lenN N ≤ 2 := by
  obtain ⟨g₁, g₂⟩ := Phi_grow hN (zero_le_one : (0 : ℝ) ≤ 1)
  simp only [Phi_zero, sub_zero, mul_one] at g₁ g₂
  exact ⟨g₁, g₂⟩

/-- For `N ≥ 0`, every path admissible on `[0, 1]` along the diagonal from `(0, 0)` to `(1, 1)` has
metric length `Φ(1)`. -/
theorem diag_length (hN : 0 ≤ N) {ρ : ℝ → Coord} (hρ : Admissible (diagMetric N) diagonal 0 1 ρ)
    (h0 : ρ 0 = (0, 0)) (h1 : ρ 1 = (1, 1)) :
    length (diagMetric N) ρ 0 1 = lenN N ∧
      ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
        speed (diagMetric N) ρ t = deriv (fun u => Phi N (ρ u).1) t := by
  set σ := fun u => (ρ u).1
  have eqd : ∀ t ∈ Ioo (0 : ℝ) 1, (rate ρ t).2 = (rate ρ t).1 := by
    intro t ht
    have : (fun u => (ρ u).2) =ᶠ[𝓝 t] fun u => (ρ u).1 := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      exact (hρ.mem u (Ioo_subset_Icc_self hu)).1.symm
    exact this.deriv_eq
  have ac := acOn_comp_lipschitz (Phi_lipschitz hN) hρ.ac.first
  have ptw : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      speed (diagMetric N) ρ t = deriv (fun u => Phi N (ρ u).1) t := by
    have fw := (ae_restrict_iff' measurableSet_Ioc).1 hρ.forward
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [fw, hρ.ac.first.ae_differentiableAt, (volume : Measure ℝ).ae_ne 1]
      with t hf hd h1' ht
    have htI : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 h1'⟩
    have dσ := (hd (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self htI)).hasDerivAt
    have chain := (Phi_hasDerivAt hN (σ t)).comp t dσ
    rw [show (fun u => Phi N (ρ u).1) = Phi N ∘ σ from rfl, chain.deriv, speed,
      diagMetric_energy, sqNorm, eqd t htI]
    have pos : 0 ≤ (rate ρ t).1 := (hf ht).1
    rw [show kN N (ρ t).1 * ((rate ρ t).1 ^ 2 + (rate ρ t).1 ^ 2) =
      (2 * kN N (σ t)) * (rate ρ t).1 ^ 2 by simp only [σ]; ring,
      Real.sqrt_mul (by have := (kN_bounds hN (σ t)).1; linarith), Real.sqrt_sq pos]
    rfl
  refine ⟨?_, ptw⟩
  have ftc := ac.integral_deriv_eq_sub
  rw [h0, h1] at ftc
  simp only [Phi_zero, sub_zero] at ftc
  rw [length, intervalIntegral.integral_congr_ae (g := deriv (fun u => Phi N (ρ u).1)), ftc]
  · rfl
  · rw [uIoc_of_le zero_le_one]
    exact (ae_restrict_iff' measurableSet_Ioc).1 ptw

/-! ## The constant metric speed route -/

/-- The inverse of `Φ`. -/
def PhiInv (hN : 0 ≤ N) : ℝ → ℝ :=
  fun y => (StrictMono.orderIsoOfSurjective (Phi N) (Phi_strictMono hN) (Phi_surjective hN)).symm y

theorem Phi_PhiInv (hN : 0 ≤ N) (y : ℝ) : Phi N (PhiInv hN y) = y := by
  have := (StrictMono.orderIsoOfSurjective (Phi N) (Phi_strictMono hN)
    (Phi_surjective hN)).apply_symm_apply y
  rwa [StrictMono.coe_orderIsoOfSurjective] at this

theorem PhiInv_Phi (hN : 0 ≤ N) (x : ℝ) : PhiInv hN (Phi N x) = x := by
  have := (StrictMono.orderIsoOfSurjective (Phi N) (Phi_strictMono hN)
    (Phi_surjective hN)).symm_apply_apply x
  rwa [StrictMono.coe_orderIsoOfSurjective] at this

theorem PhiInv_continuous (hN : 0 ≤ N) : Continuous (PhiInv hN) :=
  (StrictMono.orderIsoOfSurjective (Phi N) (Phi_strictMono hN) (Phi_surjective hN)).symm.continuous

theorem PhiInv_mono (hN : 0 ≤ N) : Monotone (PhiInv hN) :=
  (StrictMono.orderIsoOfSurjective (Phi N) (Phi_strictMono hN) (Phi_surjective hN)).symm.monotone

theorem PhiInv_hasDerivAt (hN : 0 ≤ N) (y : ℝ) :
    HasDerivAt (PhiInv hN) (rootk N (PhiInv hN y))⁻¹ y :=
  HasDerivAt.of_local_left_inverse (PhiInv_continuous hN).continuousAt
    (Phi_hasDerivAt hN _) (rootk_pos hN _).ne' (Eventually.of_forall (Phi_PhiInv hN))

/-- `σ*(t) = Φ⁻¹(Φ(1) t)`, the constant metric speed clock. -/
def clockN (hN : 0 ≤ N) (t : ℝ) : ℝ := PhiInv hN (lenN N * t)

/-- The route `t ↦ (σ*(t), σ*(t))`. -/
def routeN (hN : 0 ≤ N) (t : ℝ) : Coord := (clockN hN t, clockN hN t)

/-- `σ*' = Φ(1) / √(2 k_N(σ*))`. -/
def clockRate (hN : 0 ≤ N) (t : ℝ) : ℝ := lenN N * (rootk N (clockN hN t))⁻¹

theorem clockN_hasDerivAt (hN : 0 ≤ N) (t : ℝ) :
    HasDerivAt (clockN hN) (clockRate hN t) t := by
  have h := (PhiInv_hasDerivAt hN (lenN N * t)).comp t
    ((hasDerivAt_id t).const_mul (lenN N))
  simp only [mul_one] at h
  refine h.congr_deriv ?_
  simp only [clockRate, clockN]
  ring

theorem clockRate_continuous (hN : 0 ≤ N) : Continuous (clockRate hN) :=
  continuous_const.mul (((rootk_continuous hN).comp ((PhiInv_continuous hN).comp
    (continuous_const.mul continuous_id))).inv₀ fun _ => (rootk_pos hN _).ne')

theorem clockN_zero (hN : 0 ≤ N) : clockN hN 0 = 0 := by
  simp only [clockN, mul_zero]
  have := PhiInv_Phi hN 0
  rwa [Phi_zero] at this

theorem clockN_one (hN : 0 ≤ N) : clockN hN 1 = 1 := by
  simp only [clockN, mul_one, lenN]
  exact PhiInv_Phi hN 1

theorem clockN_mem (hN : 0 ≤ N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clockN hN t ∈ Icc (0 : ℝ) 1 := by
  have L0 : 0 ≤ lenN N := (Real.sqrt_nonneg 2).trans (lenN_bounds hN).1
  constructor
  · rw [← clockN_zero hN]
    exact PhiInv_mono hN (mul_le_mul_of_nonneg_left ht.1 L0 |>.trans_eq' (by ring))
  · rw [← clockN_one hN]
    exact PhiInv_mono hN (mul_le_mul_of_nonneg_left ht.2 L0)

theorem rate_routeN (hN : 0 ≤ N) (t : ℝ) :
    rate (routeN hN) t = (clockRate hN t, clockRate hN t) := by
  simp only [rate, routeN]
  rw [(clockN_hasDerivAt hN t).deriv]

theorem routeN_energy (hN : 0 ≤ N) (t : ℝ) :
    (diagMetric N).energy (routeN hN t) (rate (routeN hN) t) = lenN N ^ 2 := by
  rw [rate_routeN, diagMetric_energy]
  simp only [routeN, sqNorm, clockRate]
  have r2 : rootk N (clockN hN t) ^ 2 = 2 * kN N (clockN hN t) :=
    Real.sq_sqrt (by have := (kN_bounds hN (clockN hN t)).1; linarith)
  have rp := rootk_pos hN (clockN hN t)
  field_simp
  rw [r2]
  ring

theorem routeN_admissible (hN : 0 ≤ N) : Admissible (diagMetric N) diagonal 0 1 (routeN hN) := by
  obtain ⟨K₁, h₁⟩ := CornerDominance.lipschitz_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => clockN_hasDerivAt hN t) (clockRate_continuous hN).continuousOn
  have mem : ∀ t ∈ Icc (0 : ℝ) 1, routeN hN t ∈ diagonal := fun t ht =>
    ⟨rfl, clockN_mem hN ht⟩
  refine ⟨ActiveControls.Lipschitz.ac ⟨K₁, h₁, h₁⟩ zero_le_one, mem, ae_of_all _ fun t => ?_, ?_,
    zero_le_one⟩
  · rw [rate_routeN]
    have := (Real.sqrt_nonneg 2).trans (lenN_bounds hN).1
    have := (inv_pos.2 (rootk_pos hN (clockN hN t))).le
    exact ⟨by simp only [clockRate]; positivity, by simp only [clockRate]; positivity⟩
  · simp only [routeN_energy]
    exact integrableOn_const (by simp [Real.volume_Ioc])

theorem routeN_action (hN : 0 ≤ N) : (diagMetric N).action (routeN hN) 0 1 = lenN N ^ 2 := by
  simp only [SlabMetric.action, routeN_energy, intervalIntegral.integral_const, sub_zero, one_smul]

/-- For `N ≥ 0`, `routeN` is a slab minimizer on `[0, 1]`, and every slab minimizer on `[0, 1]` from
`(0, 0)` to `(1, 1)` equals it there. -/
theorem routeN_unique (hN : 0 ≤ N) :
    Minimizer (diagMetric N) diagonal 0 1 (routeN hN) ∧
      ∀ r, Minimizer (diagMetric N) diagonal 0 1 r → r 0 = (0, 0) → r 1 = (1, 1) →
        ∀ t ∈ Icc (0 : ℝ) 1, r t = routeN hN t := by
  have r0 : routeN hN 0 = (0, 0) := by simp [routeN, clockN_zero]
  have r1 : routeN hN 1 = (1, 1) := by simp [routeN, clockN_one]
  have lower : ∀ ρ, Admissible (diagMetric N) diagonal 0 1 ρ → ρ 0 = (0, 0) → ρ 1 = (1, 1) →
      lenN N ^ 2 ≤ (diagMetric N).action ρ 0 1 := by
    intro ρ hρ h0 h1
    have := length_sq_le (diagMetric_hypotheses hN).1 zero_le_one hρ
    rw [(diag_length hN hρ h0 h1).1] at this
    linarith
  have hmin : Minimizer (diagMetric N) diagonal 0 1 (routeN hN) :=
    ⟨routeN_admissible hN, fun ρ hρ h0 h1 => by
      rw [routeN_action]
      exact lower ρ hρ (h0.trans r0) (h1.trans r1)⟩
  refine ⟨hmin, fun r hr h0 h1 t ht => ?_⟩
  have adm := hr.admissible
  have act : (diagMetric N).action r 0 1 = lenN N ^ 2 := le_antisymm
    ((hr.minimal _ (routeN_admissible hN) (r0.trans h0.symm) (r1.trans h1.symm)).trans
      (routeN_action hN).le) (lower r adm h0 h1)
  obtain ⟨len, ptw⟩ := diag_length hN adm h0 h1
  obtain ⟨-, ae⟩ := hr.constant_energy zero_lt_one (diagMetric_hypotheses hN).1
  rw [len] at ae
  -- `d/dt Φ(σ) = Φ(1)` almost everywhere, so `Φ(σ(t)) = Φ(1) t`.
  have L0 : 0 ≤ lenN N := (Real.sqrt_nonneg 2).trans (lenN_bounds hN).1
  have dΦ : ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) 1), deriv (fun u => Phi N (r u).1) u = lenN N := by
    have mem := (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all volume
      fun u (hu : u ∈ Ioc (0 : ℝ) 1) => adm.mem u (Ioc_subset_Icc_self hu))
    filter_upwards [ptw, ae, mem] with u hp he hm
    rw [← hp, speed, he, sub_zero, one_pow, div_one, Real.sqrt_sq L0]
  have ac := acOn_comp_lipschitz (Phi_lipschitz hN) adm.ac.first
  have sub : uIcc 0 t ⊆ uIcc 0 1 := by
    rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl ht.2
  have ftc := (ac.mono sub).integral_deriv_eq_sub
  have val : ∫ u in (0 : ℝ)..t, deriv (fun u => Phi N (r u).1) u = lenN N * t := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => lenN N), intervalIntegral.integral_const,
      smul_eq_mul, sub_zero, mul_comm]
    rw [uIoc_of_le ht.1]
    have := (ae_restrict_iff' measurableSet_Ioc).1 dΦ
    filter_upwards [this] with u hu hut
    exact hu ⟨hut.1, hut.2.trans ht.2⟩
  rw [val, h0] at ftc
  simp only [Phi_zero, sub_zero] at ftc
  have σt : (r t).1 = clockN hN t := by
    rw [clockN, ftc, PhiInv_Phi]
  have diag := (adm.mem t ht).1
  exact Prod.ext σt (diag ▸ σt)

/-- **R6, the bound needs `L_G`.** For `N ≥ 1` every slab minimizer of `G_N` on the diagonal from
`(0, 0)` to `(1, 1)` on `[0, 1]` (unique by `routeN_unique`) has no velocity representative
Lipschitz on `[0, 1]` with constant below `N / 10`, while `λ = 1`, `Λ = 2`, `h = 1` stay fixed. -/
theorem diag_lipschitz_lower (hN : 1 ≤ N) (r : ℝ → Coord)
    (hr : Minimizer (diagMetric N) diagonal 0 1 r) (h0 : r 0 = (0, 0)) (h1 : r 1 = (1, 1))
    {M : ℝ} (hM : 0 ≤ M) (v : ℝ → Coord)
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, sqNorm (v s - v t) ≤ M ^ 2 * (s - t) ^ 2)
    (hrv : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), rate r t = v t) : N / 10 ≤ M := by
  have hN0 : 0 ≤ N := by linarith
  have req := (routeN_unique hN0).2 r hr h0 h1
  -- `v` is the explicit rate of the route on `[0, 1]`.
  have vcont : ContinuousOn v (Icc 0 1) := by
    have c₁ : ContinuousOn (fun t => (v t).1) (Icc 0 1) := by
      refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal M)
        fun s hs t ht => ?_).continuousOn
      have := hv s hs t ht
      simp only [sqNorm, Prod.fst_sub, Prod.snd_sub] at this
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hM]
      refine abs_le_of_sq_le_sq ?_ (mul_nonneg hM (abs_nonneg _))
      rw [mul_pow, sq_abs]
      nlinarith [sq_nonneg ((v s).2 - (v t).2)]
    have c₂ : ContinuousOn (fun t => (v t).2) (Icc 0 1) := by
      refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal M)
        fun s hs t ht => ?_).continuousOn
      have := hv s hs t ht
      simp only [sqNorm, Prod.fst_sub, Prod.snd_sub] at this
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hM]
      refine abs_le_of_sq_le_sq ?_ (mul_nonneg hM (abs_nonneg _))
      rw [mul_pow, sq_abs]
      nlinarith [sq_nonneg ((v s).1 - (v t).1)]
    exact c₁.prodMk c₂
  set w : ℝ → Coord := fun t => (clockRate hN0 t, clockRate hN0 t)
  have wcont : Continuous w := (clockRate_continuous hN0).prodMk (clockRate_continuous hN0)
  have rateEq : ∀ t ∈ Ioo (0 : ℝ) 1, rate r t = w t := by
    intro t ht
    have : r =ᶠ[𝓝 t] routeN hN0 := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      exact req u (Ioo_subset_Icc_self hu)
    have e₁ : (fun u => (r u).1) =ᶠ[𝓝 t] fun u => (routeN hN0 u).1 :=
      this.mono fun _ h => congrArg Prod.fst h
    have e₂ : (fun u => (r u).2) =ᶠ[𝓝 t] fun u => (routeN hN0 u).2 :=
      this.mono fun _ h => congrArg Prod.snd h
    simp only [rate, e₁.deriv_eq, e₂.deriv_eq]
    exact rate_routeN hN0 t
  have vw : ∀ t ∈ Icc (0 : ℝ) 1, v t = w t := by
    intro t ht
    set D := {t | t ∈ Icc (0 : ℝ) 1 ∧ v t = w t}
    have hD : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), t ∈ D := by
      rw [ae_restrict_iff' measurableSet_Icc] at hrv ⊢
      filter_upwards [hrv, (volume : Measure ℝ).ae_ne 0, (volume : Measure ℝ).ae_ne 1]
        with u hu h0' h1' hI
      exact ⟨hI, (hu hI).symm.trans (rateEq u ⟨lt_of_le_of_ne hI.1 (Ne.symm h0'),
        lt_of_le_of_ne hI.2 h1'⟩)⟩
    have hcl := subset_closure_of_ae zero_lt_one hD ht
    have cw : ContinuousWithinAt (fun u => v u - w u) D t :=
      ((vcont t ht).sub wcont.continuousAt.continuousWithinAt).mono fun u hu => hu.1
    have := cw.mem_closure_image hcl
    have sub : (fun u => v u - w u) '' D ⊆ {0} := by
      rintro _ ⟨u, hu, rfl⟩
      simp only [mem_singleton_iff, hu.2, sub_self]
    have := closure_mono sub this
    rw [closure_singleton, mem_singleton_iff, sub_eq_zero] at this
    exact this
  -- Two times: `σ* = 0` and `σ* = 1/N`.
  set L := lenN N
  obtain ⟨Lg, Ll⟩ := lenN_bounds hN0
  have s2 : 1.414 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have Lpos : 0 < L := by linarith
  set t₁ := Phi N (1 / N) / L
  have hN' : 0 < N := by linarith
  have p1 : 0 < Phi N (1 / N) := by
    have := (Phi_grow hN0 (by positivity : (0 : ℝ) ≤ 1 / N)).1
    rw [Phi_zero, sub_zero] at this
    have : 0 < Real.sqrt 2 * (1 / N) := by positivity
    linarith
  have p2 : Phi N (1 / N) ≤ 2 / N := by
    have := (Phi_grow hN0 (by positivity : (0 : ℝ) ≤ 1 / N)).2
    rw [Phi_zero, sub_zero, sub_zero, mul_one_div] at this
    exact this
  have t₁pos : 0 < t₁ := div_pos p1 Lpos
  have t₁le : t₁ ≤ 1 := by
    rw [div_le_one Lpos]
    exact (Phi_strictMono hN0).monotone (by rw [div_le_one hN']; exact hN)
  have c0 : clockN hN0 0 = 0 := clockN_zero hN0
  have c1 : clockN hN0 t₁ = 1 / N := by
    simp only [clockN, t₁, L]
    rw [mul_div_cancel₀ _ Lpos.ne', PhiInv_Phi]
  have k0 : rootk N 0 = 2 := by
    simp only [rootk, kN, max_self, mul_zero, add_zero, div_one]
    rw [show (2 : ℝ) * (1 + 1) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have k1 : rootk N (1 / N) = Real.sqrt 3 := by
    simp only [rootk, kN, max_eq_left (by positivity : (0 : ℝ) ≤ 1 / N),
      mul_one_div_cancel hN'.ne']
    norm_num
  have w0 : clockRate hN0 0 = L / 2 := by
    simp only [clockRate, c0, k0, L]
    ring
  have w1 : clockRate hN0 t₁ = L / Real.sqrt 3 := by
    simp only [clockRate, c1, k1, L]
    ring
  have bound := hv t₁ ⟨t₁pos.le, t₁le⟩ 0 ⟨le_rfl, zero_le_one⟩
  rw [vw t₁ ⟨t₁pos.le, t₁le⟩, vw 0 ⟨le_rfl, zero_le_one⟩] at bound
  simp only [w, sqNorm, Prod.fst_sub, Prod.snd_sub, w0, w1, sub_zero] at bound
  -- `2 (L/√3 - L/2)² ≤ M² t₁²`.
  have s3 : Real.sqrt 3 < 1.7321 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have s3p : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have gap : 0.0773 * L ≤ L / Real.sqrt 3 - L / 2 := by
    have : 0.5773 ≤ 1 / Real.sqrt 3 := by
      rw [le_div_iff₀ s3p]
      nlinarith
    have : L / Real.sqrt 3 = L * (1 / Real.sqrt 3) := by ring
    nlinarith
  have key : (1.414 * (0.0773 * L)) ^ 2 ≤ (M * t₁) ^ 2 := by
    have g0 : 0 ≤ 0.0773 * L := by positivity
    calc (1.414 * (0.0773 * L)) ^ 2 ≤ 2 * (0.0773 * L) ^ 2 := by nlinarith
      _ ≤ 2 * (L / Real.sqrt 3 - L / 2) ^ 2 := by gcongr
      _ = (L / Real.sqrt 3 - L / 2) ^ 2 + (L / Real.sqrt 3 - L / 2) ^ 2 := by ring
      _ ≤ M ^ 2 * t₁ ^ 2 := bound
      _ = (M * t₁) ^ 2 := by ring
  have key' : 1.414 * (0.0773 * L) ≤ M * t₁ :=
    abs_le_of_sq_le_sq key (by positivity) |>.trans' (le_abs_self _)
  have t₁b : t₁ ≤ 2 / (N * L) := by
    simp only [t₁]
    rw [div_le_div_iff₀ Lpos (by positivity)]
    calc Phi N (1 / N) * (N * L) ≤ 2 / N * (N * L) := by gcongr
      _ = 2 * L := by field_simp
  have : 1.414 * (0.0773 * L) ≤ M * (2 / (N * L)) :=
    key'.trans (mul_le_mul_of_nonneg_left t₁b hM)
  rw [show M * (2 / (N * L)) = 2 * M / (N * L) by ring, le_div_iff₀ (by positivity)] at this
  have L2 : 2 ≤ L ^ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith
  nlinarith

/-- **R6, refutation.** No bound on the Lipschitz constant of the velocity of slab minimizers in
terms of `λ`, `Λ` and `h` alone: in the family `G_N` with `λ = 1`, `Λ = 2`, `h = 1` and `K` the
diagonal segment, no `M` is, for every `N ≥ 1`, a Lipschitz constant on `[0, 1]` of a velocity
representative of every slab minimizer from `(0, 0)` to `(1, 1)`. Minimizers exist by
`routeN_unique`, and by `diag_lipschitz_lower` every Lipschitz constant `M ≥ 0` on `[0, 1]` of a
velocity representative of a slab minimizer of `G_N` from `(0, 0)` to `(1, 1)`, `N ≥ 1`, satisfies
`N / 10 ≤ M`. -/
theorem conditioning_does_not_bound :
    ¬ ∃ M : ℝ, ∀ N : ℝ, 1 ≤ N → ∀ r, Minimizer (diagMetric N) diagonal 0 1 r →
      r 0 = (0, 0) → r 1 = (1, 1) → ∃ v : ℝ → Coord,
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, sqNorm (v s - v t) ≤ M ^ 2 * (s - t) ^ 2) ∧
        ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), rate r t = v t := by
  rintro ⟨M, hM⟩
  set N := 10 * |M| + 10
  have hN : 1 ≤ N := by have := abs_nonneg M; linarith
  have hN0 : 0 ≤ N := by linarith
  obtain ⟨hmin, -⟩ := routeN_unique hN0
  obtain ⟨v, hv, hrv⟩ := hM N hN (routeN hN0) hmin (by simp [routeN, clockN_zero])
    (by simp [routeN, clockN_one])
  have := diag_lipschitz_lower hN (routeN hN0) hmin (by simp [routeN, clockN_zero])
    (by simp [routeN, clockN_one]) (abs_nonneg M) v
    (fun s hs t ht => by rw [sq_abs]; exact hv s hs t ht) hrv
  simp only [N] at this
  linarith

end Family

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.SlabRegularity
