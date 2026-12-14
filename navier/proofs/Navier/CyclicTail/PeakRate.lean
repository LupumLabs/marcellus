import Navier.CyclicTail.PeakHorizon
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# How the transient peak moves with the requested decay rate

A norming functional on operators detects the rate at any positive winning
time. This does not require a maximizing input in the lattice.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

open Filter Topology
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

def rateScore (r t : ℝ) : ℝ := (r - 1 / 20) * t + Real.log ‖weightedFlow t‖

def RatePeakTime (r t : ℝ) : Prop :=
  0 ≤ t ∧ ∀ s : ℝ, 0 ≤ s → rateScore r s ≤ rateScore r t

/-- Use with attainment or a finite upper bound. -/
def logRatePeak (r : ℝ) : ℝ := sSup (rateScore r '' Set.Ici 0)

local instance : Nontrivial Lattice := by
  obtain ⟨v, hv⟩ := exists_ne (0 : Vec)
  refine ⟨lp.single 2 (0 : Wave) v, 0, fun h => hv ?_⟩
  simpa using congrArg (fun x : Lattice => x 0) h

private theorem flow_diff : Differentiable ℝ weightedFlow := fun t =>
  ((((hasDerivAt_id' t).div_const 20).exp).smul
    (hasDerivAt_exp_smul_const' (-atAmplitude 20) t)).differentiableAt

private theorem score_cont : Continuous (fun p : ℝ × ℝ => rateScore p.1 p.2) :=
  ((continuous_fst.sub continuous_const).mul continuous_snd).add
    ((flow_diff.continuous.norm.comp continuous_snd).log fun p => (weightedFlow_pos p.2).ne')

variable {r q t u : ℝ}

theorem RatePeakTime.value (h : RatePeakTime r t) : logRatePeak r = rateScore r t := by
  apply IsGreatest.csSup_eq
  exact ⟨⟨t, h.1, rfl⟩, by rintro _ ⟨s, hs, rfl⟩; exact h.2 s hs⟩

theorem RatePeakTime.support (ht : RatePeakTime r t) (hu : RatePeakTime q u) :
    logRatePeak r + (q - r) * t ≤ logRatePeak q := by
  rw [ht.value, hu.value]
  have h := hu.2 t ht.1
  unfold rateScore at *
  linarith

theorem RatePeakTime.mono (ht : RatePeakTime r t) (hu : RatePeakTime q u)
    (lt : r < q) : t ≤ u := by
  by_contra! h
  linarith only [ht.support hu, hu.support ht, mul_pos (sub_pos.mpr lt) (sub_pos.mpr h)]

/-- Different rates cannot share a positive winning time. -/
theorem RatePeakTime.rate_eq (ht : RatePeakTime r t) (hu : RatePeakTime q t)
    (pos : 0 < t) : r = q := by
  obtain ⟨g, hg, eq⟩ := exists_dual_vector ℝ (weightedFlow t) (weightedFlow_pos t).ne'
  change g (weightedFlow t) = ‖weightedFlow t‖ at eq
  let f (s : ℝ) := g (weightedFlow s)
  have fp : 0 < f t := by unfold f; rw [eq]; exact weightedFlow_pos t
  have df : DifferentiableAt ℝ f t := g.differentiableAt.comp t (flow_diff t)
  have critical {p : ℝ} (hp : RatePeakTime p t) :
      (p - 1 / 20) * 1 + deriv f t / f t = 0 := by
    have localMax : IsLocalMax (fun s => (p - 1 / 20) * s + Real.log (f s)) t := by
      filter_upwards [lt_mem_nhds pos, df.continuousAt.eventually (lt_mem_nhds fp)]
        with s hs hfs
      have bound : f s ≤ ‖weightedFlow s‖ := by
        refine (le_abs_self _).trans ?_
        simpa only [hg, one_mul, Real.norm_eq_abs] using g.le_opNorm (weightedFlow s)
      have val : f t = ‖weightedFlow t‖ := eq
      change _ ≤ (p - 1 / 20) * t + Real.log (f t)
      rw [val]
      exact (add_le_add_right (Real.log_le_log hfs bound) _).trans (hp.2 s hs.le)
    exact localMax.hasDerivAt_eq_zero (((hasDerivAt_id' t).const_mul _).add
      (df.hasDerivAt.log fp.ne'))
  linarith only [critical ht, critical hu]

theorem RatePeakTime.strictMono (ht : RatePeakTime r t) (hu : RatePeakTime q u)
    (lt : r < q) (pos : 0 < t) : t < u := by
  refine (ht.mono hu lt).lt_of_ne ?_
  rintro rfl
  exact lt.ne (ht.rate_eq hu pos)

/-- No contraction hypothesis is needed for countability. -/
theorem countable_rate_ties :
    {r : ℝ | ∃ t u, RatePeakTime r t ∧ RatePeakTime r u ∧ t < u}.Countable := by
  let gap (r : ℝ) := {x : ℝ | ∃ t u, RatePeakTime r t ∧ RatePeakTime r u ∧ t < x ∧ x < u}
  refine Set.PairwiseDisjoint.countable_of_isOpen (s := gap) ?_ ?_ ?_
  · intro r _ q _ ne
    apply Set.disjoint_left.mpr
    rintro x ⟨t, u, ht, hu, tx, xu⟩ ⟨v, w, hv, hw, vx, xw⟩
    rcases ne.lt_or_gt with lt | gt
    · exact (vx.trans xu).not_ge (hu.mono hv lt)
    · exact (tx.trans xw).not_ge (hw.mono ht gt)
  · intro r _
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨t, u, ht, hu, tx, xu⟩
    exact Filter.mem_of_superset (Ioo_mem_nhds tx xu)
      fun y hy => ⟨t, u, ht, hu, hy.1, hy.2⟩
  · rintro r ⟨t, u, ht, hu, lt⟩
    obtain ⟨x, tx, xu⟩ := exists_between lt
    exact ⟨x, t, u, ht, hu, tx, xu⟩

/-- At rates below one the endpoint envelope is the full amplitude peak. -/
theorem RatePeakTime.family (ht : RatePeakTime r t) (hr : r ≤ 1) :
    Real.exp (logRatePeak r) =
      sSup {v : ℝ | ∃ s a : ℝ, 0 ≤ s ∧ |a| ≤ 20 ∧
        ‖Real.exp (r * s) • NormedSpace.exp (s • (-atAmplitude a))‖ = v} := by
  rw [ht.value]
  symm
  apply IsGreatest.csSup_eq
  have changeRate (s a : ℝ) :
      ‖Real.exp (r * s) • NormedSpace.exp (s • (-atAmplitude a))‖ =
        Real.exp ((r - 1) * (s - s * |a| / 20)) * Real.exp (rateScore r (s * |a| / 20)) := by
    rw [show r * s = (r - 1 / 20) * s + s / 20 by ring, Real.exp_add,
      ← smul_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, family_norm,
      rateScore, Real.exp_add, Real.exp_log (weightedFlow_pos _), ← mul_assoc, ← mul_assoc,
      ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  constructor
  · refine ⟨t, 20, ht.1, by norm_num, ?_⟩
    rw [changeRate, abs_of_pos (by norm_num : (0 : ℝ) < 20), show t * 20 / 20 = t by ring]
    simp
  · rintro _ ⟨s, a, hs, ha, rfl⟩
    rw [changeRate]
    refine (mul_le_of_le_one_left (Real.exp_pos _).le (Real.exp_le_one_iff.mpr ?_)).trans
      (Real.exp_le_exp.mpr (ht.2 _ (by positivity)))
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr)
      (by linarith only [mul_le_mul_of_nonneg_left ha hs])

theorem RatePeakTime.twentieth (ht : RatePeakTime (1 / 20) t) :
    Real.exp (logRatePeak (1 / 20)) = peak := by
  simpa only [peak, one_div, inv_mul_eq_div] using ht.family (by norm_num)

private theorem score_subadd (r s t : ℝ) :
    rateScore r (s + t) ≤ rateScore r s + rateScore r t := by
  have h := Real.log_le_log (weightedFlow_pos (s + t)) (weightedFlow_submul s t)
  rw [Real.log_mul (weightedFlow_pos s).ne' (weightedFlow_pos t).ne'] at h
  unfold rateScore
  linarith

variable {T : ℝ}

/-- A single contractive observation suffices at any requested rate. -/
theorem ratePeakTime_exists (pos : 0 < T) (term : rateScore r T < 0) :
    ∃ t ∈ Set.Icc (0 : ℝ) T, RatePeakTime r t := by
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr pos.le) (f := rateScore r)
    (score_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
  refine ⟨t, ht, ht.1, ?_⟩
  intro s hs
  obtain ⟨n, hn⟩ := exists_nat_gt (s / T)
  rw [div_lt_iff₀ pos] at hn
  induction n generalizing s with
  | zero => simp only [Nat.cast_zero, zero_mul] at hn; exact (hn.not_ge hs).elim
  | succ n ih =>
    by_cases small : s ≤ T
    · exact hmax ⟨hs, small⟩
    have rest := ih (s - T) (by linarith) (by push_cast at hn; linarith)
    have step := score_subadd r T (s - T)
    rw [add_sub_cancel] at step
    linarith

theorem rate_terminal (node : ‖weightedFlow (7 / 10)‖ ≤ 993 / 1000) (hr : r < 3 / 50) :
    rateScore r (7 / 10) < 0 := by
  unfold rateScore
  linarith only [hr, node, Real.log_le_sub_one_of_pos (weightedFlow_pos (7 / 10))]

private theorem terminal_near (term : rateScore r T < 0) :
    ∀ᶠ q in 𝓝 r, rateScore q T < 0 :=
  (score_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually_lt
    continuousAt_const term

private theorem RatePeakTime.before (ht : RatePeakTime r t) (term : rateScore r T < 0) :
    t < T := by
  by_contra! le
  have step := score_subadd r T (t - T)
  rw [add_sub_cancel] at step
  linarith only [term, step, ht.2 _ (sub_nonneg.mpr le)]

theorem ratePeakTimes_compact (term : rateScore r T < 0) :
    IsCompact {t | RatePeakTime r t} := by
  have e : {t | RatePeakTime r t} =
      Set.Icc (0 : ℝ) T ∩ {t | ∀ s : ℝ, 0 ≤ s → rateScore r s ≤ rateScore r t} := by
    ext t
    exact ⟨fun h => ⟨⟨h.1, (RatePeakTime.before h term).le⟩, h.2⟩,
      fun h => ⟨h.1.1, h.2⟩⟩
  rw [e]
  apply isCompact_Icc.inter_right
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_le continuous_const
    (score_cont.comp (continuous_const.prodMk continuous_id))

/-- Every open enclosure of all winners persists under rate perturbation. -/
theorem ratePeakTimes_near (pos : 0 < T) (term : rateScore r T < 0)
    {U : Set ℝ} (ho : IsOpen U) (cover : ∀ t, RatePeakTime r t → t ∈ U) :
    ∀ᶠ q in 𝓝 r, ∀ u, RatePeakTime q u → u ∈ U := by
  obtain ⟨t, _, ht⟩ := ratePeakTime_exists pos term
  have localize : ∀ᶠ q in 𝓝 r, ∀ y ∈ Set.Icc (0 : ℝ) T,
      rateScore q y < rateScore q t ∨ y ∈ U := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y hy
    rcases (ht.2 y hy.1).lt_or_eq with lt | eq
    · have cont : Continuous (fun z : ℝ × ℝ => rateScore z.1 t) :=
        score_cont.comp (continuous_fst.prodMk continuous_const)
      exact (score_cont.continuousAt.eventually_lt cont.continuousAt lt).mono
        fun _ h => Or.inl h
    · have mem : y ∈ U := cover y ⟨hy.1, fun s hs => (ht.2 s hs).trans_eq eq.symm⟩
      exact (continuous_snd.continuousAt.eventually (ho.eventually_mem mem)).mono
        fun _ h => Or.inr h
  filter_upwards [terminal_near term, localize] with q hq loc
  intro u hu
  exact (loc u ⟨hu.1, (hu.before hq).le⟩).resolve_left (hu.2 t ht.1).not_gt

private theorem RatePeakTime.secant (ht : RatePeakTime r t) (hu : RatePeakTime q u)
    (lt : r < q) : slope logRatePeak r q ∈ Set.Icc t u := by
  rw [slope_def_field]
  constructor
  · apply (le_div_iff₀ (sub_pos.mpr lt)).mpr
    linarith only [ht.support hu]
  · apply (div_le_iff₀ (sub_pos.mpr lt)).mpr
    linarith only [hu.support ht]

/-- Earliest and latest winning times are the two one-sided derivatives. -/
theorem ratePeak_derivatives (pos : 0 < T) (term : rateScore r T < 0) :
    ∃ a b, IsLeast {t | RatePeakTime r t} a ∧ IsGreatest {t | RatePeakTime r t} b ∧
      HasDerivWithinAt logRatePeak a (Set.Iio r) r ∧
      HasDerivWithinAt logRatePeak b (Set.Ioi r) r := by
  obtain ⟨t, _, ht⟩ := ratePeakTime_exists pos term
  have ne : {t | RatePeakTime r t}.Nonempty := ⟨t, ht⟩
  obtain ⟨a, ha⟩ := (ratePeakTimes_compact term).exists_isLeast ne
  obtain ⟨b, hb⟩ := (ratePeakTimes_compact term).exists_isGreatest ne
  have left : RatePeakTime r a := ha.1
  have right : RatePeakTime r b := hb.1
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · rw [hasDerivWithinAt_iff_tendsto_slope' (by simp), Metric.tendsto_nhds]
    intro ε hε
    have loc := ratePeakTimes_near pos term (isOpen_Ioi (a := a - ε))
      fun u hu => (sub_lt_self a hε).trans_le (ha.2 hu)
    filter_upwards [self_mem_nhdsWithin, (terminal_near term).filter_mono nhdsWithin_le_nhds,
      loc.filter_mono nhdsWithin_le_nhds] with q hq hterm hloc
    obtain ⟨u, _, hu⟩ := ratePeakTime_exists pos hterm
    have bounds := hu.secant left hq
    rw [slope_comm, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr bounds.2)]
    linarith only [bounds.1, show a - ε < u from hloc u hu]
  · rw [hasDerivWithinAt_iff_tendsto_slope' (by simp), Metric.tendsto_nhds]
    intro ε hε
    have loc := ratePeakTimes_near pos term (isOpen_Iio (a := b + ε))
      fun u hu => (hb.2 hu).trans_lt (lt_add_of_pos_right b hε)
    filter_upwards [self_mem_nhdsWithin, (terminal_near term).filter_mono nhdsWithin_le_nhds,
      loc.filter_mono nhdsWithin_le_nhds] with q hq hterm hloc
    obtain ⟨u, _, hu⟩ := ratePeakTime_exists pos hterm
    have bounds := right.secant hu hq
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr bounds.1)]
    linarith only [bounds.2, show u < b + ε from hloc u hu]

theorem ratePeak_differentiable_iff (pos : 0 < T) (term : rateScore r T < 0) :
    DifferentiableAt ℝ logRatePeak r ↔ ∃! t, RatePeakTime r t := by
  obtain ⟨a, b, ha, hb, left, right⟩ := ratePeak_derivatives pos term
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at left right
  constructor
  · intro diff
    have d := hasDerivAt_iff_tendsto_slope_left_right.mp diff.hasDerivAt
    have eq : a = b := (tendsto_nhds_unique left d.1).trans (tendsto_nhds_unique d.2 right)
    exact ⟨a, ha.1, fun t ht => le_antisymm ((hb.2 ht).trans_eq eq.symm) (ha.2 ht)⟩
  · rintro ⟨t, _, uniq⟩
    rw [uniq a ha.1] at left
    rw [uniq b hb.1] at right
    exact (hasDerivAt_iff_tendsto_slope_left_right.mpr ⟨left, right⟩).differentiableAt

theorem countable_rate_corners :
    {r | (∃ T : ℝ, 0 < T ∧ rateScore r T < 0) ∧
      ¬ DifferentiableAt ℝ logRatePeak r}.Countable := by
  apply countable_rate_ties.mono
  rintro r ⟨⟨T, pos, term⟩, corner⟩
  obtain ⟨a, b, ha, hb, _, _⟩ := ratePeak_derivatives pos term
  refine ⟨a, b, ha.1, hb.1, (ha.2 hb.1).lt_of_ne ?_⟩
  intro eq
  exact corner ((ratePeak_differentiable_iff pos term).mpr
    ⟨a, ha.1, fun u hu => le_antisymm ((hb.2 hu).trans_eq eq.symm) (ha.2 hu)⟩)

private theorem score_zero (r : ℝ) : rateScore r 0 = 0 := by
  simp [rateScore, weightedFlow]

/-- Strict ordering fails at time zero, even on the actual lattice. -/
theorem ratePeak_zero (hr : r ≤ -(3849 / 100000)) :
    RatePeakTime r 0 ∧ logRatePeak r = 0 := by
  have wins : RatePeakTime r 0 := by
    refine ⟨le_rfl, ?_⟩
    intro s hs
    have growth : ‖weightedFlow s‖ ≤ Real.exp (8849 / 100000 * s) := by
      rw [weightedFlow, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, exposureFlow_const]
      refine (mul_le_mul_of_nonneg_left (exposure_floor _ _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, abs_of_nonneg (by positivity : 0 ≤ s * 20)]
      exact Real.exp_le_exp.mpr (by linarith)
    have bound := Real.log_le_log (weightedFlow_pos _) growth
    rw [Real.log_exp] at bound
    rw [score_zero, rateScore]
    linarith only [bound, mul_le_mul_of_nonneg_right hr hs]
  exact ⟨wins, wins.value.trans (score_zero r)⟩

private def scaledFlow (r t : ℝ) : Lattice →L[ℝ] Lattice :=
  Real.exp (r * t) • NormedSpace.exp (t • (-atAmplitude 20))

private theorem exp_score (r t : ℝ) : Real.exp (rateScore r t) = ‖scaledFlow r t‖ := by
  rw [rateScore, Real.exp_add, Real.exp_log (weightedFlow_pos _), weightedFlow, scaledFlow,
    norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
  ring_nf

private theorem scaled_energy (r : ℝ) (x : Lattice) (s : ℝ) :
    HasDerivAt (fun t => ‖scaledFlow r t x‖ ^ 2)
      (2 * (r * ‖scaledFlow r s x‖ ^ 2 -
        ⟪atAmplitude 20 (scaledFlow r s x), scaledFlow r s x⟫_ℝ)) s := by
  have h : HasDerivAt (fun t => scaledFlow r t x)
      (r • scaledFlow r s x - atAmplitude 20 (scaledFlow r s x)) s := by
    have d := ((hasDerivAt_id' s).const_mul r).exp
    refine (d.smul ((hasDerivAt_exp_smul_const' (-atAmplitude 20) s).clm_apply
      (hasDerivAt_const s x))).congr_deriv ?_
    simp only [scaledFlow, mul_apply_eq_comp, neg_apply,
      smul_apply, map_smul, map_zero, add_zero, mul_one]
    module
  refine h.norm_sq.congr_deriv ?_
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm]

/-- The exact transition out of the zero-time plateau is a quadratic form test. -/
theorem ratePeak_zero_iff : RatePeakTime r 0 ↔
    ∀ x : Lattice, r * ‖x‖ ^ 2 ≤ ⟪atAmplitude 20 x, x⟫_ℝ := by
  have init (x : Lattice) : scaledFlow r 0 x = x := by simp [scaledFlow]
  constructor
  · intro win x
    have lim := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp
      (scaled_energy r x 0).hasDerivWithinAt
    have sign := le_of_tendsto lim (b := 0) (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have h := Real.exp_le_exp.mpr (win.2 s (le_of_lt hs))
      rw [score_zero, Real.exp_zero, exp_score] at h
      rw [slope_def_field, sub_zero, init]
      apply div_nonpos_of_nonpos_of_nonneg _ (le_of_lt hs)
      exact sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) (((scaledFlow r s).le_opNorm x).trans
        (mul_le_of_le_one_left (norm_nonneg _) h)) 2))
    rw [init] at sign
    linarith only [sign]
  · intro floor
    refine ⟨le_rfl, fun s hs => Real.exp_le_exp.mp ?_⟩
    rw [score_zero, Real.exp_zero, exp_score]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    have mono := antitone_of_deriv_nonpos (fun t => (scaled_energy r x t).differentiableAt)
      (fun t => by
        rw [(scaled_energy r x t).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr (floor _)))
    have h := mono hs
    dsimp only at h
    rw [init] at h
    rw [one_mul]
    exact le_of_sq_le_sq h (norm_nonneg _)

/-- The analytic Rayleigh witness rules out time zero without a trajectory replay. -/
theorem RatePeakTime.pos_of_rayleigh (ht : RatePeakTime r t)
    (hr : -104239963674 / 2708697674166 < r) : 0 < t := by
  refine ht.1.lt_of_ne fun eq => ?_
  rw [← eq, ratePeak_zero_iff] at ht
  have bound := ht Rayleigh.witness
  rw [Rayleigh.mass, energy] at bound
  linarith only [hr, bound]

/-- Only the terminal observation is needed for strict convexity. -/
theorem ratePeak_strictConvex (node : ‖weightedFlow (7 / 10)‖ ≤ 993 / 1000) :
    StrictConvexOn ℝ (Set.Ioo (-104239963674 / 2708697674166 : ℝ) (3 / 50)) logRatePeak := by
  have conv : Convex ℝ (Set.Ioo (-104239963674 / 2708697674166 : ℝ) (3 / 50)) := convex_Ioo _ _
  refine ⟨conv, ?_⟩
  intro x hx y hy ne a b ha hb ab
  have hz := conv hx hy ha.le hb.le ab
  simp only [smul_eq_mul] at hz ⊢
  obtain ⟨t, _, ht⟩ := ratePeakTime_exists (by norm_num) (rate_terminal node hz.2)
  obtain ⟨u, _, hu⟩ := ratePeakTime_exists (by norm_num) (rate_terminal node hx.2)
  obtain ⟨v, _, hv⟩ := ratePeakTime_exists (by norm_num) (rate_terminal node hy.2)
  have strict : rateScore x t < rateScore x u := by
    refine (hu.2 t ht.1).lt_of_ne ?_
    intro eq
    have h : RatePeakTime x t := ⟨ht.1, fun s hs => (hu.2 s hs).trans_eq eq.symm⟩
    have same := ht.rate_eq h (ht.pos_of_rayleigh hz.1)
    exact (mul_ne_zero hb.ne' (sub_ne_zero.mpr ne.symm))
      (by linarith only [same, congrArg (fun z => z * x) ab])
  rw [ht.value, hu.value, hv.value]
  calc
    _ = a * rateScore x t + b * rateScore y t := by
      unfold rateScore
      linear_combination (t / 20 - Real.log ‖weightedFlow t‖) * ab
    _ < _ := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left strict ha)
      (mul_le_mul_of_nonneg_left (hv.2 t ht.1) hb.le)

/-- Both one-sided sensitivities stay in the certified time window
throughout a neighbourhood of the target rate. -/
theorem PeakNodes.rate_window (nodes : PeakNodes)
    (lower : peakLower < ‖weightedFlow (11 / 40)‖) :
    ∀ᶠ r in 𝓝 (1 / 20 : ℝ),
      derivWithin logRatePeak (Set.Iio r) r ∈ Set.Ioo (47 / 200) (13 / 40) ∧
      derivWithin logRatePeak (Set.Ioi r) r ∈ Set.Ioo (47 / 200) (13 / 40) := by
  have term := rate_terminal nodes.terminal (show (1 / 20 : ℝ) < 3 / 50 by norm_num)
  have pos : (0 : ℝ) < 7 / 10 := by norm_num
  have cover : ∀ t, RatePeakTime (1 / 20) t → t ∈ Set.Ioo (47 / 200) (13 / 40) := by
    intro t ht
    have eq := ht.twentieth
    rw [ht.value, rateScore, sub_self, zero_mul, zero_add, Real.exp_log (weightedFlow_pos _)] at eq
    exact ((nodes.enclosure lower).2.2.2 t 20 ht.1 (by norm_num) eq).2
  filter_upwards [terminal_near term, ratePeakTimes_near pos term isOpen_Ioo cover]
    with r ht loc
  obtain ⟨a, b, ha, hb, left, right⟩ := ratePeak_derivatives pos ht
  rw [left.derivWithin (uniqueDiffWithinAt_Iio _), right.derivWithin (uniqueDiffWithinAt_Ioi _)]
  exact ⟨loc a ha.1, loc b hb.1⟩

end
end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.RatePeakTime.value' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.RatePeakTime.value

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.RatePeakTime.support' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.RatePeakTime.support

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.RatePeakTime.mono' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.RatePeakTime.mono

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.RatePeakTime.rate_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.RatePeakTime.rate_eq

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.RatePeakTime.strictMono' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.RatePeakTime.strictMono

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.countable_rate_ties' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.countable_rate_ties

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.RatePeakTime.family' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.RatePeakTime.family

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.RatePeakTime.twentieth' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.RatePeakTime.twentieth

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.ratePeakTime_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.ratePeakTime_exists

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.rate_terminal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.rate_terminal

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.ratePeakTimes_compact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.ratePeakTimes_compact

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.ratePeakTimes_near' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.ratePeakTimes_near

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.ratePeak_derivatives' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.ratePeak_derivatives

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.ratePeak_differentiable_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.ratePeak_differentiable_iff

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.countable_rate_corners' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.countable_rate_corners

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.ratePeak_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.ratePeak_zero

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.RatePeakTime.pos_of_rayleigh' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.RatePeakTime.pos_of_rayleigh

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.rate_window' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.rate_window

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.ratePeak_strictConvex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.ratePeak_strictConvex

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.ratePeak_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.ratePeak_zero_iff
