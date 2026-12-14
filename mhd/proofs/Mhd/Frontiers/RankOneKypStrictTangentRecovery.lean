import Mhd.Frontiers.RankOneKypPencilEntries
import Mhd.Frontiers.RankOneKypStrictTangentBridge

/-! Strict recovery along rays rounded by a quadratic speed opening and margin.
The storage arc and scaled rotation variables are affine in the ray parameter.
No rate for the convergence of general near minimizers is assumed. -/

namespace Mhd.RankOneKypStrictTangent

open Matrix RankOneKypCollisionBase RankOneKypLowerCertificates RankOneKypRecoveryBounds
open RankOneKypJointVariation RankOneKypPerspective RankOneKypTraceGap
open RankOneKypWitness (StrictFeasible posDef_of_entry_error pencil_isSymm)
open Filter Set
open scoped Topology

noncomputable section

def arcU (r : Root) (d : Direction) (s : ℝ) : Mat4 := storage r.point + s • d.Q
def arcW (r : Root) (d : Direction) (s : ℝ) : ℝ := r.W + s * d.W
def arcA (r : Root) (d : Direction) (s : ℝ) : ℝ := (r.A + s * d.A) / arcW r d s
def arcB (r : Root) (d : Direction) (s : ℝ) : ℝ := (r.B + s * d.B) / arcW r d s

def arcCost (r : Root) (d : Direction) (s : ℝ) : ℝ :=
  let ρ := 1 + s * d.ρ + s ^ 2
  32 * (arcW r d s) ^ 2 * ρ * (7 - 5 * ρ)

def arcFeasible (r : Root) (d : Direction) (η m s : ℝ) : Prop :=
  StrictFeasible (arcU r d s) (arcA r d s) (arcB r d s) (arcW r d s)
    (1 + s * d.ρ + s ^ 2) (4 / 3 - s * η) (s * m + s ^ 2)

theorem eventual_pd {ι : Type*} {l : Filter ι} {F : ι → Mat4} {A : Mat4} {ε : ℝ} (hε : 0 < ε)
    (ha : (A - (4*ε) • 1).PosDef)
    (hs : ∀ s, (F s).IsSymm) (h : Tendsto F l (𝓝 A)) :
    ∀ᶠ s in l, (F s).PosDef := by
  have ht := tendsto_pi_nhds.mp h
  have he : ∀ᶠ s in l, ∀ i j, |A i j - F s i j| ≤ ε := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    filter_upwards [Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp (ht i) j) ε hε] with s hs'
    rw [abs_sub_comm, ← Real.dist_eq]
    exact hs'.le
  filter_upwards [he] with s he' using posDef_of_entry_error (hs s) ha he'

private def slack (r : Root) (d : Direction) (η m dr b s : ℝ) : Mat4 :=
  pencil (arcU r d s) (arcA r d s) (arcB r d s)
    (arcW r d s * (1 + s * dr + b * s ^ 2)) (4 / 3 - s * η) - (s * m + s ^ 2) • 1

private def adjustment (r : Root) (d : Direction) (η m b s : ℝ) : Mat4 :=
  (b * s) • drift (arcU r d s) (arcA r d s) (arcB r d s) (arcW r d s) -
    (η • restoration (arcU r d s) (4 / 3 - s * η) + (m + s) • 1)

private theorem slack_eq (r : Root) (d : Direction) (η m dr b s : ℝ) :
    slack r d η m dr b s =
      terminalAlong (centered r.point) r.A r.B r.W d dr s + s • adjustment r d η m b s := by
  have hu : (6 / 5 : ℝ) • 1 + centered r.point + s • d.Q = arcU r d s := by
    unfold arcU centered
    abel
  unfold slack terminalAlong
  rw [hu, pencil_restoration, pencil_terminal_eq, pencil_terminal_eq]
  simp only [adjustment, drift, arcA, arcB, arcW]
  module

private theorem adjustment_limit (r : Root) (d : Direction) (η m b : ℝ) :
    Tendsto (adjustment r d η m b) (𝓝[>] 0) (𝓝 (- demand r η m)) := by
  have h : ContinuousAt (adjustment r d η m b) 0 := by
    unfold adjustment drift arcA arcB arcW arcU restoration skew
    fun_prop (disch := norm_num [r.W_pos.ne'])
  simpa [adjustment, arcU, demand, penalty] using h.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))

private theorem slack_limit (r : Root) (d : Direction) (η m dr b : ℝ) :
    Tendsto (fun s : ℝ => s⁻¹ • slack r d η m dr b s) (𝓝[>] 0)
      (𝓝 (variation r d + dr • driftAt r - demand r η m)) := by
  let T := terminalAlong (centered r.point) r.A r.B r.W d dr
  have hz : T 0 = 0 := by
    have hx : (6 / 5 : ℝ) • 1 + centered r.point = storage r.point := by
      unfold centered
      abel
    simp [T, terminalAlong, hx, r.pencil_zero]
  have hT : Tendsto (fun s : ℝ => s⁻¹ • T s) (𝓝[>] 0)
      (𝓝 (variation r d + dr • driftAt r)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have hd : HasDerivAt (fun s => T s i j) ((variation r d + dr • driftAt r) i j) 0 :=
      hasDerivAt_terminal (centered r.point) r.A r.B r.W_pos.ne' d dr i j
    simpa [hz, Matrix.smul_apply, smul_eq_mul] using hd.tendsto_slope_zero_right
  rw [sub_eq_add_neg]
  apply (hT.add (adjustment_limit r d η m b)).congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with s hs
  rw [slack_eq, smul_add, inv_smul_smul₀ (ne_of_gt hs)]

private theorem slack_pd (r : Root) (d : Direction) (hs : d.Q.IsSymm) (η m dr b : ℝ)
    {μ : ℝ} (hμ : 0 < μ) (h : (variation r d + dr • driftAt r - demand r η (m + μ)).PosSemidef) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), (slack r d η m dr b s).PosDef := by
  have hsym (s : ℝ) : (s⁻¹ • slack r d η m dr b s).IsSymm :=
    ((pencil_isSymm (r.terminal_feasible.symmetric.add (hs.smul s)) _ _ _ _).sub
      (isSymm_one.smul (s*m+s^2))).smul _
  have hm : (variation r d + dr • driftAt r - demand r η m - (4 * (μ / 8)) • 1).PosDef := by
    convert (PosDef.one.smul (show 0 < μ/2 by positivity)).add_posSemidef h using 1
    unfold demand
    module
  have he := eventual_pd (show 0 < μ / 8 by positivity) hm hsym (slack_limit r d η m dr b)
  filter_upwards [he, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with s hp hpos
  simpa only [smul_inv_smul₀ (ne_of_gt (show 0 < s from hpos))] using hp.smul (show 0 < s from hpos)

private theorem storage_pd (r : Root) (d : Direction) (hs : d.Q.IsSymm) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), (arcU r d s - (1 / 2 : ℝ) • 1).PosDef ∧
      ((2 : ℝ) • 1 - arcU r d s).PosDef := by
  have hu : Tendsto (arcU r d) (𝓝[>] 0) (𝓝 (storage r.point)) := by
    have h : ContinuousAt (arcU r d) 0 := by unfold arcU; fun_prop
    simpa [arcU] using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hsym (s : ℝ) : (arcU r d s).IsSymm := r.terminal_feasible.symmetric.add (hs.smul s)
  apply Eventually.and
  · apply eventual_pd (ε := 3/80) (by norm_num) _
      (fun s => (hsym s).sub (isSymm_one.smul _)) (hu.sub tendsto_const_nhds)
    convert r.storage_bounds.1 using 1
    module
  · apply eventual_pd (ε := 1/16) (by norm_num) _
      (fun s => (isSymm_one.smul _).sub (hsym s)) (tendsto_const_nhds.sub hu)
    convert r.storage_bounds.2 using 1
    module

/-- Positive extra first-order margin absorbs the nonlinear corrections at both
endpoints, including the prescribed quadratic margin and speed terms. -/
theorem recover {r : Root} {d : Direction} {δ η m μ : ℝ} (hδ : 0 ≤ δ)
    (hη : 0 < η) (hm : 0 ≤ m) (hμ : 0 < μ) (hf : Feasible r δ η (m + μ) d) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), arcFeasible r d η m s := by
  have hl := slack_pd r d hf.symm η m 0 0 hμ (by simpa using hf.lower)
  have hh := slack_pd r d hf.symm η m d.ρ 1 hμ hf.upper
  have hw : Tendsto (arcW r d) (𝓝[>] 0) (𝓝 r.W) := by
    have h : ContinuousAt (arcW r d) 0 := by unfold arcW; fun_prop
    simpa [arcW] using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have ht : Tendsto (fun s : ℝ => 4/3 - s * η) (𝓝[>] 0) (𝓝 (4/3)) := by
    have h : ContinuousAt (fun s : ℝ => 4/3 - s * η) 0 := by fun_prop
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hr : Tendsto (fun s : ℝ => 1 + s * d.ρ + s^2) (𝓝[>] 0) (𝓝 1) := by
    have h : ContinuousAt (fun s : ℝ => 1 + s * d.ρ + s^2) 0 := by fun_prop
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  filter_upwards [hl, hh, storage_pd r d hf.symm, hw.eventually_const_lt r.W_pos,
    ht.eventually_const_lt (show (1:ℝ) < 4/3 by norm_num),
    hr.eventually_lt_const (show (1:ℝ) < 7/5 by norm_num),
    self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with s hp hq hu hw' ht' hr' hs
  change 0 < s at hs
  have hρ : 0 ≤ d.ρ := hf.ratio.symm ▸ hδ
  refine ⟨r.terminal_feasible.symmetric.add (hf.symm.smul s), ht',
    sub_lt_self _ (mul_pos hs hη), hw', ?_, hr', by positivity, hu.1, hu.2, ?_, ?_⟩
  · linarith only [mul_nonneg hs.le hρ, sq_pos_of_pos hs]
  · simpa [slack] using hp
  · simpa [slack] using hq

theorem arc_cost_derivative (r : Root) (d : Direction) :
    HasDerivAt (arcCost r d) (cost r d) 0 := by
  have hw := ((hasDerivAt_mul_const (x := (0 : ℝ)) d.W).const_add r.W).pow 2
  have hr := ((hasDerivAt_mul_const (x := (0 : ℝ)) d.ρ).const_add 1).add ((hasDerivAt_id' (0:ℝ)).pow 2)
  have h := ((hw.const_mul 32).mul hr).mul ((hasDerivAt_const (0:ℝ) (7:ℝ)).sub (hr.const_mul 5))
  convert h using 1
  all_goals try rfl
  simp [cost, normalizedCostVariation]
  ring

theorem arc_cost_upper (r : Root) (d : Direction) {c : ℝ} (hc : cost r d < c) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), arcCost r d s < r.point.cost + c * s := by
  have hz : arcCost r d 0 = r.point.cost := by
    simp [arcCost, arcW, ReducedPoint.cost, Root.point]
  have h := (arc_cost_derivative r d).tendsto_slope_zero_right.eventually_lt_const hc
  filter_upwards [h, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with s h' hs
  change 0 < s at hs
  rw [zero_add, hz, smul_eq_mul, inv_mul_lt_iff₀ hs] at h'
  linarith only [h']

private theorem padding (r : Root) {j c : ℝ} (h : j < c) :
    ∃ μ : ℝ, 0 < μ ∧ j + μ * gamma r < c := by
  have hg : 0 < gamma r := by linarith only [(gamma_bounds r).1]
  refine ⟨(c - j) / 2 / gamma r, by have := sub_pos.mpr h; positivity, ?_⟩
  rw [div_mul_cancel₀ _ hg.ne']
  linarith

/-- For any slope above the full tangent price, a fixed five-coordinate
direction eventually gives a strict trial below that linear bound. -/
theorem full_recovery (r : Root) {δ η m c : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η)
    (hm : 0 ≤ m) (hc : price r δ η m < c) :
    ∃ d : Direction, d.ρ = δ ∧ Extended (mode r) d ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), arcFeasible r d η m s ∧ arcCost r d s < r.point.cost + c * s := by
  obtain ⟨μ, hμ, hj⟩ := padding r hc
  obtain ⟨d, hf, he, hd, _⟩ := attain r hδ η (m + μ)
  have hcost : cost r d < c := by
    rw [he]
    unfold price at *
    linarith only [hj]
  exact ⟨d, hf.ratio, hd, (recover hδ hη hm hμ hf).and (arc_cost_upper r d hcost)⟩

/-- The sparse tangent minimum gives actual sparse strict recovery as well. -/
theorem sparse_recovery (r : Root) {δ η m c : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η)
    (hm : 0 ≤ m) (hc : sparsePrice r δ η m < c) :
    ∃ d : Direction, d.Q.IsSymm ∧ d.ρ = δ ∧ Sparse d ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), arcFeasible r d η m s ∧ arcCost r d s < r.point.cost + c * s := by
  obtain ⟨μ, hμ, hj⟩ := padding r hc
  obtain ⟨d, hf, hd, he⟩ := (sparse_minimum r hδ hη.le (m + μ)).1
  have hcost : cost r d < c := by
    rw [he, sparse_margin r hδ hη.le]
    rw [sparse_margin r hδ hη.le] at hj
    linarith only [hj]
  exact ⟨d, hf.symm, hf.ratio, hd, (recover hδ hη hm hμ hf).and (arc_cost_upper r d hcost)⟩

/-- H1 with the prescribed quadratic opening and margin. The cutoff is existential. -/
theorem h1_upper (r : Root) :
    ∃ d : Direction, Extended (mode r) d ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ),
        StrictFeasible (arcU r d η) (arcA r d η) (arcB r d η) (arcW r d η)
          (1 + η ^ 2) (4 / 3 - η) (η ^ 2) ∧
        32 * (arcW r d η) ^ 2 * (1 + η ^ 2) * (7 - 5 * (1 + η ^ 2)) <
          r.point.cost + 1778 * η := by
  have hc : price r 0 1 0 < 1778 := by
    unfold price
    linarith only [(beta_bounds r).2]
  obtain ⟨d, hρ, hd, he⟩ := full_recovery r le_rfl zero_lt_one le_rfl hc
  exact ⟨d, hd, by simpa [arcFeasible, arcCost, hρ] using he⟩

private def sparseArc (r : Root) (d : Direction) (s : ℝ) : ReducedPoint :=
  ⟨r.x + s * d.Q 0 1, r.z + s * d.Q 0 2, r.w + s * d.Q 1 3, r.y + s * d.Q 2 3,
    r.A + s * d.A, r.B + s * d.B, arcW r d s, 1 + s * d.ρ + s ^ 2⟩

private theorem sparse_storage (r : Root) (d : Direction) (hs : d.Q.IsSymm) (hd : Sparse d)
    (s : ℝ) : storage (sparseArc r d s) = arcU r d s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [arcU, storage, sparseArc, Root.point, cons_val_two, cons_val_three, hs.apply 0 1,
      hs.apply 0 2, hs.apply 0 3, hs.apply 1 2, hs.apply 1 3, hs.apply 2 3, hd.1, hd.2.1, hd.2.2]

/-- In particular the H1 sparse feasible set is nonempty, at a cost within
any fixed positive excess over the sparse tangent slope. -/
theorem h1_sparse (r : Root) {c : ℝ} (hc : sparsePrice r 0 1 0 < c) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ p : ReducedPoint, p.ρ = 1 + η ^ 2 ∧
      StrictFeasible (storage p) (p.A / p.W) (p.B / p.W) p.W p.ρ (4 / 3 - η) (η ^ 2) ∧
      p.cost < r.point.cost + c * η := by
  obtain ⟨d, hs, hρ, hd, he⟩ := sparse_recovery r le_rfl zero_lt_one le_rfl hc
  filter_upwards [he] with s h
  refine ⟨sparseArc r d s, by simp [sparseArc, hρ], ?_, h.2⟩
  rw [sparse_storage r d hs hd]
  simpa only [arcFeasible, sparseArc, arcA, arcB, mul_one, mul_zero, zero_add] using h.1

/-- Even feasibility on a sequence of positive scales approaching zero forces
both endpoint tangent inequalities for the same fixed direction. -/
theorem necessary {r : Root} {d : Direction} {η m : ℝ}
    (hf : ∃ᶠ s in 𝓝[>] (0 : ℝ), arcFeasible r d η m s) :
    Feasible r d.ρ η m d := by
  have hp := hf.and_eventually (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))
  have hs : d.Q.IsSymm := by
    obtain ⟨s, h, hpos⟩ := hp.exists
    change 0 < s at hpos
    have hq := (h.symmetric.sub r.terminal_feasible.symmetric).smul s⁻¹
    simpa only [arcU, add_sub_cancel_left, inv_smul_smul₀ hpos.ne'] using hq
  have hl : (variation r d + (0 : ℝ) • driftAt r - demand r η m).PosSemidef := by
    apply closed_psd.mem_of_frequently_of_tendsto _ (slack_limit r d η m 0 0)
    apply hp.mono
    rintro s ⟨h, hpos⟩
    have hu : (slack r d η m 0 0 s).PosDef := by simpa [slack] using h.pencil_w
    exact hu.posSemidef.smul (inv_nonneg.mpr (le_of_lt hpos))
  refine ⟨hs, rfl, by simpa using hl, ?_⟩
  apply closed_psd.mem_of_frequently_of_tendsto _ (slack_limit r d η m d.ρ 1)
  apply hp.mono
  rintro s ⟨h, hpos⟩
  have hu : (slack r d η m d.ρ 1 s).PosDef := by simpa [slack] using h.pencil_v
  exact hu.posSemidef.smul (inv_nonneg.mpr (le_of_lt hpos))

theorem slope_le_of_frequently {r : Root} {d : Direction} {c : ℝ}
    (h : ∃ᶠ s in 𝓝[>] (0 : ℝ), arcCost r d s ≤ r.point.cost + c * s) :
    cost r d ≤ c := by
  have hz : arcCost r d 0 = r.point.cost := by
    simp [arcCost, arcW, ReducedPoint.cost, Root.point]
  apply isClosed_Iic.mem_of_frequently_of_tendsto _
    (arc_cost_derivative r d).tendsto_slope_zero_right
  apply (h.and_eventually (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).mono
  rintro s ⟨hs, hpos⟩
  change 0 < s at hpos
  rw [mem_Iic, zero_add, hz, smul_eq_mul, inv_mul_le_iff₀ hpos]
  linarith only [hs]

/-- Costs are actual derivatives of the strict arcs by arc_cost_derivative.
Each direction is chosen before the scale s. -/
def arcLeadingCosts (r : Root) (δ η m : ℝ) (family : Direction → Prop) : Set ℝ :=
  {j | ∃ d : Direction, family d ∧ d.ρ = δ ∧
    (∀ᶠ s in 𝓝[>] (0 : ℝ), arcFeasible r d η m s) ∧ cost r d = j}

/-- Covers unrestricted storage and the fixed five-coordinate extension. -/
theorem full_arc_glb (r : Root) {δ η m : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η) (hm : 0 ≤ m)
    (family : Direction → Prop) (he : ∀ d, Extended (mode r) d → family d) :
    IsGLB (arcLeadingCosts r δ η m family) (price r δ η m) := by
  constructor
  · rintro _ ⟨d, _, hρ, hf, rfl⟩
    exact price_lower hδ (hρ ▸ necessary hf.frequently)
  · intro b hb
    by_contra! h
    obtain ⟨c, hc, hcb⟩ := exists_between h
    obtain ⟨d, hρ, hd, hf⟩ := full_recovery r hδ hη hm hc
    have hbc : b ≤ cost r d := hb ⟨d, he d hd, hρ, hf.mono (fun _ hs => hs.1), rfl⟩
    have hdc := slope_le_of_frequently (hf.frequently.mono (fun _ hs => hs.2.le))
    exact (not_lt.mpr (hbc.trans hdc)) hcb

theorem sparse_arc_glb (r : Root) {δ η m : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η) (hm : 0 ≤ m) :
    IsGLB (arcLeadingCosts r δ η m Sparse) (sparsePrice r δ η m) := by
  constructor
  · rintro _ ⟨d, hd, hρ, hf, rfl⟩
    exact (sparse_minimum r hδ hη.le m).2 ⟨d, hρ ▸ necessary hf.frequently, hd, rfl⟩
  · intro b hb
    by_contra! h
    obtain ⟨c, hc, hcb⟩ := exists_between h
    obtain ⟨d, _, hρ, hd, hf⟩ := sparse_recovery r hδ hη hm hc
    have hbc : b ≤ cost r d := hb ⟨d, hd, hρ, hf.mono (fun _ hs => hs.1), rfl⟩
    have hdc := slope_le_of_frequently (hf.frequently.mono (fun _ hs => hs.2.le))
    exact (not_lt.mpr (hbc.trans hdc)) hcb

/-- The cutoff may depend on the direction. This does not give a uniform
lower bound for arbitrary nonlinear sequences of designs. -/
theorem h1_sparse_obstruction (r : Root) (d : Direction) (hs : Sparse d) (hρ : d.ρ = 0) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), arcFeasible r d 1 0 η →
      r.point.cost + 3000 * η < arcCost r d η := by
  by_contra h
  have hbad := not_eventually.mp h
  have hfreq := hbad.mono (fun _ hs' => Classical.not_imp.mp hs')
  have hf := necessary (hfreq.mono (fun _ h' => h'.1))
  rw [hρ] at hf
  have hcost := slope_le_of_frequently (hfreq.mono (fun _ h' => le_of_not_gt h'.2))
  have hlow : sparsePrice r 0 1 0 ≤ cost r d :=
    (sparse_minimum r le_rfl zero_le_one 0).2 ⟨d, hf, hs, rfl⟩
  rw [sparse_price_eq] at hlow
  linarith only [hcost, hlow, RankOneKypSparsePremium.pencil_axis_lower r]

end
end Mhd.RankOneKypStrictTangent
