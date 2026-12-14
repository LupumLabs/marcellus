import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join.Marks
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join.Stops
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount.TwoCell

/-! # Two-cell pieces from minimality (J9, J10)

* `two_cell_eleven_of_comparison` (J10): the bound `11` from a continuous slope, a clamped
  momentum, nonzero cubics of degree at most three, the orientation hypothesis `hmark` of
  `JunctionCount.two_cell_eleven_of_momentum`, a point of each inner stop component on the arc
  of its mark where the derivative of `y` is the mark's direction, and one mark per arc
  (`OneMark`). No minimality is assumed. Among the sources of `OneMark` in this library,
  minimality appears only in route agreement for `oneMark_of_comparison` and its mirror, which
  `route_of_unique` derives from graph minimality and uniqueness of graph minimizers; arcs with
  slope outside `[0, 1]` use none (`oneMark_of_slope_lt`, `oneMark_of_slope_gt`).
* `two_cell_eleven_of_graphMinimal` (J9): the same from graph minimality, with the clamped
  momentum supplied by J2. Named premises: `hQ`, `hdeg`, `hmark`, the mark points `hpt`,
  `hdir`, `hon`, and `hone`; the analytic hypotheses are those of
  `clampedMomentum_of_graphMinimal`.
* `unit_two_cell`: an instance where every premise is proved. Cells `diag(1, 0)` and `diag(0, 1)`
  over unit masses give `density 1 0 1 1`, `F (x, w) = √((1 - w)² + w²)`; the line `y = s/2` on
  `[0, 1]` is graph-minimal in the plane (J6) and has no inner stop, so `hmark`, `hpt`, `hdir`,
  `hon` and `hone` hold vacuously. With constant masses the mass derivatives in
  `JunctionCount.twoCellCoeff` vanish and so do its coefficients (`twoCellCoeff_const`); the
  instance takes `Q k = X`. No instance with an inner stop is closed: its `hmark` needs the step
  J7 leaves open.
-/

open MeasureTheory Set Filter Topology Polynomial
open scoped Interval

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join

open JunctionCount (slopeDeriv stateDeriv ClampedMomentum innerStops stopSet pieces Eligible
  two_cell_eleven_of_momentum)

/-- **J10.** The two-cell bound from a clamped momentum and the comparison-level hypotheses.
Hypotheses: `deriv y` continuous on `(a, b)`, `ClampedMomentum F a b y`, nonzero `Q k` of degree
at most three, `hmark` as in `two_cell_eleven_of_momentum`, and for each inner stop component
`K` a point `pt K ∈ K` with `deriv y (pt K)` equal to the direction `(mark K).1`, on the arc
`g (mark K)`, which has one mark of that slope on `[a, b]`. -/
theorem two_cell_eleven_of_comparison {F : ℝ × ℝ → ℝ → ℝ} {a b : ℝ} {y : ℝ → ℝ}
    (hw : ContinuousOn (deriv y) (Ioo a b)) (hq : ClampedMomentum F a b y) {Q : Fin 2 → ℝ[X]}
    (hQ : ∀ k, Q k ≠ 0) (hdeg : ∀ k, (Q k).natDegree ≤ 3) (d₀ d₁ σ : Fin 2 → ℝ)
    (mark : Set ℝ → Fin 2 × ℝ)
    (hmark : ClampedMomentum F a b y → ∀ K ∈ innerStops a b (deriv y),
      Eligible (Q (mark K).1) (fun r => d₀ (mark K).1 + d₁ (mark K).1 * r) (σ (mark K).1)
        (mark K).2)
    (pt : Set ℝ → ℝ) (g : Fin 2 × ℝ → ℝ → ℝ)
    (hpt : ∀ K ∈ innerStops a b (deriv y), pt K ∈ K)
    (hdir : ∀ K ∈ innerStops a b (deriv y), deriv y (pt K) = (((mark K).1 : ℕ) : ℝ))
    (hon : ∀ K ∈ innerStops a b (deriv y), y (pt K) = g (mark K) (pt K))
    (hone : ∀ K ∈ innerStops a b (deriv y),
      OneMark y (g (mark K)) a b (((mark K).1 : ℕ) : ℝ)) :
    (pieces a b (deriv y)).encard ≤ 11 := by
  have hI : ∀ K ∈ innerStops a b (deriv y), pt K ∈ Ioo a b := fun K hK => by
    have hp := hpt K hK
    obtain ⟨⟨t, -, rfl⟩, -⟩ := hK
    exact (connectedComponentIn_subset _ _ hp).1
  have hd : ∀ K ∈ innerStops a b (deriv y), HasDerivAt y (((mark K).1 : ℕ) : ℝ) (pt K) :=
    fun K hK => by
      have := (hq.1 (pt K) (hI K hK)).1.hasDerivAt
      rwa [hdir K hK] at this
  exact two_cell_eleven_of_momentum hw hq hQ hdeg d₀ d₁ σ mark hmark
    (mark_injOn hpt hd hon hone)

/-- **J9.** Two cells from graph minimality. The hypotheses of
`clampedMomentum_of_graphMinimal` (open `W`, `C¹` integrand on an open `U`, `a < b`, graph
minimality, continuous slope, route in a compact `K ⊆ U`, differentiability at `0` and `1`,
convexity in the slope) and the named premises `hQ`, `hdeg`, `hmark`, `hpt`, `hdir`, `hon`,
`hone` of `two_cell_eleven_of_comparison` give at most eleven pieces. -/
theorem two_cell_eleven_of_graphMinimal {F : ℝ × ℝ → ℝ → ℝ} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ => F (p.1, p.2.1) p.2.2) U) {a b : ℝ} (hab : a < b)
    {y : ℝ → ℝ} (hmin : GraphMinimal F W a b y) (hy : ∀ s ∈ Ioo a b, DifferentiableAt ℝ y s)
    (hw : ContinuousOn (deriv y) (Ioo a b)) {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ U) (hroute : ∀ s ∈ Ioo a b, (s, y s, deriv y s) ∈ K)
    (hend : ∀ s ∈ Ioo a b,
      DifferentiableAt ℝ (F (s, y s)) 0 ∧ DifferentiableAt ℝ (F (s, y s)) 1)
    (hconv : ∀ s ∈ Ioo a b, ConvexOn ℝ (Icc 0 1) (F (s, y s))) {Q : Fin 2 → ℝ[X]}
    (hQ : ∀ k, Q k ≠ 0) (hdeg : ∀ k, (Q k).natDegree ≤ 3) (d₀ d₁ σ : Fin 2 → ℝ)
    (mark : Set ℝ → Fin 2 × ℝ)
    (hmark : ClampedMomentum F a b y → ∀ K ∈ innerStops a b (deriv y),
      Eligible (Q (mark K).1) (fun r => d₀ (mark K).1 + d₁ (mark K).1 * r) (σ (mark K).1)
        (mark K).2)
    (pt : Set ℝ → ℝ) (g : Fin 2 × ℝ → ℝ → ℝ)
    (hpt : ∀ K ∈ innerStops a b (deriv y), pt K ∈ K)
    (hdir : ∀ K ∈ innerStops a b (deriv y), deriv y (pt K) = (((mark K).1 : ℕ) : ℝ))
    (hon : ∀ K ∈ innerStops a b (deriv y), y (pt K) = g (mark K) (pt K))
    (hone : ∀ K ∈ innerStops a b (deriv y),
      OneMark y (g (mark K)) a b (((mark K).1 : ℕ) : ℝ)) :
    (pieces a b (deriv y)).encard ≤ 11 :=
  two_cell_eleven_of_comparison hw
    (clampedMomentum_of_graphMinimal hW hU hF hab hmin hy hw hK hKU hroute hend hconv)
    hQ hdeg d₀ d₁ σ mark hmark pt g hpt hdir hon hone

/-! ## An instance with every premise proved -/

/-- With vanishing mass derivatives the two-cell cubic has no coefficient. -/
theorem twoCellCoeff_const (σ₁ σ₂ τ₁ τ₂ : ℝ) :
    JunctionCount.twoCellCoeff σ₁ σ₂ τ₁ τ₂ 0 0 0 0 = 0 := by
  funext i
  fin_cases i <;> simp [JunctionCount.twoCellCoeff]

/-- The density of cells `diag(1, 0)` and `diag(0, 1)` over unit masses:
`A = S₁ m₂ + S₂ m₁ = I`, `P = m₁ m₂ = 1`. -/
noncomputable def unitDensity : ℝ × ℝ → ℝ → ℝ :=
  JunctionCount.density (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 1)

theorem unit_pos (w : ℝ) : 0 < (1 - w) ^ 2 + w ^ 2 := by nlinarith [sq_nonneg (2 * w - 1)]

theorem unitDensity_eq (x : ℝ × ℝ) (w : ℝ) : unitDensity x w = √((1 - w) ^ 2 + w ^ 2) := by
  simp [unitDensity, JunctionCount.density, JunctionCount.quad]

theorem unitDensity_slope (x : ℝ × ℝ) (w : ℝ) :
    HasDerivAt (unitDensity x) ((2 * w - 1) / √((1 - w) ^ 2 + w ^ 2)) w := by
  have hN : 0 < JunctionCount.quad (1 : ℝ) 0 1 w := by
    simp only [JunctionCount.quad]; nlinarith [unit_pos w]
  have h := JunctionCount.hasDerivAt_density_slope (a := fun _ => 1) (b := fun _ => 0)
    (c := fun _ => 1) (P := fun _ => 1) (x := x) one_pos hN
  refine h.congr_deriv ?_
  simp only [JunctionCount.cross, JunctionCount.quad]
  congr 1
  · ring
  · congr 1; ring

theorem unit_convex : ConvexOn ℝ univ (fun w : ℝ => √((1 - w) ^ 2 + w ^ 2)) := by
  refine ⟨convex_univ, fun u _ v _ α β hα hβ hαβ => ?_⟩
  simp only [smul_eq_mul]
  set A := √((1 - u) ^ 2 + u ^ 2)
  set B := √((1 - v) ^ 2 + v ^ 2)
  have hA : A ^ 2 = (1 - u) ^ 2 + u ^ 2 := Real.sq_sqrt (unit_pos u).le
  have hB : B ^ 2 = (1 - v) ^ 2 + v ^ 2 := Real.sq_sqrt (unit_pos v).le
  have A0 : 0 ≤ A := Real.sqrt_nonneg _
  have B0 : 0 ≤ B := Real.sqrt_nonneg _
  have cs : (1 - u) * (1 - v) + u * v ≤ A * B := by
    have h : ((1 - u) * (1 - v) + u * v) ^ 2 ≤ (A * B) ^ 2 := by
      rw [mul_pow, hA, hB]
      nlinarith [sq_nonneg ((1 - u) * v - u * (1 - v))]
    exact (abs_le_of_sq_le_sq' h (mul_nonneg A0 B0)).2
  rw [Real.sqrt_le_left (by positivity)]
  have hβ' : β = 1 - α := by linarith
  subst hβ'
  have key : (α * A + (1 - α) * B) ^ 2 -
      ((1 - (α * u + (1 - α) * v)) ^ 2 + (α * u + (1 - α) * v) ^ 2) =
      2 * (α * (1 - α) * (A * B - ((1 - u) * (1 - v) + u * v))) := by
    have e : (α * A + (1 - α) * B) ^ 2 =
        α ^ 2 * A ^ 2 + 2 * α * (1 - α) * (A * B) + (1 - α) ^ 2 * B ^ 2 := by ring
    rw [e, hA, hB]
    ring
  nlinarith [key, mul_nonneg (mul_nonneg hα hβ) (sub_nonneg.2 cs)]

theorem halfLine_unit_admissible : GraphAdmissible unitDensity univ 0 1 halfLine := by
  have dy : ∀ s, deriv halfLine s = 1 / 2 := fun s => (halfLine_hasDerivAt s).deriv
  refine ⟨⟨Real.toNNReal (1 / 2), ?_⟩, ae_of_all _ fun s => by rw [dy]; norm_num,
    fun _ _ => trivial, ?_, zero_le_one⟩
  · refine LipschitzOnWith.of_dist_le_mul fun s _ t _ => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by norm_num)]
    simp only [halfLine]
    rw [show s / 2 - t / 2 = 1 / 2 * (s - t) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  · simp only [dy, unitDensity_eq]
    exact intervalIntegrable_const

/-- **J9, instance.** For the two-cell density `unitDensity` (unit masses) and the line
`y = s/2` on `[0, 1]`: `y` is graph-minimal in the plane, has no inner stop component, and every
premise of `two_cell_eleven_of_graphMinimal` holds, so `y` has at most eleven pieces. -/
theorem unit_two_cell :
    GraphMinimal unitDensity univ 0 1 halfLine ∧ innerStops 0 1 (deriv halfLine) = ∅ ∧
      (pieces 0 1 (deriv halfLine)).encard ≤ 11 := by
  have dy : ∀ s, deriv halfLine s = 1 / 2 := fun s => (halfLine_hasDerivAt s).deriv
  have sd : ∀ x w, slopeDeriv unitDensity x w = (2 * w - 1) / √((1 - w) ^ 2 + w ^ 2) :=
    fun x w => (unitDensity_slope x w).deriv
  have std : ∀ s y w, HasDerivAt (fun y' => unitDensity (s, y') w) 0 y := by
    intro s y w
    simp only [unitDensity_eq]
    exact hasDerivAt_const y _
  have hfun : ∀ x, unitDensity x = fun w => √((1 - w) ^ 2 + w ^ 2) := fun x =>
    funext fun w => unitDensity_eq x w
  have hq : ClampedMomentum unitDensity 0 1 halfLine := by
    refine ⟨fun s _ => ⟨(halfLine_hasDerivAt s).differentiableAt, by rw [dy]; norm_num,
      (unitDensity_slope _ _).differentiableAt, (unitDensity_slope _ _).differentiableAt,
      (unitDensity_slope _ _).differentiableAt⟩, fun _ => 0,
      ⟨0, (LipschitzWith.const (0 : ℝ)).lipschitzOnWith⟩,
      ae_of_all _ fun s => ⟨(std _ _ _).differentiableAt, ?_⟩, fun s _ => ?_⟩
    · rw [JunctionCount.stateDeriv, (std _ _ _).deriv]; exact hasDerivAt_const s 0
    · simp only [sd, dy]
      norm_num
  have hmin : GraphMinimal unitDensity univ 0 1 halfLine := by
    refine graphMinimal_of_clampedMomentum halfLine_unit_admissible hq
      (fun s _ => ?_) fun s _ => ?_
    · simp only [unitDensity_eq]
      exact (by fun_prop : DifferentiableAt ℝ (fun p : ℝ × ℝ => (1 - p.2) ^ 2 + p.2 ^ 2) _).sqrt
        (unit_pos _).ne'
    · refine ⟨convex_univ.prod (convex_Icc 0 1), fun u _ v _ α β hα hβ hαβ => ?_⟩
      simp only [unitDensity_eq, Prod.smul_snd, Prod.snd_add]
      exact unit_convex.2 (mem_univ u.2) (mem_univ v.2) hα hβ hαβ
  have hS : stopSet 0 1 (deriv halfLine) = ∅ := by
    ext t
    simp only [stopSet, mem_setOf_eq, dy, mem_empty_iff_false, iff_false, not_and]
    intro _ h
    rcases h with h | h <;> norm_num at h
  have hE : innerStops 0 1 (deriv halfLine) = ∅ := by
    ext K
    simp only [innerStops, JunctionCount.components, hS, mem_empty_iff_false, false_and,
      exists_false, mem_setOf_eq]
  have none : ∀ K, K ∉ innerStops 0 1 (deriv halfLine) := fun K hK => by
    rw [hE] at hK; exact hK
  refine ⟨hmin, hE, two_cell_eleven_of_graphMinimal isOpen_univ isOpen_univ ?_ zero_lt_one hmin
    (fun s _ => (halfLine_hasDerivAt s).differentiableAt) ?_
    (K := Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) (subset_univ _) ?_
    (fun s _ => ⟨(unitDensity_slope _ _).differentiableAt,
      (unitDensity_slope _ _).differentiableAt⟩) ?_ (Q := fun _ => X) (fun _ => X_ne_zero)
    (fun _ => by rw [natDegree_X]; norm_num) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun _ => (0, 1)) (fun _ K hK => absurd hK (none K)) (fun _ => 0) (fun _ _ => 0)
    (fun K hK => absurd hK (none K)) (fun K hK => absurd hK (none K))
    (fun K hK => absurd hK (none K)) (fun K hK => absurd hK (none K))⟩
  · simp only [unitDensity_eq]
    exact ((by fun_prop : ContDiff ℝ 1 fun p : ℝ × ℝ × ℝ => (1 - p.2.2) ^ 2 + p.2.2 ^ 2).sqrt
      fun p => (unit_pos _).ne').contDiffOn
  · have : deriv halfLine = fun _ => 1 / 2 := funext dy
    rw [this]; exact continuousOn_const
  · intro s hs
    rw [dy]
    exact ⟨⟨hs.1.le, hs.2.le⟩, ⟨by simp only [halfLine]; linarith [hs.1],
      by simp only [halfLine]; linarith [hs.2]⟩, ⟨by norm_num, by norm_num⟩⟩
  · intro s _
    rw [hfun]
    exact unit_convex.subset (subset_univ _) (convex_Icc 0 1)

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join
