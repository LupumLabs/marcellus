import Navier.Stokes3Analytic.Gluing
import Navier.Stokes3Analytic.Majorant
import Navier.Stokes3Analytic.Moment
import Navier.Stokes3Analytic.Error

/-! Global continuation from a uniform a priori bound.

A constant barrier traps a continuous radius whose right Dini slope is bounded by `P (R x)`
only where `R x < c`: if `P r ≤ 0` and `P` has a one-sided Lipschitz constant on `[r, c]`,
then `R t₀ ≤ r` propagates to the whole interval. The proof clips `R` at `c`, perturbs the
barrier by `η * exp((Lip + 1)(x - t₀))` with the perturbed barrier kept below `c`, applies
Mathlib's strict fencing theorem as in `Continuation.barrier_comparison`, and lets `η → 0`.
Linear and quadratic slope polynomials are corollaries.

A uniform bound `‖u t‖ ≤ Kinf` on every partial solution in the ball of radius `2 Kinf` fixes
one restart step `δ` for (C4) and discharges the restart schema of `Gluing.exists_through` on
every `[0, n δ]`. The partial solutions agree on common intervals by ambient uniqueness, so
they define one path on the half-line that solves on every `[0, T]` in the ball of radius
`Kinf` and is unique there. -/

namespace Navier.Stokes3Analytic.Global

open Set Filter Topology Bilinear Mild Local Gluing

/-! ### Constant-barrier trap -/

/-- A constant barrier `r` traps `R` on `[t₀, t₀ + h]` when the slope bound holds below the
threshold `c > r`, `P r ≤ 0`, and `Lip ≥ 0` is a one-sided Lipschitz constant of `P` on
`[r, c]`. Intervals with `h ≤ 0` need no separate case. -/
theorem trap_of_slope {P R : ℝ → ℝ} {r c Lip t₀ h : ℝ} (below : r < c) (nonneg : 0 ≤ Lip)
    (continuous : ContinuousOn R (Icc t₀ (t₀ + h))) (initial : R t₀ ≤ r)
    (slope_bound : ∀ x ∈ Ico t₀ (t₀ + h), R x < c → ∀ q, P (R x) < q →
      ∃ᶠ z in 𝓝[>] x, slope R x z < q)
    (barrier : P r ≤ 0) (lipschitz : ∀ y ∈ Icc r c, P y ≤ P r + Lip * (y - r)) :
    ∀ x ∈ Icc t₀ (t₀ + h), R x ≤ r := by
  set Q : ℝ → ℝ := fun x => min (R x) c with Q_def
  have Q_cont : ContinuousOn Q (Icc t₀ (t₀ + h)) := ((continuous_id.min continuous_const).comp_continuousOn continuous :)
  have unclip : ∀ x, Q x < c → Q x = R x := fun x low => by
    rcases min_lt_iff.mp low with low | low
    · exact min_eq_left low.le
    · exact absurd low (lt_irrefl c)
  set f' : ℝ → ℝ := fun x => if R x < c then P (R x) else 0 with f'_def
  have Q_slope : ∀ x ∈ Ico t₀ (t₀ + h), ∀ q, f' x < q → ∃ᶠ z in 𝓝[>] x, slope Q x z < q := by
    intro x inside q above
    by_cases low : R x < c
    · have hq : P (R x) < q := by simpa [f'_def, low] using above
      have near : ∀ᶠ z in 𝓝[>] x, R z < c := by
        have within : ContinuousWithinAt R (Icc x (t₀ + h)) x :=
          (continuous x (Ico_subset_Icc_self inside)).mono (Icc_subset_Icc_left inside.1)
        rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsGE inside.2] at within
        exact nhdsWithin_mono _ Ioi_subset_Ici_self (within (Iio_mem_nhds low))
      refine ((slope_bound x inside low q hq).and_eventually near).mono fun z hz => ?_
      have same : slope Q x z = slope R x z := by
        simp only [slope_def_field, Q_def, min_eq_left hz.2.le, min_eq_left low.le]
      rw [same]
      exact hz.1
    · have hq : 0 < q := by simpa [f'_def, low] using above
      refine ((eventually_mem_nhdsWithin (s := Ioi x) (a := x)).mono fun z hz => ?_).frequently
      have hz : x < z := hz
      have top : Q x = c := min_eq_right (not_lt.mp low)
      have drop : (Q z - Q x) / (z - x) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by rw [top]; exact sub_nonpos.mpr (min_le_right _ _))
          (by linarith)
      rw [slope_def_field]
      linarith
  have growth : ∀ x ∈ Icc t₀ (t₀ + h),
      Real.exp ((Lip + 1) * (x - t₀)) ≤ Real.exp ((Lip + 1) * h) := fun x inside =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [inside.2]) (by linarith))
  have perturbed : ∀ η, 0 < η → η * Real.exp ((Lip + 1) * h) < c - r →
      ∀ x ∈ Icc t₀ (t₀ + h), Q x ≤ r + η * Real.exp ((Lip + 1) * (x - t₀)) := by
    intro η positive small
    have exponential : ∀ y, HasDerivAt (fun y => Real.exp ((Lip + 1) * (y - t₀)))
        (Real.exp ((Lip + 1) * (y - t₀)) * ((Lip + 1) * 1)) y := fun y =>
      (((hasDerivAt_id y).sub_const t₀).const_mul (Lip + 1)).exp
    refine image_le_of_liminf_slope_right_lt_deriv_boundary (f' := f') Q_cont Q_slope
      (B := fun y => r + η * Real.exp ((Lip + 1) * (y - t₀)))
      (B' := fun y => η * (Real.exp ((Lip + 1) * (y - t₀)) * ((Lip + 1) * 1)))
      ?_ (fun y => ((exponential y).const_mul η).const_add r) ?_
    · show Q t₀ ≤ r + η * Real.exp ((Lip + 1) * (t₀ - t₀))
      rw [sub_self, mul_zero, Real.exp_zero, mul_one]
      linarith [min_le_left (R t₀) c]
    · intro x inside touching
      have closed : x ∈ Icc t₀ (t₀ + h) := Ico_subset_Icc_self inside
      have bump := mul_le_mul_of_nonneg_left (growth x closed) positive.le
      have bump_pos : 0 < η * Real.exp ((Lip + 1) * (x - t₀)) :=
        mul_pos positive (Real.exp_pos _)
      have low : Q x < c := by rw [touching]; linarith
      have value : R x = r + η * Real.exp ((Lip + 1) * (x - t₀)) := by
        rw [← unclip x low]; exact touching
      have low' : R x < c := by rw [← unclip x low]; exact low
      have step := lipschitz (R x) ⟨by linarith, low'.le⟩
      rw [show R x - r = η * Real.exp ((Lip + 1) * (x - t₀)) by rw [value]; ring] at step
      show (if R x < c then P (R x) else 0) <
        η * (Real.exp ((Lip + 1) * (x - t₀)) * ((Lip + 1) * 1))
      rw [if_pos low']
      have expand : η * (Real.exp ((Lip + 1) * (x - t₀)) * ((Lip + 1) * 1)) =
          Lip * (η * Real.exp ((Lip + 1) * (x - t₀))) + η * Real.exp ((Lip + 1) * (x - t₀)) := by
        ring
      rw [expand]
      linarith
  intro x inside
  have gap : 0 < (c - r) / 2 := by linarith
  have clipped : ∀ ε, 0 < ε → Q x ≤ r + min ε ((c - r) / 2) := by
    intro ε ε_pos
    set η := min ε ((c - r) / 2) * Real.exp (-((Lip + 1) * h)) with η_def
    have scaled : η * Real.exp ((Lip + 1) * h) = min ε ((c - r) / 2) := by
      rw [η_def, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have η_pos : 0 < η := mul_pos (lt_min ε_pos gap) (Real.exp_pos _)
    have small := perturbed η η_pos (by rw [scaled]; linarith [min_le_right ε ((c - r) / 2)])
      x inside
    have bump := mul_le_mul_of_nonneg_left (growth x inside) η_pos.le
    rw [scaled] at bump
    linarith
  have low : Q x < c := by
    have := clipped 1 one_pos
    linarith [min_le_right (1 : ℝ) ((c - r) / 2)]
  rw [← unclip x low]
  exact le_of_forall_pos_le_add fun ε ε_pos =>
    (clipped ε ε_pos).trans (by linarith [min_le_left ε ((c - r) / 2)])

/-- Linear slope polynomial `F - b y` with `F ≤ b r`: the constant barrier `r` traps `R`. -/
theorem trap_linear {F b r c t₀ h : ℝ} {R : ℝ → ℝ} (below : r < c) (positive : 0 < b)
    (gate : F ≤ b * r) (continuous : ContinuousOn R (Icc t₀ (t₀ + h))) (initial : R t₀ ≤ r)
    (slope_bound : ∀ x ∈ Ico t₀ (t₀ + h), R x < c → ∀ q, F - b * R x < q →
      ∃ᶠ z in 𝓝[>] x, slope R x z < q) :
    ∀ x ∈ Icc t₀ (t₀ + h), R x ≤ r :=
  trap_of_slope (P := fun y => F - b * y) (Lip := 0) below le_rfl continuous initial slope_bound
    (by show F - b * r ≤ 0; linarith)
    (fun y inside => by
      show F - b * y ≤ F - b * r + 0 * (y - r)
      nlinarith [inside.1])

/-- Quadratic slope polynomial `F - k2 y (ν - y)` with `F ≤ k2 r (ν - r)`: the constant
barrier `r` traps `R`, with one-sided Lipschitz constant `max 0 (k2 (2 c - ν))` on `[r, c]`. -/
theorem trap_quadratic {F k2 nu r c t₀ h : ℝ} {R : ℝ → ℝ} (below : r < c) (rate : 0 ≤ k2)
    (gate : F ≤ k2 * r * (nu - r)) (continuous : ContinuousOn R (Icc t₀ (t₀ + h)))
    (initial : R t₀ ≤ r)
    (slope_bound : ∀ x ∈ Ico t₀ (t₀ + h), R x < c → ∀ q, F - k2 * R x * (nu - R x) < q →
      ∃ᶠ z in 𝓝[>] x, slope R x z < q) :
    ∀ x ∈ Icc t₀ (t₀ + h), R x ≤ r :=
  trap_of_slope (P := fun y => F - k2 * y * (nu - y)) (Lip := max 0 (k2 * (2 * c - nu))) below
    (le_max_left _ _) continuous initial slope_bound
    (by show F - k2 * r * (nu - r) ≤ 0; linarith)
    (fun y inside => by
      show F - k2 * y * (nu - y) ≤ F - k2 * r * (nu - r) + max 0 (k2 * (2 * c - nu)) * (y - r)
      have gap : 0 ≤ y - r := sub_nonneg.mpr inside.1
      have expand : F - k2 * y * (nu - y) - (F - k2 * r * (nu - r)) =
          k2 * (y - r) * (y + r - nu) := by ring
      have first : k2 * (y - r) * (y + r - nu) ≤ k2 * (y - r) * (2 * c - nu) :=
        mul_le_mul_of_nonneg_left (by linarith [inside.2]) (mul_nonneg rate gap)
      have second : k2 * (2 * c - nu) * (y - r) ≤ max 0 (k2 * (2 * c - nu)) * (y - r) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) gap
      nlinarith)

/-! ### Transfer along pointwise equality -/

/-- A path transfers along pointwise equality on `[0, T]`. -/
theorem PathIn.congr {ρ T : ℝ} {L : Lengths} {v w : ℝ → Coeff} (pv : PathIn ρ L T v)
    (agree : ∀ s ∈ Icc 0 T, v s = w s) : PathIn ρ L T w := by
  obtain ⟨y, cy, ey⟩ := pv
  exact ⟨y, cy, fun s hs => (agree s hs).symm.trans (ey s hs)⟩

/-- A solution on `[0, T]` transfers along pointwise equality on `[0, T]`. -/
theorem Solves.congr {nu ρ M T : ℝ} {L : Lengths} {u0 : Coeff} {g v w : ℝ → Coeff}
    (sol : Solves nu ρ L M u0 g T v) (agree : ∀ s ∈ Icc 0 T, v s = w s) :
    Solves nu ρ L M u0 g T w := by
  refine ⟨PathIn.congr sol.1 agree, fun t ht => ?_⟩
  obtain ⟨r, m, s, b, e⟩ := sol.2 t ht
  rw [← agree t ht]
  refine ⟨r, m, s, b, ?_⟩
  rw [e]
  exact mild_congr ht.1 fun s hs => agree s ⟨hs.1, hs.2.trans ht.2⟩

/-- A solution on `[0, T]` restricts to `[0, T']` for `T' ≤ T`. -/
theorem Solves.mono {nu ρ M T T' : ℝ} {L : Lengths} {u0 : Coeff} {g v : ℝ → Coeff}
    (sol : Solves nu ρ L M u0 g T v) (order : T' ≤ T) : Solves nu ρ L M u0 g T' v :=
  ⟨PathIn.mono sol.1 order, fun t ht => sol.2 t ⟨ht.1, ht.2.trans order⟩⟩

/-- A solution in the ball of radius `M` whose norm stays below `K` solves in the ball of
radius `K`. -/
theorem Solves.ball {nu ρ M K T : ℝ} {L : Lengths} {u0 : Coeff} {g v : ℝ → Coeff}
    (sol : Solves nu ρ L M u0 g T v) (bound : ∀ t ∈ Icc 0 T, normRho ρ L (v t) ≤ K) :
    Solves nu ρ L K u0 g T v := by
  refine ⟨sol.1, fun t ht => ?_⟩
  obtain ⟨r, m, s, -, e⟩ := sol.2 t ht
  exact ⟨r, m, s, bound t ht, e⟩

/-! ### The half-line solution -/

/-- (C4) with ball `2 Kinf`, restart bound `Kinf` and kernel upper `1 / (8 Kinf)` holds for one
positive step, `δ = min (ν / (64 Kinf²)) (Kinf / (2 G + 1))`. -/
theorem step_constants {nu G Kinf : ℝ} (viscous : 0 < nu) (forcing : 0 ≤ G)
    (ceiling : 0 < Kinf) :
    ∃ δ, 0 < δ ∧ J nu δ ≤ 1 / (8 * Kinf) ∧
      Kinf + δ * G + 1 / (8 * Kinf) * (2 * Kinf) ^ 2 ≤ 2 * Kinf ∧
      2 * (2 * Kinf) * (1 / (8 * Kinf)) < 1 := by
  set δ := min (nu / (64 * Kinf ^ 2)) (Kinf / (2 * G + 1)) with δ_def
  have length : 0 < δ := lt_min (by positivity) (by positivity)
  have first : δ ≤ nu / (64 * Kinf ^ 2) := min_le_left _ _
  have second : δ ≤ Kinf / (2 * G + 1) := min_le_right _ _
  refine ⟨δ, length, ?_, ?_, ?_⟩
  · unfold J
    rw [Real.sqrt_le_left (by positivity)]
    have e_two : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have cross : δ * (64 * Kinf ^ 2) ≤ nu := (le_div_iff₀ (by positivity)).mp first
    rw [div_le_iff₀ (by positivity), div_pow, one_pow, mul_pow]
    rw [show (1 : ℝ) / (8 ^ 2 * Kinf ^ 2) * (Real.exp 1 * nu) =
      Real.exp 1 * nu / (64 * Kinf ^ 2) by ring]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right e_two viscous.le]
  · have cross : δ * (2 * G + 1) ≤ Kinf := (le_div_iff₀ (by positivity)).mp second
    have ball : 1 / (8 * Kinf) * (2 * Kinf) ^ 2 = Kinf / 2 := by field_simp; ring
    rw [ball]
    nlinarith
  · have : 2 * (2 * Kinf) * (1 / (8 * Kinf)) = 1 / 2 := by field_simp; ring
    rw [this]
    norm_num

/-- A uniform a priori bound `‖u t‖ ≤ Kinf` on partial solutions in the ball of radius
`2 Kinf` gives one path on the half-line solving on every `[0, T]` in the ball of radius
`Kinf`, unique on every `[0, T]` among continuous solenoidal mild solutions. -/
theorem solves_halfline {nu ρ G Kinf : ℝ} {L : Lengths} {u0 : Coeff} {g : ℝ → Coeff}
    (viscous : 0 < nu) (radius : 0 ≤ ρ) (finite : InX ρ L u0) (real : IsReal u0)
    (mean : MeanZero u0) (solenoidal : Solenoidal L u0) (ceiling : 0 < Kinf)
    (initial : normRho ρ L u0 ≤ Kinf) (source : ∀ T, 0 ≤ T → ForcingPath ρ L T G g)
    (bound : ∀ T, 0 ≤ T → ∀ u, Solves nu ρ L (2 * Kinf) u0 g T u →
      ∀ t ∈ Icc 0 T, normRho ρ L (u t) ≤ Kinf) :
    ∃ u : ℝ → Coeff, (∀ T, 0 ≤ T → Solves nu ρ L Kinf u0 g T u) ∧
      ∀ T, 0 ≤ T → ∀ v, PathIn ρ L T v → (∀ s ∈ Icc 0 T, Solenoidal L (v s)) →
        (∀ t ∈ Icc 0 T, v t = mild nu L u0 g v t) → ∀ t ∈ Icc 0 T, v t = u t := by
  have G_nonneg : 0 ≤ G :=
    (normRho_nonneg _ _ _).trans ((source 0 le_rfl).bound 0 ⟨le_rfl, le_rfl⟩)
  obtain ⟨δ, length, kernel, selfMap, contraction⟩ := step_constants viscous G_nonneg ceiling
  have node : ∀ n : ℕ, 0 ≤ (n : ℝ) * δ := fun n => mul_nonneg (Nat.cast_nonneg n) length.le
  have partial_ : ∀ n : ℕ, ∃ w, Solves nu ρ L Kinf u0 g (n * δ) w := fun n => by
    obtain ⟨w, sol, -⟩ := exists_through (n := n) (T := n * δ) viscous radius length rfl finite
      real mean solenoidal initial (source _ (node n)) kernel selfMap contraction
      fun k _ _ w sol => bound _ (node k) w sol _ ⟨node k, le_rfl⟩
    exact ⟨w, Solves.ball sol (bound _ (node n) w sol)⟩
  choose uN huN using partial_
  have agree : ∀ n m : ℕ, ∀ T, T ≤ n * δ → T ≤ m * δ → ∀ t ∈ Icc 0 T, uN n t = uN m t :=
    fun n m T hn hm => by
      have sn := Solves.mono (huN n) hn
      have sm := Solves.mono (huN m) hm
      exact unique_ambient viscous radius sn.1 sm.1 (fun s hs => (sn.2 s hs).2.2.1)
        (fun s hs => (sm.2 s hs).2.2.1) (fun s hs => (sn.2 s hs).2.2.2.2)
        (fun s hs => (sm.2 s hs).2.2.2.2)
  set u : ℝ → Coeff := fun t => uN ⌈t / δ⌉₊ t with u_def
  have cover : ∀ t, 0 ≤ t → t ≤ (⌈t / δ⌉₊ : ℝ) * δ := fun t _ =>
    (div_le_iff₀ length).mp (Nat.le_ceil _)
  have same : ∀ n : ℕ, ∀ t ∈ Icc 0 ((n : ℝ) * δ), uN n t = u t := fun n t ht =>
    agree n ⌈t / δ⌉₊ t ht.2 (cover t ht.1) t ⟨ht.1, le_rfl⟩
  have solves : ∀ T, 0 ≤ T → Solves nu ρ L Kinf u0 g T u := fun T hT => by
    obtain ⟨n, hn⟩ := exists_nat_ge (T / δ)
    have fit : T ≤ (n : ℝ) * δ := (div_le_iff₀ length).mp hn
    exact Solves.congr (Solves.mono (huN n) fit) fun s hs => same n s ⟨hs.1, hs.2.trans fit⟩
  refine ⟨u, solves, fun T hT v pv sv ev => ?_⟩
  have su := solves T hT
  exact unique_ambient viscous radius pv su.1 sv (fun s hs => (su.2 s hs).2.2.1) ev
    (fun s hs => (su.2 s hs).2.2.2.2)

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.Global.trap_of_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Global.trap_of_slope

/-- info: 'Navier.Stokes3Analytic.Global.trap_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Global.trap_linear

/-- info: 'Navier.Stokes3Analytic.Global.trap_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Global.trap_quadratic

/-- info: 'Navier.Stokes3Analytic.Global.PathIn.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Global.PathIn.congr

/-- info: 'Navier.Stokes3Analytic.Global.Solves.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Global.Solves.congr

/-- info: 'Navier.Stokes3Analytic.Global.Solves.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Global.Solves.mono

/-- info: 'Navier.Stokes3Analytic.Global.Solves.ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Global.Solves.ball

/-- info: 'Navier.Stokes3Analytic.Global.step_constants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Global.step_constants

/-- info: 'Navier.Stokes3Analytic.Global.solves_halfline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Global.solves_halfline

/-! ### Forced negative-moment trapping -/

section Trapping

open MeasureTheory Regularity Dissipation Moment Lattice
open scoped ENNReal

variable {Λ : AddSubgroup Mode}

/-- Triangle inequality for `massW`. -/
theorem massW_sub_le (ρ : ℝ) (L : Lengths) (a b : Coeff) :
    massW ρ L (a - b) ≤ massW ρ L a + massW ρ L b := by
  unfold massW
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun l => ?_
  rw [← ENNReal.ofReal_add (W_term_nonneg ρ L a l) (W_term_nonneg ρ L b l)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← add_div, ← mul_add]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (weight_pos ρ L l).le) (norm_nonneg _)

/-- `2 H ≤ A + Q` termwise in `ℝ≥0∞`, from `2 q ≤ 1 + q²`. -/
theorem two_moment_le (ρ : ℝ) (L : Lengths) (z : Coeff) :
    2 * moment ρ L z ≤ mass ρ L z + dissipation ρ L z := by
  rw [moment, mass, dissipation, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun l => ?_
  rw [← ENNReal.ofReal_add (term_nonneg ρ L z l) (dissipation_term_nonneg ρ L z l),
    show (2 : ℝ≥0∞) * ENNReal.ofReal (weight ρ L l * ‖kappa L l‖ * ‖z l‖) =
      ENNReal.ofReal (2 * (weight ρ L l * ‖kappa L l‖ * ‖z l‖)) by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_nonneg (mul_nonneg (weight_pos ρ L l).le (norm_nonneg (z l)))
    (sq_nonneg (‖kappa L l‖ - 1))
  nlinarith [this]

theorem aemeasurable_moment {ρ T x z : ℝ} {L : Lengths} {w : ℝ → Coeff}
    (cw : ∀ l, ContinuousOn (fun s => w s l) (Icc 0 T)) (hx : 0 ≤ x) (hz : z ≤ T) :
    AEMeasurable (fun r => moment ρ L (w r)) (volume.restrict (Ioc x z)) :=
  AEMeasurable.tsum fun l =>
    ((ENNReal.continuous_ofReal.comp_continuousOn
      (continuousOn_const.mul (cw l).norm)).mono
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc hx hz))).aemeasurable measurableSet_Ioc

/-- A solution on `[0, T]` has finite integrated first moment, from `2 H ≤ A + Q`, the ball
and `Error.dissipation_finite`. -/
theorem moment_finite {nu ρ T M G : ℝ} {L : Lengths} {u0 : Coeff} {g u : ℝ → Coeff}
    (viscous : 0 < nu) (radius : 0 ≤ ρ) (source : ForcingPath ρ L T G g)
    (sol : Solves nu ρ L M u0 g T u) : ∫⁻ r in Ioc 0 T, moment ρ L (u r) ≠ ∞ := by
  have finD := Error.dissipation_finite viscous radius source sol
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal M * volume (Ioc 0 T) +
    ∫⁻ r in Ioc 0 T, dissipation ρ L (u r)) (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top),
        finD⟩) ?_
  rw [← setLIntegral_const, ← lintegral_add_left measurable_const]
  refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
  have inside : r ∈ Icc 0 T := Ioc_subset_Icc_self hr
  calc moment ρ L (u r) ≤ 2 * moment ρ L (u r) := le_mul_of_one_le_left' (by norm_num)
    _ ≤ mass ρ L (u r) + dissipation ρ L (u r) := two_moment_le _ _ _
    _ ≤ ENNReal.ofReal M + dissipation ρ L (u r) := by
        gcongr
        rw [mass_eq (sol.1.inX inside)]
        exact ENNReal.ofReal_le_ofReal (sol.2 r inside).2.2.2.1

/-- Negative-moment heat-mass inequality for a mild solution on `0 ≤ s ≤ t ≤ δ`:
`W(u t) + ν ∫_s^t H(u) ≤ W(u s) + ∫_s^t W(g - B(u, u))` in `ℝ≥0∞`. The weights are
`w_l / |κ l|` and the rates `ν |κ l|²`, so the rate term is `ν H`. -/
theorem massW_bound {nu ρ δ : ℝ} {L : Lengths} {u0 : Coeff} {g u : ℝ → Coeff}
    (viscous : 0 ≤ nu) (pu : PathIn ρ L δ u)
    (cg : ∀ l, ContinuousOn (fun s => g s l) (Icc 0 δ))
    (cB : ∀ l, ContinuousOn (fun s => B L (u s) (u s) l) (Icc 0 δ))
    (eu : ∀ t ∈ Icc 0 δ, u t = mild nu L u0 g u t) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ δ) :
    massW ρ L (u t) + ∫⁻ r in Ioc s t, ENNReal.ofReal nu * moment ρ L (u r) ≤
      massW ρ L (u s) + ∫⁻ r in Ioc s t, massW ρ L (g r - B L (u r) (u r)) := by
  have sub : Icc s t ⊆ Icc 0 δ := Icc_subset_Icc hs ht
  have cn := continuousOn_source cg cB
  have main := Majorant.heat_mass_sum (ι := Mode) (s := s) (t := t)
    (w := fun l => weight ρ L l / ‖kappa L l‖) (a := fun l => nu * ‖kappa L l‖ ^ 2)
    (x := fun l r => ‖u r l‖) (n := fun l r => ‖g r l - B L (u r) (u r) l‖) (S := fun _ => ∅)
    (fun l => div_nonneg (weight_pos ρ L l).le (norm_nonneg _))
    (fun l => mul_nonneg viscous (sq_nonneg _)) hst
    (fun l => ((PathIn.continuousOn_coeff pu l).norm).mono sub)
    (fun l => ((cn l).mono (by rw [uIcc_of_le hst]; exact sub)).intervalIntegrable)
    (fun _ => countable_empty)
    (fun l r hr => (cn l).continuousAt
      (Icc_mem_nhds (by linarith [hr.1.1]) (by linarith [hr.1.2])))
    (fun l r _ => norm_nonneg _)
    (fun l r hr => (coeff_duhamel_inequality cg cB eu hs hr.1 (hr.2.trans ht) l).2)
  have weights : ∀ z : Coeff, massW ρ L z =
      ∑' l, ENNReal.ofReal (weight ρ L l / ‖kappa L l‖ * ‖z l‖) := fun z =>
    tsum_congr fun l => by rw [mul_div_right_comm]
  have rate : ∀ r, ENNReal.ofReal nu * moment ρ L (u r) =
      ∑' l, ENNReal.ofReal (weight ρ L l / ‖kappa L l‖ * (nu * ‖kappa L l‖ ^ 2) * ‖u r l‖) :=
    fun r => by
      rw [moment, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun l => ?_
      rw [← ENNReal.ofReal_mul viscous]
      congr 1
      by_cases zero : ‖kappa L l‖ = 0
      · simp [zero]
      · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff zero]
        ring
  simp only [rate, weights]
  exact main

/-- The real majorant from an `ℝ≥0∞` heat-mass inequality whose source carries a variable
coefficient `κ` against the same moment `Y` as the dissipation: where `κ ≤ ν` and
`P ≤ Y`, `X z ≤ X x + ∫_x^z (C - (ν - κ) P)`. The source constant `C` may make the integrand
negative, unlike `Error.error_integral_majorant_of`. -/
theorem real_majorant {nu C T x z : ℝ} {X κ P : ℝ → ℝ} {Y : ℝ → ℝ≥0∞}
    (viscous : 0 ≤ nu) (C0 : 0 ≤ C) (X0 : ∀ t ∈ Icc 0 T, 0 ≤ X t)
    (hκ : ContinuousOn κ (Icc 0 T)) (κ0 : ∀ t ∈ Icc 0 T, 0 ≤ κ t)
    (hP : ContinuousOn P (Icc 0 T)) (lower : ∀ t ∈ Icc 0 T, ENNReal.ofReal (P t) ≤ Y t)
    (hY : AEMeasurable Y (volume.restrict (Ioc 0 T))) (finite : ∫⁻ r in Ioc 0 T, Y r ≠ ∞)
    (hx : 0 ≤ x) (hxz : x ≤ z) (hz : z ≤ T)
    (bound : ENNReal.ofReal (X z) + ∫⁻ r in Ioc x z, ENNReal.ofReal nu * Y r ≤
      ENNReal.ofReal (X x) + ENNReal.ofReal (C * (z - x)) +
        ∫⁻ r in Ioc x z, ENNReal.ofReal (κ r) * Y r)
    (below : ∀ t ∈ Icc x z, κ t ≤ nu) :
    X z ≤ X x + ∫ τ in x..z, (C - (nu - κ τ) * P τ) := by
  have sub : Ioc x z ⊆ Ioc 0 T := Ioc_subset_Ioc hx hz
  have subI : Icc x z ⊆ Icc 0 T := Icc_subset_Icc hx hz
  have inner : Ioc x z ⊆ Icc 0 T := Ioc_subset_Icc_self.trans subI
  have hYμ : AEMeasurable Y (volume.restrict (Ioc x z)) :=
    hY.mono_measure (Measure.restrict_mono sub le_rfl)
  have finμ : ∫⁻ r in Ioc x z, Y r ≠ ∞ := ne_top_of_le_ne_top finite (lintegral_mono_set sub)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hκ
  have hκμ : AEMeasurable (fun r => ENNReal.ofReal (κ r)) (volume.restrict (Ioc x z)) :=
    (ENNReal.continuous_ofReal.comp_continuousOn (hκ.mono inner)).aemeasurable
      measurableSet_Ioc
  have hκYμ := hκμ.mul hYμ
  set A := ∫⁻ r in Ioc x z, ENNReal.ofReal nu * Y r with hA
  set Bk := ∫⁻ r in Ioc x z, ENNReal.ofReal (κ r) * Y r with hBk
  have fin_nu : A ≠ ∞ := by
    rw [hA, lintegral_const_mul'' _ hYμ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top finμ
  have fin_κ : Bk ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := K)) finμ) ?_
    rw [hBk, ← lintegral_const_mul'' _ hYμ]
    refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
    gcongr
    exact (Real.le_norm_self _).trans (hK r (inner hr))
  have real := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩, fin_κ⟩) bound
  have lhs : (ENNReal.ofReal (X z) + A).toReal = X z + A.toReal := by
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top fin_nu,
      ENNReal.toReal_ofReal (X0 z ⟨hx.trans hxz, hz⟩)]
  have rhs : (ENNReal.ofReal (X x) + ENNReal.ofReal (C * (z - x)) + Bk).toReal =
      X x + C * (z - x) + Bk.toReal := by
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.ofReal_ne_top⟩) fin_κ, ENNReal.toReal_add ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (X0 x ⟨hx, hxz.trans hz⟩),
      ENNReal.toReal_ofReal (mul_nonneg C0 (sub_nonneg.mpr hxz))]
  rw [lhs, rhs] at real
  have ae_fin : ∀ᵐ r ∂(volume.restrict (Ioc x z)), Y r < ∞ := ae_lt_top' hYμ finμ
  have eA : A.toReal = ∫ r in Ioc x z, nu * (Y r).toReal := by
    rw [hA, ← integral_toReal (hYμ.const_mul _)
      (ae_fin.mono fun r h => ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal viscous]
  have eB : Bk.toReal = ∫ r in Ioc x z, (ENNReal.ofReal (κ r) * Y r).toReal := by
    rw [hBk, integral_toReal hκYμ
      (ae_fin.mono fun r h => ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)]
  have iy := integrable_toReal_of_lintegral_ne_top hYμ finμ
  have iκ := integrable_toReal_of_lintegral_ne_top hκYμ fin_κ
  have iP : IntegrableOn (fun τ => C - (nu - κ τ) * P τ) (Ioc x z) :=
    (((continuousOn_const.sub ((continuousOn_const.sub hκ).mul hP)).mono
      subI).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have split : ∫ r in Ioc x z, (C - nu * (Y r).toReal + (ENNReal.ofReal (κ r) * Y r).toReal) =
      C * (z - x) - (∫ r in Ioc x z, nu * (Y r).toReal) +
        ∫ r in Ioc x z, (ENNReal.ofReal (κ r) * Y r).toReal := by
    have i1 : Integrable (fun r => C - nu * (Y r).toReal) (volume.restrict (Ioc x z)) :=
      (integrable_const C).sub (iy.const_mul nu)
    rw [integral_add i1 iκ,
      integral_sub (integrable_const C) (iy.const_mul nu), setIntegral_const,
      Real.volume_real_Ioc_of_le hxz, smul_eq_mul, mul_comm]
  have compare : ∫ r in Ioc x z, (C - nu * (Y r).toReal + (ENNReal.ofReal (κ r) * Y r).toReal) ≤
      ∫ r in Ioc x z, (C - (nu - κ r) * P r) := by
    refine setIntegral_mono_ae_restrict (((integrable_const C).sub (iy.const_mul nu)).add iκ)
      iP ?_
    filter_upwards [ae_fin, ae_restrict_mem measurableSet_Ioc] with r fin hr
    have rI := inner hr
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (κ0 r rI)]
    have Py : P r ≤ (Y r).toReal := (ENNReal.ofReal_le_iff_le_toReal fin.ne).mp (lower r rI)
    have gapκ : 0 ≤ nu - κ r := sub_nonneg.mpr (below r (Ioc_subset_Icc_self hr))
    nlinarith [mul_le_mul_of_nonneg_left Py gapκ]
  rw [intervalIntegral.integral_of_le hxz]
  linarith

/-- `W ∘ u` is continuous along a supported mean-zero path: `W` is `1 / k0`-Lipschitz in the
weighted norm on a lattice with gap `k0`. -/
theorem continuousOn_W {ρ k0 T : ℝ} {L : Lengths} {u : ℝ → Coeff} (pu : PathIn ρ L T u)
    (su : ∀ t ∈ Icc 0 T, Supported Λ (u t)) (mu : ∀ t ∈ Icc 0 T, MeanZero (u t))
    (gap : ∀ l ∈ Λ, l ≠ 0 → k0 ≤ ‖kappa L l‖) (positive : 0 < k0) :
    ContinuousOn (fun t => W ρ L (u t)) (Icc 0 T) := by
  intro t ht
  have cl := PathIn.continuousOn_lift pu t ht
  rw [Metric.continuousWithinAt_iff] at cl ⊢
  intro ε hε
  obtain ⟨δ, hδ, close⟩ := cl (ε * k0) (mul_pos hε positive)
  refine ⟨δ, hδ, fun {s} hs d => ?_⟩
  have fs := pu.inX hs
  have ft := pu.inX ht
  have lip := (abs_W_sub_le (inW_of_inX (su s hs) (mu s hs) gap positive fs)
    (inW_of_inX (su t ht) (mu t ht) gap positive ft)).trans
    (W_sub_le (su s hs) (su t ht) (mu s hs) (mu t ht) gap positive fs ft)
  have near := close hs d
  rw [dist_lift fs ft] at near
  rw [Real.dist_eq]
  calc _ ≤ _ := lip
    _ < ε := by rw [div_lt_iff₀ positive]; exact near

/-- Along a solution with constant forcing on a lattice with gap `k0`,
`0 < r < ν`, `W(g) ≤ F_W ≤ k0² r (ν - r)` and `W(u0) ≤ r` trap `W(u t) ≤ r` on `[0, T]`. -/
theorem trap_W {nu ρ k0 r M T FW : ℝ} {L : Lengths} {u0 g0 : Coeff} {u : ℝ → Coeff}
    (viscous : 0 < nu) (radius : 0 ≤ ρ) (positive : 0 < k0)
    (gap : ∀ l ∈ Λ, l ≠ 0 → k0 ≤ ‖kappa L l‖) (support : Supported Λ u0)
    (gfinite : InX ρ L g0) (greal : IsReal g0) (gmean : MeanZero g0)
    (gsolenoidal : Solenoidal L g0) (gsupport : Supported Λ g0) (forcingW : W ρ L g0 ≤ FW)
    (sol : Solves nu ρ L M u0 (fun _ => g0) T u) (initial : W ρ L u0 ≤ r)
    (viscousMargin : r < nu) (trap : FW ≤ k0 ^ 2 * r * (nu - r)) :
    ∀ t ∈ Icc 0 T, W ρ L (u t) ≤ r := by
  rcases lt_or_ge T 0 with negative | hT
  · exact fun t ht => absurd (ht.1.trans ht.2) (not_le.mpr negative)
  have su := solves_supported viscous radius sol support fun _ _ => gsupport
  have fu : ∀ t ∈ Icc 0 T, InX ρ L (u t) := fun t ht => sol.1.inX ht
  have mu : ∀ t ∈ Icc 0 T, MeanZero (u t) := fun t ht => (sol.2 t ht).2.1
  have sl : ∀ t ∈ Icc 0 T, Solenoidal L (u t) := fun t ht => (sol.2 t ht).2.2.1
  have eu : ∀ t ∈ Icc 0 T, u t = mild nu L u0 (fun _ => g0) u t := fun t ht =>
    (sol.2 t ht).2.2.2.2
  have wu : ∀ t ∈ Icc 0 T, InW ρ L (u t) := fun t ht =>
    inW_of_inX (su t ht) (mu t ht) gap positive (fu t ht)
  have cont := continuousOn_W sol.1 su mu gap positive
  obtain ⟨Mu, adm⟩ := Error.exists_admissible radius sol.1 sl
  have FW0 : 0 ≤ FW := (W_nonneg ρ L g0).trans forcingW
  have source : ForcingPath ρ L T (normRho ρ L g0) fun _ => g0 :=
    ForcingPath.const gfinite greal gmean gsolenoidal le_rfl
  have finH := moment_finite viscous radius source sol
  have hY : AEMeasurable (fun r => moment ρ L (u r)) (volume.restrict (Ioc 0 T)) :=
    aemeasurable_moment (PathIn.continuousOn_coeff sol.1) le_rfl le_rfl
  have bound : ∀ x z, 0 ≤ x → x ≤ z → z ≤ T →
      ENNReal.ofReal (W ρ L (u z)) + ∫⁻ r in Ioc x z, ENNReal.ofReal nu * moment ρ L (u r) ≤
        ENNReal.ofReal (W ρ L (u x)) + ENNReal.ofReal (FW * (z - x)) +
          ∫⁻ r in Ioc x z, ENNReal.ofReal (W ρ L (u r)) * moment ρ L (u r) := by
    intro x z hx hxz hz
    have heat := massW_bound (ρ := ρ) (δ := T) (L := L) (u0 := u0) (g := fun _ => g0) (u := u)
      viscous.le sol.1 (fun _ => continuousOn_const) adm.continuousOn_B eu hx hxz hz
    rw [massW_eq (wu z ⟨hx.trans hxz, hz⟩), massW_eq (wu x ⟨hx, hxz.trans hz⟩)] at heat
    refine heat.trans ?_
    rw [add_assoc]
    refine add_le_add le_rfl ?_
    rw [show ENNReal.ofReal (FW * (z - x)) = ∫⁻ _ in Ioc x z, ENNReal.ofReal FW by
      rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul FW0],
      ← lintegral_add_left measurable_const]
    refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
    have inside : r ∈ Icc 0 T := ⟨hx.trans hr.1.le, hr.2.trans hz⟩
    calc _ ≤ massW ρ L g0 + massW ρ L (B L (u r) (u r)) := massW_sub_le _ _ _ _
      _ ≤ ENNReal.ofReal FW + ENNReal.ofReal (W ρ L (u r)) * moment ρ L (u r) := by
        gcongr
        · rw [massW_eq (inW_of_inX gsupport gmean gap positive gfinite)]
          exact ENNReal.ofReal_le_ofReal forcingW
        · calc massW ρ L (B L (u r) (u r)) ≤ mass ρ L (u r) * mass ρ L (u r) :=
                massW_B_le radius (sl r inside)
            _ = mass ρ L (u r) ^ 2 := (sq _).symm
            _ ≤ massW ρ L (u r) * moment ρ L (u r) := mass_sq_le (mu r inside)
            _ = _ := by rw [massW_eq (wu r inside)]
  have majorant : ∀ x z, 0 ≤ x → x ≤ z → z ≤ T → (∀ t ∈ Icc x z, W ρ L (u t) ≤ nu) →
      W ρ L (u z) ≤ W ρ L (u x) +
        ∫ τ in x..z, (FW - (nu - W ρ L (u τ)) * (k0 ^ 2 * W ρ L (u τ))) :=
    fun x z hx hxz hz below => real_majorant (X := fun t => W ρ L (u t))
      (κ := fun t => W ρ L (u t)) (P := fun t => k0 ^ 2 * W ρ L (u t))
      (Y := fun t => moment ρ L (u t)) viscous.le FW0 (fun t _ => W_nonneg ρ L (u t)) cont
      (fun t _ => W_nonneg ρ L (u t)) (continuousOn_const.mul cont)
      (fun t ht => by
        rw [ENNReal.ofReal_mul (sq_nonneg k0), ← massW_eq (wu t ht)]
        exact gap_massW_le_moment (su t ht) (mu t ht) gap positive)
      hY finH hx hxz hz (bound x z hx hxz hz) below
  have dini : ∀ x ∈ Ico 0 (0 + T), W ρ L (u x) < nu → ∀ q,
      FW - k0 ^ 2 * W ρ L (u x) * (nu - W ρ L (u x)) < q →
        ∃ᶠ z in 𝓝[>] x, slope (fun t => W ρ L (u t)) x z < q := by
    intro x hx low q hq
    rw [zero_add] at hx
    have within : ContinuousWithinAt (fun t => W ρ L (u t)) (Icc x T) x :=
      (cont x (Ico_subset_Icc_self hx)).mono (Icc_subset_Icc_left hx.1)
    rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsGE hx.2] at within
    obtain ⟨b, hxb, hb⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (within (Iio_mem_nhds low))
    have hxb' : x < min b T := lt_min hxb hx.2
    have below : ∀ t ∈ Icc x (min b T), W ρ L (u t) ≤ nu := fun t ht =>
      (show W ρ L (u t) < nu from hb ⟨ht.1, ht.2.trans (min_le_left _ _)⟩).le
    have sb := Majorant.slope_bound_of_integral
      (F := fun y => FW - (nu - y) * (k0 ^ 2 * y)) (R := fun t => W ρ L (u t))
      (a := x) (b := min b T) (by fun_prop)
      (cont.mono (Icc_subset_Icc hx.1 (min_le_right _ _)))
      (fun x' hx' z hz => majorant x' z (hx.1.trans hx'.1) hz.1 (hz.2.trans (min_le_right _ _))
        fun t ht => below t ⟨hx'.1.trans ht.1, ht.2.trans hz.2⟩)
    refine sb x ⟨le_rfl, hxb'⟩ q ?_
    show FW - (nu - W ρ L (u x)) * (k0 ^ 2 * W ρ L (u x)) < q
    linarith [show FW - (nu - W ρ L (u x)) * (k0 ^ 2 * W ρ L (u x)) =
      FW - k0 ^ 2 * W ρ L (u x) * (nu - W ρ L (u x)) by ring]
  have initial0 : W ρ L (u 0) ≤ r := by
    rw [eu 0 ⟨le_rfl, hT⟩, mild_zero]
    exact initial
  have result := trap_quadratic (F := FW) (k2 := k0 ^ 2) (nu := nu) (r := r) (c := nu)
    (t₀ := 0) (h := T) (R := fun t => W ρ L (u t)) viscousMargin (sq_nonneg k0) trap
    (by rw [zero_add]; exact cont) initial0 dini
  exact fun t ht => result t (by rwa [zero_add])

/-- Once `W(u) ≤ r < ν` on `[0, T]`, the weighted norm obeys
`A' ≤ G - b A` with `b = (ν - r) k0²` in integral form, so `A(u t) ≤ max K (G / b)`. -/
theorem decay_A {nu ρ k0 r M T G K : ℝ} {L : Lengths} {u0 g0 : Coeff} {u : ℝ → Coeff}
    (viscous : 0 < nu) (radius : 0 ≤ ρ) (positive : 0 < k0)
    (gap : ∀ l ∈ Λ, l ≠ 0 → k0 ≤ ‖kappa L l‖) (support : Supported Λ u0)
    (gfinite : InX ρ L g0) (greal : IsReal g0) (gmean : MeanZero g0)
    (gsolenoidal : Solenoidal L g0) (gsupport : Supported Λ g0) (forcingA : normRho ρ L g0 ≤ G)
    (sol : Solves nu ρ L M u0 (fun _ => g0) T u) (initial : normRho ρ L u0 ≤ K)
    (r_nonneg : 0 ≤ r) (viscousMargin : r < nu) (wtrap : ∀ t ∈ Icc 0 T, W ρ L (u t) ≤ r) :
    ∀ t ∈ Icc 0 T, normRho ρ L (u t) ≤ max K (G / ((nu - r) * k0 ^ 2)) := by
  rcases lt_or_ge T 0 with negative | hT
  · exact fun t ht => absurd (ht.1.trans ht.2) (not_le.mpr negative)
  have su := solves_supported viscous radius sol support fun _ _ => gsupport
  have fu : ∀ t ∈ Icc 0 T, InX ρ L (u t) := fun t ht => sol.1.inX ht
  have mu : ∀ t ∈ Icc 0 T, MeanZero (u t) := fun t ht => (sol.2 t ht).2.1
  have sl : ∀ t ∈ Icc 0 T, Solenoidal L (u t) := fun t ht => (sol.2 t ht).2.2.1
  have eu : ∀ t ∈ Icc 0 T, u t = mild nu L u0 (fun _ => g0) u t := fun t ht =>
    (sol.2 t ht).2.2.2.2
  have wu : ∀ t ∈ Icc 0 T, InW ρ L (u t) := fun t ht =>
    inW_of_inX (su t ht) (mu t ht) gap positive (fu t ht)
  have cont : ContinuousOn (fun t => normRho ρ L (u t)) (Icc 0 T) :=
    (continuous_norm.comp_continuousOn (PathIn.continuousOn_lift sol.1)).congr fun t ht =>
      (norm_lift (fu t ht)).symm
  obtain ⟨Mu, adm⟩ := Error.exists_admissible radius sol.1 sl
  have G0 : 0 ≤ G := (normRho_nonneg ρ L g0).trans forcingA
  have source : ForcingPath ρ L T G fun _ => g0 :=
    ForcingPath.const gfinite greal gmean gsolenoidal forcingA
  have finD := Error.dissipation_finite viscous radius source sol
  have hY : AEMeasurable (fun r => dissipation ρ L (u r)) (volume.restrict (Ioc 0 T)) :=
    Error.aemeasurable_dissipation (PathIn.continuousOn_coeff sol.1) le_rfl le_rfl
  have bound : ∀ x z, 0 ≤ x → x ≤ z → z ≤ T →
      ENNReal.ofReal (normRho ρ L (u z)) +
          ∫⁻ r in Ioc x z, ENNReal.ofReal nu * dissipation ρ L (u r) ≤
        ENNReal.ofReal (normRho ρ L (u x)) + ENNReal.ofReal (G * (z - x)) +
          ∫⁻ r' in Ioc x z, ENNReal.ofReal r * dissipation ρ L (u r') := by
    intro x z hx hxz hz
    have heat := dissipation_bound (ρ := ρ) (δ := T) (L := L) (u0 := u0) (g := fun _ => g0)
      (u := u) viscous.le sol.1 (fun _ => continuousOn_const) adm.continuousOn_B eu hx hxz hz
    rw [mass_eq (fu z ⟨hx.trans hxz, hz⟩), mass_eq (fu x ⟨hx, hxz.trans hz⟩)] at heat
    refine heat.trans ?_
    rw [add_assoc]
    refine add_le_add le_rfl ?_
    rw [show ENNReal.ofReal (G * (z - x)) = ∫⁻ _ in Ioc x z, ENNReal.ofReal G by
      rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul G0],
      ← lintegral_add_left measurable_const]
    refine setLIntegral_mono' measurableSet_Ioc fun r' hr => ?_
    have inside : r' ∈ Icc 0 T := ⟨hx.trans hr.1.le, hr.2.trans hz⟩
    calc _ ≤ mass ρ L g0 + mass ρ L (B L (u r') (u r')) := mass_sub_le _ _ _ _
      _ ≤ ENNReal.ofReal G + ENNReal.ofReal r * dissipation ρ L (u r') := by
        gcongr
        · rw [mass_eq gfinite]
          exact ENNReal.ofReal_le_ofReal forcingA
        · calc mass ρ L (B L (u r') (u r')) ≤ mass ρ L (u r') * moment ρ L (u r') :=
                mass_B_le radius (fu r' inside)
            _ ≤ massW ρ L (u r') * dissipation ρ L (u r') := mass_mul_moment_le (mu r' inside)
            _ ≤ _ := by
                rw [massW_eq (wu r' inside)]
                gcongr
                exact wtrap r' inside
  have majorant : ∀ x ∈ Icc 0 T, ∀ z ∈ Icc x T, normRho ρ L (u z) ≤ normRho ρ L (u x) +
      ∫ τ in x..z, (G - (nu - r) * (k0 ^ 2 * normRho ρ L (u τ))) :=
    fun x hx z hz => real_majorant (X := fun t => normRho ρ L (u t)) (κ := fun _ => r)
      (P := fun t => k0 ^ 2 * normRho ρ L (u t)) (Y := fun t => dissipation ρ L (u t))
      viscous.le G0 (fun t _ => normRho_nonneg ρ L (u t)) continuousOn_const
      (fun _ _ => r_nonneg) (continuousOn_const.mul cont)
      (fun t ht => by
        rw [ENNReal.ofReal_mul (sq_nonneg k0), ← mass_eq (fu t ht)]
        exact gap_mass_le_dissipation (su t ht) (mu t ht) gap positive)
      hY finD hx.1 hz.1 hz.2 (bound x z hx.1 hz.1 hz.2) fun _ _ => viscousMargin.le
  have b_pos : 0 < (nu - r) * k0 ^ 2 := mul_pos (sub_pos.mpr viscousMargin) (pow_pos positive 2)
  have sb := Majorant.slope_bound_of_integral (F := fun y => G - (nu - r) * (k0 ^ 2 * y))
    (R := fun t => normRho ρ L (u t)) (by fun_prop) cont majorant
  have initial0 : normRho ρ L (u 0) ≤ max K (G / ((nu - r) * k0 ^ 2)) := by
    rw [eu 0 ⟨le_rfl, hT⟩, mild_zero]
    exact initial.trans (le_max_left _ _)
  have gate : G ≤ (nu - r) * k0 ^ 2 * max K (G / ((nu - r) * k0 ^ 2)) := by
    rw [mul_comm]
    exact (div_le_iff₀ b_pos).mp (le_max_right _ _)
  have result := trap_linear (F := G) (b := (nu - r) * k0 ^ 2)
    (r := max K (G / ((nu - r) * k0 ^ 2))) (c := max K (G / ((nu - r) * k0 ^ 2)) + 1)
    (t₀ := 0) (h := T) (R := fun t => normRho ρ L (u t)) (by linarith) b_pos gate
    (by rw [zero_add]; exact cont) initial0 (fun x hx _ q hq => by
      rw [zero_add] at hx
      refine sb x hx q ?_
      show G - (nu - r) * (k0 ^ 2 * normRho ρ L (u x)) < q
      linarith [show G - (nu - r) * (k0 ^ 2 * normRho ρ L (u x)) =
        G - (nu - r) * k0 ^ 2 * normRho ρ L (u x) by ring])
  exact fun t ht => result t (by rwa [zero_add])

/-- Forced negative-moment trapping. On a lattice with gap `k0`, a terminal state
with `A(u_T) ≤ K`, `W(u_T) ≤ r` and a constant force with `A(g) ≤ G`, `W(g) ≤ F_W` under
`0 < r < ν` and `F_W ≤ k0² r (ν - r)` give one half-line mild solution, in the ball of radius
`Kinf` on every `[0, T]` whenever `K ≤ Kinf` and `G ≤ (ν - r) k0² Kinf`, with `W(u t) ≤ r`,
unique on every `[0, T]` among continuous solenoidal mild solutions. `0 < Kinf` is assumed,
since `K = G = 0` is allowed. -/
theorem global_from_terminal_wtrap {nu ρ k0 r K Kinf G FW : ℝ} {L : Lengths}
    {uT g0 : Coeff} (viscous : 0 < nu) (radius : 0 ≤ ρ) (positive : 0 < k0)
    (gap : ∀ l ∈ Λ, l ≠ 0 → k0 ≤ ‖kappa L l‖)
    (finite : InX ρ L uT) (real : IsReal uT) (mean : MeanZero uT) (solenoidal : Solenoidal L uT)
    (support : Supported Λ uT)
    (gfinite : InX ρ L g0) (greal : IsReal g0) (gmean : MeanZero g0)
    (gsolenoidal : Solenoidal L g0) (gsupport : Supported Λ g0)
    (forcingA : normRho ρ L g0 ≤ G) (forcingW : W ρ L g0 ≤ FW)
    (terminalA : normRho ρ L uT ≤ K) (terminalW : W ρ L uT ≤ r)
    (r_pos : 0 < r) (viscousMargin : r < nu) (trap : FW ≤ k0 ^ 2 * r * (nu - r))
    (ceiling0 : K ≤ Kinf) (ceilingForce : G ≤ (nu - r) * k0 ^ 2 * Kinf)
    (ceiling_pos : 0 < Kinf) :
    ∃ u : ℝ → Coeff, (∀ T, 0 ≤ T → Solves nu ρ L Kinf uT (fun _ => g0) T u) ∧
      (∀ t, 0 ≤ t → W ρ L (u t) ≤ r) ∧
      ∀ T, 0 ≤ T → ∀ v, PathIn ρ L T v → (∀ s ∈ Icc 0 T, Solenoidal L (v s)) →
        (∀ t ∈ Icc 0 T, v t = mild nu L uT (fun _ => g0) v t) → ∀ t ∈ Icc 0 T, v t = u t := by
  have b_pos : 0 < (nu - r) * k0 ^ 2 := mul_pos (sub_pos.mpr viscousMargin) (pow_pos positive 2)
  have ceiling : max K (G / ((nu - r) * k0 ^ 2)) ≤ Kinf :=
    max_le ceiling0 ((div_le_iff₀ b_pos).mpr (by rw [mul_comm Kinf]; exact ceilingForce))
  have wtrap : ∀ {M T} {v : ℝ → Coeff}, Solves nu ρ L M uT (fun _ => g0) T v →
      ∀ t ∈ Icc 0 T, W ρ L (v t) ≤ r := fun sol =>
    trap_W viscous radius positive gap support gfinite greal gmean gsolenoidal gsupport
      forcingW sol terminalW viscousMargin trap
  obtain ⟨u, solves, unique⟩ := solves_halfline viscous radius finite real mean solenoidal
    ceiling_pos (terminalA.trans ceiling0)
    (fun _ _ => ForcingPath.const gfinite greal gmean gsolenoidal forcingA)
    fun _ _ v sol t ht => (decay_A viscous radius positive gap support gfinite greal gmean
      gsolenoidal gsupport forcingA sol terminalA r_pos.le viscousMargin (wtrap sol) t ht).trans
      ceiling
  exact ⟨u, solves, fun t ht => wtrap (solves t ht) t ⟨ht, le_rfl⟩, unique⟩

/-- The full torus has `Λ = ⊤` with gap `2π` over the longest side. -/
theorem global_from_terminal_wtrap_full {nu ρ r K Kinf G FW : ℝ} {L : Lengths}
    {uT g0 : Coeff} (viscous : 0 < nu) (radius : 0 ≤ ρ)
    (finite : InX ρ L uT) (real : IsReal uT) (mean : MeanZero uT) (solenoidal : Solenoidal L uT)
    (gfinite : InX ρ L g0) (greal : IsReal g0) (gmean : MeanZero g0)
    (gsolenoidal : Solenoidal L g0)
    (forcingA : normRho ρ L g0 ≤ G) (forcingW : W ρ L g0 ≤ FW)
    (terminalA : normRho ρ L uT ≤ K) (terminalW : W ρ L uT ≤ r)
    (r_pos : 0 < r) (viscousMargin : r < nu)
    (trap : FW ≤ (2 * Real.pi / max (L.L 0) (max (L.L 1) (L.L 2))) ^ 2 * r * (nu - r))
    (ceiling0 : K ≤ Kinf)
    (ceilingForce : G ≤ (nu - r) * (2 * Real.pi / max (L.L 0) (max (L.L 1) (L.L 2))) ^ 2 * Kinf)
    (ceiling_pos : 0 < Kinf) :
    ∃ u : ℝ → Coeff, (∀ T, 0 ≤ T → Solves nu ρ L Kinf uT (fun _ => g0) T u) ∧
      (∀ t, 0 ≤ t → W ρ L (u t) ≤ r) ∧
      ∀ T, 0 ≤ T → ∀ v, PathIn ρ L T v → (∀ s ∈ Icc 0 T, Solenoidal L (v s)) →
        (∀ t ∈ Icc 0 T, v t = mild nu L uT (fun _ => g0) v t) → ∀ t ∈ Icc 0 T, v t = u t :=
  global_from_terminal_wtrap (Λ := ⊤) viscous radius
    (div_pos (by positivity) (lt_max_of_lt_left (L.positive 0))) (fun _ _ hl => gap_full L hl)
    finite real mean solenoidal (supported_top uT) gfinite greal gmean gsolenoidal
    (supported_top g0) forcingA forcingW terminalA terminalW r_pos viscousMargin trap ceiling0
    ceilingForce ceiling_pos

/-- The trap for the scaled module problem `ε U`, `ε g` with `ε = 1/21` uses `ν = 1/20`,
`ρ = 1/50`, gap `3979350/10^6`, `r = ν/2`, `K∞ = 3/25`. The gate margins are about four
percent. -/
theorem global_scaled_module {L : Lengths} {uT g0 : Coeff}
    (gap : ∀ l ∈ Λ, l ≠ 0 → 3979350 / 10 ^ 6 ≤ ‖kappa L l‖)
    (finite : InX (1/50) L uT) (real : IsReal uT) (mean : MeanZero uT)
    (solenoidal : Solenoidal L uT) (support : Supported Λ uT)
    (gfinite : InX (1/50) L g0) (greal : IsReal g0) (gmean : MeanZero g0)
    (gsolenoidal : Solenoidal L g0) (gsupport : Supported Λ g0)
    (forcingA : normRho (1/50) L g0 ≤ 1923 / 42000)
    (forcingW : W (1/50) L g0 ≤ 39903 / 4200000)
    (terminalA : normRho (1/50) L uT ≤ 41177 / 10 ^ 6) (terminalW : W (1/50) L uT ≤ 1 / 100) :
    ∃ u : ℝ → Coeff, (∀ T, 0 ≤ T → Solves (1/20) (1/50) L (3/25) uT (fun _ => g0) T u) ∧
      (∀ t, 0 ≤ t → W (1/50) L (u t) ≤ 1/40) ∧
      ∀ T, 0 ≤ T → ∀ v, PathIn (1/50) L T v → (∀ s ∈ Icc 0 T, Solenoidal L (v s)) →
        (∀ t ∈ Icc 0 T, v t = mild (1/20) L uT (fun _ => g0) v t) →
          ∀ t ∈ Icc 0 T, v t = u t :=
  global_from_terminal_wtrap (k0 := 3979350 / 10 ^ 6) (K := 41177 / 10 ^ 6)
    (G := 1923 / 42000) (FW := 39903 / 4200000) (by norm_num) (by norm_num) (by norm_num) gap
    finite real mean solenoidal support gfinite greal gmean gsolenoidal gsupport forcingA
    forcingW terminalA (terminalW.trans (by norm_num)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Trapping

/-! ### Axiom guards of the trap -/

/-- info: 'Navier.Stokes3Analytic.Global.massW_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Global.massW_sub_le

/-- info: 'Navier.Stokes3Analytic.Global.two_moment_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Global.two_moment_le

/-- info: 'Navier.Stokes3Analytic.Global.aemeasurable_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Global.aemeasurable_moment

/-- info: 'Navier.Stokes3Analytic.Global.moment_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Global.moment_finite

/-- info: 'Navier.Stokes3Analytic.Global.massW_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Global.massW_bound

/-- info: 'Navier.Stokes3Analytic.Global.real_majorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Global.real_majorant

/-- info: 'Navier.Stokes3Analytic.Global.continuousOn_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Global.continuousOn_W

/-- info: 'Navier.Stokes3Analytic.Global.trap_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Global.trap_W

/-- info: 'Navier.Stokes3Analytic.Global.decay_A' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Global.decay_A

/-- info: 'Navier.Stokes3Analytic.Global.global_from_terminal_wtrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Global.global_from_terminal_wtrap

/-- info: 'Navier.Stokes3Analytic.Global.global_from_terminal_wtrap_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Global.global_from_terminal_wtrap_full

/-- info: 'Navier.Stokes3Analytic.Global.global_scaled_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Global.global_scaled_module

end Navier.Stokes3Analytic.Global
