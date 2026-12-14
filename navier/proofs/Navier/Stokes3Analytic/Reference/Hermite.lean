import Navier.Stokes3Analytic.Reference.FinitePath

/-! Exact cubic interpolation and a global C1 realization.

Slopes are physical-time derivatives. The normalized cell variable is in
`[-1,1]`, so differentiation costs `2/h`. The spline uses squared/cubed
positive parts; matching values and slopes makes its restriction exactly
the original cell polynomial, without a choice of cell at shared nodes.
-/

namespace Navier.Stokes3Analytic.Reference.Hermite

open Set Filter Topology Asymptotics

structure Cubic where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ

namespace Cubic

def eval (p : Cubic) (t : ℝ) : ℝ := p.c0 + p.c1 * t + p.c2 * t ^ 2 + p.c3 * t ^ 3

def rate (p : Cubic) (t : ℝ) : ℝ := p.c1 + 2 * p.c2 * t + 3 * p.c3 * t ^ 2

theorem hasDerivAt_eval (p : Cubic) (t : ℝ) : HasDerivAt p.eval (p.rate t) t := by
  have derivative :=
    (((hasDerivAt_const t p.c0).fun_add ((hasDerivAt_id' t).const_mul p.c1)).fun_add
      (((hasDerivAt_id' t).pow 2).const_mul p.c2)).fun_add
        (((hasDerivAt_id' t).pow 3).const_mul p.c3)
  exact derivative.congr_deriv (by norm_num [rate]; ring)

theorem continuous_eval (p : Cubic) : Continuous p.eval :=
  continuous_iff_continuousAt.mpr fun t => (p.hasDerivAt_eval t).continuousAt

theorem continuous_rate (p : Cubic) : Continuous p.rate := by
  unfold rate
  exact (continuous_const.add (continuous_const.mul continuous_id)).add
    (continuous_const.mul (continuous_id.pow 2))

/-- Difference coefficients in powers of `(t-a)`, after matching value/rate. -/
def jump2 (p q : Cubic) (a : ℝ) : ℝ := q.c2 - p.c2 + 3 * a * (q.c3 - p.c3)

def jump3 (p q : Cubic) : ℝ := q.c3 - p.c3

theorem eval_difference {p q : Cubic} {a : ℝ} (value : p.eval a = q.eval a)
    (slope : p.rate a = q.rate a) (t : ℝ) :
    q.eval t - p.eval t = jump2 p q a * (t - a) ^ 2 + jump3 p q * (t - a) ^ 3 := by
  have identity : q.eval t - p.eval t = q.eval a - p.eval a +
      (q.rate a - p.rate a) * (t - a) + jump2 p q a * (t - a) ^ 2 +
      jump3 p q * (t - a) ^ 3 := by
    unfold eval rate jump2 jump3
    ring
  have value0 : q.eval a - p.eval a = 0 := by rw [value, sub_self]
  have slope0 : q.rate a - p.rate a = 0 := by rw [slope, sub_self]
  simpa [value0, slope0] using identity

theorem rate_difference {p q : Cubic} {a : ℝ} (slope : p.rate a = q.rate a) (t : ℝ) :
    q.rate t - p.rate t = 2 * jump2 p q a * (t - a) +
      3 * jump3 p q * (t - a) ^ 2 := by
  have identity : q.rate t - p.rate t = q.rate a - p.rate a +
      2 * jump2 p q a * (t - a) + 3 * jump3 p q * (t - a) ^ 2 := by
    unfold rate jump2 jump3
    ring
  have slope0 : q.rate a - p.rate a = 0 := by rw [slope, sub_self]
  simpa [slope0] using identity

end Cubic

/-- The literal normalized Hermite table applied to `(y,z,h*dy,h*dz)`. -/
noncomputable def «local» (h y z dy dz : ℝ) : Cubic where
  c0 := (y + z) / 2 + h * (dy - dz) / 8
  c1 := 3 * (z - y) / 4 - h * (dy + dz) / 8
  c2 := h * (dz - dy) / 8
  c3 := (y - z) / 4 + h * (dy + dz) / 8

theorem local_left (h y z dy dz : ℝ) : («local» h y z dy dz).eval (-1) = y := by
  unfold «local» Cubic.eval
  ring

theorem local_right (h y z dy dz : ℝ) : («local» h y z dy dz).eval 1 = z := by
  unfold «local» Cubic.eval
  ring

theorem local_rate_left (h y z dy dz : ℝ) : («local» h y z dy dz).rate (-1) = h * dy / 2 := by
  unfold «local» Cubic.rate
  ring

theorem local_rate_right (h y z dy dz : ℝ) : («local» h y z dy dz).rate 1 = h * dz / 2 := by
  unfold «local» Cubic.rate
  ring

/-- Re-express a normalized cubic in the original physical time. -/
noncomputable def physical (a h : ℝ) (p : Cubic) : Cubic :=
  let k := 2 / h
  let b := -(2 * a / h) - 1
  { c0 := p.eval b
    c1 := k * p.rate b
    c2 := k ^ 2 * (p.c2 + 3 * p.c3 * b)
    c3 := k ^ 3 * p.c3 }

theorem physical_eval (a h : ℝ) (p : Cubic) (t : ℝ) :
    (physical a h p).eval t = p.eval (2 * (t - a) / h - 1) := by
  unfold physical Cubic.eval Cubic.rate
  ring

theorem physical_rate (a h : ℝ) (p : Cubic) (t : ℝ) :
    (physical a h p).rate t = (2 / h) * p.rate (2 * (t - a) / h - 1) := by
  unfold physical Cubic.rate
  ring

theorem physical_left (a h y z dy dz : ℝ) :
    (physical a h («local» h y z dy dz)).eval a = y := by
  rw [physical_eval]
  simpa using local_left h y z dy dz

theorem physical_right (a h y z dy dz : ℝ) (nonzero : h ≠ 0) :
    (physical a h («local» h y z dy dz)).eval (a + h) = z := by
  have coordinate : 2 * (a + h - a) / h - 1 = (1 : ℝ) := by field_simp [nonzero]; ring
  rw [physical_eval, coordinate, local_right]

theorem physical_rate_left (a h y z dy dz : ℝ) (nonzero : h ≠ 0) :
    (physical a h («local» h y z dy dz)).rate a = dy := by
  rw [physical_rate]
  simp only [sub_self, mul_zero, zero_div, zero_sub]
  rw [local_rate_left]
  field_simp [nonzero]

theorem physical_rate_right (a h y z dy dz : ℝ) (nonzero : h ≠ 0) :
    (physical a h («local» h y z dy dz)).rate (a + h) = dz := by
  have coordinate : 2 * (a + h - a) / h - 1 = (1 : ℝ) := by field_simp [nonzero]; ring
  rw [physical_rate, coordinate, local_rate_right]
  field_simp [nonzero]

/-- Positive-part powers of order at least two are globally C1. -/
def hinge (n : ℕ) (t : ℝ) : ℝ := (max t 0) ^ n

def hingeRate (n : ℕ) (t : ℝ) : ℝ := (n : ℝ) * (max t 0) ^ (n - 1)

theorem continuous_hinge (n : ℕ) : Continuous (hinge n) :=
  (continuous_id.max continuous_const).pow n

theorem continuous_hingeRate (n : ℕ) : Continuous (hingeRate n) :=
  continuous_const.mul ((continuous_id.max continuous_const).pow (n - 1))

theorem norm_hinge_le (n : ℕ) (t : ℝ) : ‖hinge n t‖ ≤ ‖t‖ ^ n := by
  have nonneg : 0 ≤ max t 0 := le_max_right _ _
  have upper : max t 0 ≤ |t| := max_le (le_abs_self _) (abs_nonneg _)
  simpa only [hinge, norm_pow, Real.norm_eq_abs, abs_of_nonneg nonneg] using
    pow_le_pow_left₀ nonneg upper n

theorem hasDerivAt_hinge (n : ℕ) (order : 2 ≤ n) (t : ℝ) :
    HasDerivAt (hinge n) (hingeRate n t) t := by
  have n0 : n ≠ 0 := by omega
  have pred0 : n - 1 ≠ 0 := by omega
  rcases lt_trichotomy t 0 with negative | zero | positive
  · have same : hinge n =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      (eventually_lt_nhds negative).mono fun x hx => by
        simp [hinge, max_eq_right hx.le, n0]
    simpa [hingeRate, max_eq_right negative.le, pred0] using
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq same
  · subst t
    have bound : hinge n =O[𝓝 (0 : ℝ)] fun x => ‖x - 0‖ ^ n :=
      Asymptotics.IsBigO.of_bound' (Filter.Eventually.of_forall fun x => by
        simpa only [sub_zero, Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) n)] using
          norm_hinge_le n x)
    have derivative := (bound.hasFDerivAt (𝕜 := ℝ) (by omega : 1 < n)).hasDerivAt
    simpa [hingeRate, pred0] using derivative
  · have same : hinge n =ᶠ[𝓝 t] fun x => x ^ n :=
      (eventually_gt_nhds positive).mono fun x hx => by simp [hinge, max_eq_left hx.le]
    simpa [hingeRate, max_eq_left positive.le] using
      ((hasDerivAt_id t).pow n).congr_of_eventuallyEq same

/-- Adjacent physical cubics agree in value and physical slope. -/
def Conforming (p : ℕ → Cubic) (h : ℝ) : Prop :=
  ∀ n, (p n).eval ((n + 1 : ℕ) * h) = (p (n + 1)).eval ((n + 1 : ℕ) * h) ∧
    (p n).rate ((n + 1 : ℕ) * h) = (p (n + 1)).rate ((n + 1 : ℕ) * h)

/-- A finite sum of exact cubic jumps, extended by the end cell outside the mesh. -/
noncomputable def spline (p : ℕ → Cubic) (h : ℝ) : ℕ → ℝ → ℝ
  | 0, t => (p 0).eval t
  | n + 1, t => spline p h n t +
      Cubic.jump2 (p n) (p (n + 1)) ((n + 1 : ℕ) * h) * hinge 2 (t - (n + 1 : ℕ) * h) +
      Cubic.jump3 (p n) (p (n + 1)) * hinge 3 (t - (n + 1 : ℕ) * h)

noncomputable def splineRate (p : ℕ → Cubic) (h : ℝ) : ℕ → ℝ → ℝ
  | 0, t => (p 0).rate t
  | n + 1, t => splineRate p h n t +
      Cubic.jump2 (p n) (p (n + 1)) ((n + 1 : ℕ) * h) * hingeRate 2 (t - (n + 1 : ℕ) * h) +
      Cubic.jump3 (p n) (p (n + 1)) * hingeRate 3 (t - (n + 1 : ℕ) * h)

theorem spline_hasDerivAt (p : ℕ → Cubic) (h : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (spline p h n) (splineRate p h n t) t := by
  induction n with
  | zero => exact (p 0).hasDerivAt_eval t
  | succ n ih =>
    have second := ((hasDerivAt_hinge 2 (by decide) (t - (n + 1 : ℕ) * h)).comp t
      ((hasDerivAt_id t).sub_const ((n + 1 : ℕ) * h))).const_mul
        (Cubic.jump2 (p n) (p (n + 1)) ((n + 1 : ℕ) * h))
    have third := ((hasDerivAt_hinge 3 (by decide) (t - (n + 1 : ℕ) * h)).comp t
      ((hasDerivAt_id t).sub_const ((n + 1 : ℕ) * h))).const_mul
        (Cubic.jump3 (p n) (p (n + 1)))
    simpa only [spline, splineRate, mul_one, Function.comp_def, id_eq] using
      (ih.fun_add second).fun_add third

theorem continuous_spline (p : ℕ → Cubic) (h : ℝ) (n : ℕ) : Continuous (spline p h n) :=
  continuous_iff_continuousAt.mpr fun t => (spline_hasDerivAt p h n t).continuousAt

theorem continuous_splineRate (p : ℕ → Cubic) (h : ℝ) (n : ℕ) :
    Continuous (splineRate p h n) := by
  induction n with
  | zero => exact (p 0).continuous_rate
  | succ n ih =>
    exact (ih.add (continuous_const.mul ((continuous_hingeRate 2).comp
      (continuous_id.sub continuous_const)))).add
        (continuous_const.mul ((continuous_hingeRate 3).comp (continuous_id.sub continuous_const)))

/-- The C1 realization equals the original cell in value and derivative.
The final cell is allowed to extend to the right, which closes the induction. -/
theorem spline_cell (p : ℕ → Cubic) {h : ℝ} (width : 0 < h) (joins : Conforming p h)
    (n i : ℕ) (inside : i ≤ n) (t : ℝ) (lower : (i : ℝ) * h ≤ t)
    (upper : i < n → t ≤ (i + 1 : ℕ) * h) :
    spline p h n t = (p i).eval t ∧ splineRate p h n t = (p i).rate t := by
  induction n generalizing i t with
  | zero =>
    have eq : i = 0 := by omega
    subst i
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    by_cases before : i ≤ n
    · have ceiling := upper (by omega)
      have grid : (i + 1 : ℕ) * h ≤ (n + 1 : ℕ) * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ before) width.le
      have below : t - (n + 1 : ℕ) * h ≤ 0 := sub_nonpos.mpr (ceiling.trans grid)
      obtain ⟨value, rate⟩ := ih i before t lower (fun hi => upper (by omega))
      have hinge2 : hinge 2 (t - (n + 1 : ℕ) * h) = 0 := by
        rw [hinge, max_eq_right below]
        norm_num
      have hinge3 : hinge 3 (t - (n + 1 : ℕ) * h) = 0 := by
        rw [hinge, max_eq_right below]
        norm_num
      have rate2 : hingeRate 2 (t - (n + 1 : ℕ) * h) = 0 := by
        rw [hingeRate, max_eq_right below]
        norm_num
      have rate3 : hingeRate 3 (t - (n + 1 : ℕ) * h) = 0 := by
        rw [hingeRate, max_eq_right below]
        norm_num
      simpa only [spline, splineRate, hinge2, hinge3, rate2, rate3, mul_zero, add_zero] using
        And.intro value rate
    · have eq : i = n + 1 := by omega
      subst i
      have previousLower : (n : ℝ) * h ≤ t :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) width.le).trans lower
      obtain ⟨value, rate⟩ := ih n (le_refl n) t previousLower (by intro impossible; omega)
      obtain ⟨joinValue, joinRate⟩ := joins n
      have nonneg : 0 ≤ t - (n + 1 : ℕ) * h := sub_nonneg.mpr lower
      have valueDelta := Cubic.eval_difference joinValue joinRate t
      have rateDelta := Cubic.rate_difference joinRate t
      constructor
      · simp only [spline, value, hinge, max_eq_left nonneg]
        linarith [valueDelta]
      · simp only [splineRate, rate, hingeRate, max_eq_left nonneg]
        norm_num at rateDelta ⊢
        nlinarith [rateDelta]

/-- One original scalar coordinate, at exactly `M+1` shared nodes.
The slope words denote derivatives with respect to physical time. -/
structure Row (M : ℕ) where
  nodes : Fin (M + 1) → ℚ
  slopes : Fin (M + 1) → ℚ

namespace Row

/-- Constant extension is used only to give the finite spline a total index.
Every cell in `[0,M*h]` reads exactly its original adjacent node words. -/
def nodeAt {M : ℕ} (r : Row M) (i : ℕ) : ℝ :=
  r.nodes ⟨min i M, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

def slopeAt {M : ℕ} (r : Row M) (i : ℕ) : ℝ :=
  r.slopes ⟨min i M, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

theorem nodeAt_original {M : ℕ} (r : Row M) (i : Fin (M + 1)) :
    r.nodeAt i = (r.nodes i : ℝ) := by
  have bound : min i.val M = i.val := Nat.min_eq_left (by omega)
  simp only [nodeAt, bound]

theorem slopeAt_original {M : ℕ} (r : Row M) (i : Fin (M + 1)) :
    r.slopeAt i = (r.slopes i : ℝ) := by
  have bound : min i.val M = i.val := Nat.min_eq_left (by omega)
  simp only [slopeAt, bound]

noncomputable def cell {M : ℕ} (r : Row M) (h : ℝ) (i : ℕ) : Cubic :=
  physical ((i : ℝ) * h) h
    («local» h (r.nodeAt i) (r.nodeAt (i + 1)) (r.slopeAt i) (r.slopeAt (i + 1)))

theorem cell_left {M : ℕ} (r : Row M) (h : ℝ) (i : ℕ) :
    (r.cell h i).eval ((i : ℝ) * h) = r.nodeAt i :=
  physical_left _ _ _ _ _ _

theorem cell_right {M : ℕ} (r : Row M) (h : ℝ) (i : ℕ) (nonzero : h ≠ 0) :
    (r.cell h i).eval ((i + 1 : ℕ) * h) = r.nodeAt (i + 1) := by
  have time : (i + 1 : ℕ) * h = (i : ℝ) * h + h := by push_cast; ring
  rw [time]
  exact physical_right _ _ _ _ _ _ nonzero

theorem cell_rate_left {M : ℕ} (r : Row M) (h : ℝ) (i : ℕ) (nonzero : h ≠ 0) :
    (r.cell h i).rate ((i : ℝ) * h) = r.slopeAt i :=
  physical_rate_left _ _ _ _ _ _ nonzero

theorem cell_rate_right {M : ℕ} (r : Row M) (h : ℝ) (i : ℕ) (nonzero : h ≠ 0) :
    (r.cell h i).rate ((i + 1 : ℕ) * h) = r.slopeAt (i + 1) := by
  have time : (i + 1 : ℕ) * h = (i : ℝ) * h + h := by push_cast; ring
  rw [time]
  exact physical_rate_right _ _ _ _ _ _ nonzero

theorem conforming {M : ℕ} (r : Row M) {h : ℝ} (width : 0 < h) :
    Conforming (r.cell h) h := by
  intro i
  constructor
  · rw [r.cell_right h i width.ne', r.cell_left h (i + 1)]
  · rw [r.cell_rate_right h i width.ne', r.cell_rate_left h (i + 1) width.ne']

noncomputable def value {M : ℕ} (r : Row M) (h : ℝ) : ℝ → ℝ :=
  spline (r.cell h) h (M - 1)

noncomputable def derivative {M : ℕ} (r : Row M) (h : ℝ) : ℝ → ℝ :=
  splineRate (r.cell h) h (M - 1)

theorem hasDerivAt_value {M : ℕ} (r : Row M) (h t : ℝ) :
    HasDerivAt (r.value h) (r.derivative h t) t :=
  spline_hasDerivAt _ _ _ _

theorem continuous_value {M : ℕ} (r : Row M) (h : ℝ) : Continuous (r.value h) :=
  continuous_spline _ _ _

theorem continuous_derivative {M : ℕ} (r : Row M) (h : ℝ) : Continuous (r.derivative h) :=
  continuous_splineRate _ _ _

theorem on_cell {M : ℕ} (r : Row M) {h : ℝ} (width : 0 < h) {i : ℕ}
    (inside : i < M) {t : ℝ} (time : t ∈ Icc ((i : ℝ) * h) ((i + 1 : ℕ) * h)) :
    r.value h t = (r.cell h i).eval t ∧ r.derivative h t = (r.cell h i).rate t := by
  exact spline_cell (r.cell h) width (r.conforming width) (M - 1) i (by omega) t time.1
    (fun _ => time.2)

/-- Both original values and physical slopes are recovered at every node,
including the terminal node. The global functions are already C1. -/
theorem at_node {M : ℕ} (r : Row M) (nonempty : 0 < M) {h : ℝ} (width : 0 < h)
    (i : Fin (M + 1)) :
    r.value h ((i : ℕ) * h) = (r.nodes i : ℝ) ∧
      r.derivative h ((i : ℕ) * h) = (r.slopes i : ℝ) := by
  by_cases before : i.val < M
  · have ordered : (i : ℕ) * h ≤ (i.val + 1 : ℕ) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i.val) width.le
    obtain ⟨value, rate⟩ := r.on_cell width before ⟨le_rfl, ordered⟩
    rw [r.cell_left, r.nodeAt_original] at value
    rw [r.cell_rate_left h i.val width.ne', r.slopeAt_original] at rate
    exact ⟨value, rate⟩
  · have last : i.val = M := by omega
    have previous : M - 1 < M := by omega
    have next : M - 1 + 1 = M := Nat.sub_add_cancel (by omega)
    have ordered : ((M - 1 : ℕ) : ℝ) * h ≤ (M : ℝ) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le M 1) width.le
    have time : (M : ℝ) * h ∈ Icc (((M - 1 : ℕ) : ℝ) * h) ((M - 1 + 1 : ℕ) * h) :=
      ⟨ordered, by rw [next]⟩
    obtain ⟨value, rate⟩ := r.on_cell width previous time
    have endpoint := r.cell_right h (M - 1) width.ne'
    have endpointRate := r.cell_rate_right h (M - 1) width.ne'
    rw [next] at endpoint endpointRate
    have node : r.nodeAt M = (r.nodes i : ℝ) := by simpa [last] using r.nodeAt_original i
    have slope : r.slopeAt M = (r.slopes i : ℝ) := by simpa [last] using r.slopeAt_original i
    simpa [last] using And.intro (value.trans (endpoint.trans node))
      (rate.trans (endpointRate.trans slope))

end Row

/-- Every closed time in the finite horizon belongs to an original cell.
Shared endpoints may use either adjacent cell because `Row.on_cell` proves
both the value and physical derivative there. -/
theorem exists_cell {M : ℕ} (cells : 0 < M) {h : ℝ} (_width : 0 < h) {t : ℝ}
    (time : t ∈ Icc 0 ((M : ℝ) * h)) :
    ∃ i : Fin M, t ∈ Icc ((i : ℕ) * h) ((i.val + 1 : ℕ) * h) := by
  have cover : ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x → x ≤ (n + 1 : ℕ) * h →
      ∃ i ≤ n, x ∈ Icc ((i : ℝ) * h) ((i + 1 : ℕ) * h) := by
    intro n
    induction n with
    | zero =>
      intro x lower upper
      exact ⟨0, le_rfl, by simpa using And.intro lower upper⟩
    | succ n ih =>
      intro x lower upper
      by_cases before : x ≤ (n + 1 : ℕ) * h
      · obtain ⟨i, bound, inside⟩ := ih x lower before
        exact ⟨i, bound.trans (Nat.le_succ n), inside⟩
      · exact ⟨n + 1, le_rfl, (not_le.mp before).le, upper⟩
  have last : M - 1 + 1 = M := Nat.sub_add_cancel (by omega)
  obtain ⟨i, bound, inside⟩ := cover (M - 1) t time.1 (by simpa [last] using time.2)
  exact ⟨⟨i, by omega⟩, inside⟩

end Navier.Stokes3Analytic.Reference.Hermite

/-- info: 'Navier.Stokes3Analytic.Reference.Hermite.Row.at_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.Hermite.Row.at_node

/-- info: 'Navier.Stokes3Analytic.Reference.Hermite.Row.hasDerivAt_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.Hermite.Row.hasDerivAt_value

/-- info: 'Navier.Stokes3Analytic.Reference.Hermite.Row.continuous_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.Hermite.Row.continuous_derivative
