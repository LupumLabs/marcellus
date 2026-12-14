import Max.Remeshing.RemeshingSignedReturn
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Quadratic storage at a saturated return limit

A repeated center excursion can be treated as one step. Composing the local
inequalities along each copy gives the storage trace on its center boundaries.
-/

namespace Max.WhitneyTerminalStorage

open Function Filter
open LinearMap (BilinForm)
open scoped Topology

set_option autoImplicit false
noncomputable section

section Trace

variable {V E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Boundary vertices for `n` copies of the same return. The accepting comparison
is made after the last copy. A fixed prefix can be absorbed into the entry state. -/
structure Trace (S : V → BilinForm ℝ E) (U : E →ₗ[ℝ] E) (T : BilinForm ℝ E) (n : ℕ) where
  vertex : Fin (n + 1) → V
  step : ∀ (i : Fin n) (x : E),
    S (vertex i.succ) (U x) (U x) ≤ S (vertex i.castSucc) x x
  accept : ∀ x, T x x ≤ S (vertex (Fin.last n)) x x

private theorem Trace.descend {S : V → BilinForm ℝ E} {U : E →ₗ[ℝ] E} {T : BilinForm ℝ E}
    {n : ℕ} (trace : Trace S U T n) (i j : Fin (n + 1)) (hij : i ≤ j) (x : E) :
    S (trace.vertex j) (U^[j.val - i.val] x) (U^[j.val - i.val] x) ≤ S (trace.vertex i) x x := by
  let d := j.val - i.val
  have d_eq : i.val + d = j.val := by dsimp [d]; omega
  have chain (k : ℕ) (hk : i.val + k ≤ n) :
      S (trace.vertex ⟨i.val + k, by omega⟩) (U^[k] x) (U^[k] x) ≤ S (trace.vertex i) x x := by
    induction k with
    | zero => simp
    | succ k ih =>
        let idx : Fin n := ⟨i.val + k, by omega⟩
        simpa only [idx, Fin.succ_mk, Nat.add_succ, iterate_succ_apply'] using
          (trace.step idx (U^[k] x)).trans (ih (by omega))
  simpa only [d_eq, Fin.eta] using chain d (by omega)

theorem Trace.bound {S : V → BilinForm ℝ E} {U : E →ₗ[ℝ] E} {T : BilinForm ℝ E}
    {n : ℕ} (trace : Trace S U T n) (z : E) :
    T (U^[n] z) (U^[n] z) ≤ S (trace.vertex 0) z z := by
  exact (trace.accept _).trans (trace.descend 0 (Fin.last n) (Fin.zero_le _) z)

/-- An excursion updates the current state and preserves the original read. -/
def freeze (U : E →ₗ[ℝ] E) : (E × ℝ) →ₗ[ℝ] (E × ℝ) := U.prodMap LinearMap.id

@[simp] theorem freeze_apply (U : E →ₗ[ℝ] E) (y : E) (a : ℝ) :
    freeze U (y, a) = (U y, a) := rfl

theorem freeze_iterate (U : E →ₗ[ℝ] E) (n : ℕ) (y : E) (a : ℝ) :
    (freeze U)^[n] (y, a) = (U^[n] y, a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply' (f := U), ih, freeze_apply]

/-- The accepting form for the full loss coefficient `c`, with the initial read frozen. -/
def terminal (G : BilinForm ℝ E) (f : E →ₗ[ℝ] ℝ) (c : ℝ) : BilinForm ℝ (E × ℝ) :=
  let state := LinearMap.fst ℝ E ℝ
  let change := f.comp state - LinearMap.snd ℝ E ℝ
  c • (G.compl₁₂ state state) + change.smulRight change

theorem terminal_diag (G : BilinForm ℝ E) (f : E →ₗ[ℝ] ℝ) (c : ℝ) (y : E) (a : ℝ) :
    terminal G f c (y, a) (y, a) = c * G y y + (f y - a) ^ 2 := by
  simp [terminal, pow_two]

theorem terminal_positive {G : BilinForm ℝ E} (hG : ∀ x ≠ 0, 0 < G x x)
    (f : E →ₗ[ℝ] ℝ) {c : ℝ} (hc : 0 < c) (z : E × ℝ) (hz : z ≠ 0) :
    0 < terminal G f c z z := by
  obtain ⟨y, a⟩ := z
  rw [terminal_diag]
  by_cases hy : y = 0
  · subst y
    have ha : a ≠ 0 := fun h => hz (by simp [h])
    simpa using sq_pos_of_ne_zero ha
  · exact add_pos_of_pos_of_nonneg (mul_pos hc (hG y hy)) (sq_nonneg _)

/-- Enter a trace after the physical prefix with the read of the original state. -/
theorem Trace.squared_change_le {S : V → BilinForm ℝ (E × ℝ)} {U : E →ₗ[ℝ] E}
    {G : BilinForm ℝ E} {f : E →ₗ[ℝ] ℝ} {c : ℝ} {n : ℕ}
    (trace : Trace S (freeze U) (terminal G f c) n) (x y : E)
    (entry : S (trace.vertex 0) (y, f x) (y, f x) ≤ c * G x x) :
    (f (U^[n] y) - f x) ^ 2 ≤ c * (G x x - G (U^[n] y) (U^[n] y)) := by
  have accepted := (trace.bound (y, f x)).trans entry
  rw [freeze_iterate, terminal_diag] at accepted
  linarith

end Trace

section Obstruction

variable {V E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem fixed_pair {B : BilinForm ℝ E} (symm : B.IsSymm)
    {F : E →ₗ[ℝ] E} (descend : ∀ w, B (F w) (F w) ≤ B w w)
    {q : E} (fixed : F q = q) (w : E) : B q (F w) = B q w := by
  let slack : BilinForm ℝ E := B - B.compl₁₂ F F
  have psd : slack.IsPosSemidef := by
    refine ⟨⟨fun x y => ?_⟩, ⟨fun x => sub_nonneg.mpr (descend x)⟩⟩
    change B x y - B (F x) (F y) = B y x - B (F y) (F x)
    rw [symm.eq x y, symm.eq (F x) (F y)]
  have tight : slack q q = 0 := by
    change B q q - B (F q) (F q) = 0
    rw [fixed, sub_self]
  have radical := LinearMap.congr_fun
    ((RemeshingSignedReturn.zero_loss_iff_radical psd q).mp tight) w
  change B q w - B (F q) (F w) = 0 at radical
  rw [fixed] at radical
  exact (sub_eq_zero.mp radical).symm

variable [FiniteDimensional ℝ E]

private theorem fixed_orthogonal {B : BilinForm ℝ E} (symm : B.IsSymm)
    {F : E →ₗ[ℝ] E} (descend : ∀ w, B (F w) (F w) ≤ B w w)
    {q w : E} (fixed : F q = q) (stable : Tendsto (fun n : ℕ => F^[n] w) atTop (𝓝 0)) :
    B q w = 0 := by
  have invariant (n : ℕ) : B q (F^[n] w) = B q w := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', fixed_pair symm descend fixed, ih]
  have lim := ((B q).continuous_of_finiteDimensional.tendsto (0 : E)).comp stable
  simp only [comp_def, map_zero] at lim
  exact tendsto_nhds_unique (lim.congr invariant) tendsto_const_nhds |>.symm

private theorem repeated_vertex [Fintype V] (path : Fin (Fintype.card V + 1) → V) :
    ∃ i j, i < j ∧ path i = path j := by
  obtain ⟨a, b, hne, hab⟩ := Fintype.exists_ne_map_eq_of_card_lt path (by simp)
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨a, b, h, hab⟩
  · exact ⟨b, a, h, hab.symm⟩

/-- A trace of length equal to the vertex count charges separately for the
fixed limit and the moving residual at its accepting boundary. -/
theorem Trace.limit_budget [Fintype V] {S : V → BilinForm ℝ E}
    (symm : ∀ v, (S v).IsSymm) {U : E →ₗ[ℝ] E} {T : BilinForm ℝ E} {z q : E}
    (fixed : U q = q) (limit : Tendsto (fun n : ℕ => U^[n] z) atTop (𝓝 q))
    (trace : Trace S U T (Fintype.card V)) :
    T q q + T (U^[Fintype.card V] z - q) (U^[Fintype.card V] z - q) ≤
      S (trace.vertex 0) z z := by
  obtain ⟨i, j, hij, hvertex⟩ := repeated_vertex trace.vertex
  let r := j.val - i.val
  have hr : 0 < r := by dsimp [r]; omega
  let F := U ^ r
  let B := S (trace.vertex i)
  let y := U^[i.val] z
  let w := y - q
  have fixed_all (n : ℕ) : U^[n] q = q := iterate_fixed fixed n
  have fixedF : F q = q := by rw [Module.End.pow_apply, fixed_all]
  have descend (x : E) : B (F x) (F x) ≤ B x x := by
    simpa only [B, F, Module.End.pow_apply, hvertex] using trace.descend i j hij.le x
  have subseq : Tendsto (fun n : ℕ => n * r + i.val) atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.le_mul_of_pos_right n hr).trans (Nat.le_add_right _ _))
      tendsto_id
  have iterF (n : ℕ) (x : E) : F^[n] x = U^[n * r] x := by
    rw [← Module.End.pow_apply, ← pow_mul, Nat.mul_comm r, Module.End.pow_apply]
  have iterSub (n : ℕ) : F^[n] w = U^[n * r + i.val] z - q := by
    rw [← Module.End.pow_apply, map_sub]
    simp only [Module.End.pow_apply, iterF, fixed_all, iterate_add_apply, y]
  have stable : Tendsto (fun n : ℕ => F^[n] w) atTop (𝓝 0) := by
    have h := (limit.comp subseq).sub (tendsto_const_nhds (x := q))
    simpa only [comp_def, sub_self, iterSub] using h
  have symmB : B.IsSymm := symm _
  have ortho := fixed_orthogonal symmB descend fixedF stable
  have endBound (x : E) :
      T (U^[Fintype.card V - i.val] x) (U^[Fintype.card V - i.val] x) ≤ B x x :=
    (trace.accept _).trans (trace.descend i (Fin.last _) (Fin.le_last i) x)
  have hq : T q q ≤ B q q := by simpa only [fixed_all] using endBound q
  have suffix : U^[Fintype.card V - i.val] w = U^[Fintype.card V] z - q := by
    have hi : i.val ≤ Fintype.card V := Nat.le_of_lt_succ i.isLt
    rw [← Module.End.pow_apply, map_sub]
    simp only [Module.End.pow_apply, fixed_all, y, ← iterate_add_apply, Nat.sub_add_cancel hi]
  have hw : T (U^[Fintype.card V] z - q) (U^[Fintype.card V] z - q) ≤ B w w := by
    simpa only [suffix] using endBound w
  have split : B y y = B q q + B w w := by
    have hy : y = q + w := by dsimp [w]; abel
    calc
      B y y = B (q + w) (q + w) := congrArg (fun u => B u u) hy
      _ = B q q + B w w := by
        simp only [map_add, LinearMap.add_apply, symmB.eq w q, ortho,
          add_zero, zero_add]
  have entryBound : B y y ≤ S (trace.vertex 0) z z := trace.descend 0 i (Fin.zero_le _) z
  exact (add_le_add hq hw).trans (split ▸ entryBound)

/-- A finite graph with one globally compared quadratic per vertex cannot
cover the saturated limit if an injective return retains a moving residual. -/
theorem no_trace_at_saturated_limit [Fintype V] {S : V → BilinForm ℝ E}
    (symm : ∀ v, (S v).IsSymm) {U : E →ₗ[ℝ] E} (injective : Injective U)
    {T : BilinForm ℝ E} (terminalPos : ∀ x ≠ 0, 0 < T x x) {z q : E} (moving : z ≠ q)
    (fixed : U q = q) (limit : Tendsto (fun n : ℕ => U^[n] z) atTop (𝓝 q))
    (trace : Trace S U T (Fintype.card V)) : T q q < S (trace.vertex 0) z z := by
  have residual : U^[Fintype.card V] z - q ≠ 0 := by
    intro h
    apply moving
    exact (injective.iterate _) ((sub_eq_zero.mp h).trans (iterate_fixed fixed _).symm)
  exact (lt_add_of_pos_right _ (terminalPos _ residual)).trans_le
    (trace.limit_budget symm fixed limit)

end Obstruction

section ScalarControl

private def half : ℝ →ₗ[ℝ] ℝ := (1 / 2 : ℝ) • LinearMap.id

private def scalarMetric : BilinForm ℝ ℝ :=
  (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight LinearMap.id

private theorem scalarMetric_apply (x y : ℝ) : scalarMetric x y = x * y := rfl

private theorem half_iterate (n : ℕ) (y : ℝ) : half^[n] y = (1 / 2 : ℝ) ^ n * y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, pow_succ']
    change (1 / 2) * ((1 / 2) ^ n * y) = ((1 / 2) * (1 / 2) ^ n) * y
    rw [mul_assoc]

private theorem half_pow_limit : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- The maximum of the terminal form and its value at the closure point
decreases under halving, globally in the current state and frozen read. -/
theorem half_max_storage (y a : ℝ) :
    max ((y / 2) ^ 2 + (y / 2 - a) ^ 2) (a ^ 2) ≤ max (y ^ 2 + (y - a) ^ 2) (a ^ 2) := by
  have h₁ := le_max_left (y ^ 2 + (y - a) ^ 2) (a ^ 2)
  have h₂ := le_max_right (y ^ 2 + (y - a) ^ 2) (a ^ 2)
  exact max_le (by nlinarith [sq_nonneg y]) h₂

/-- At coefficient one all finite returns are certified; positive depths
are strict on nonzero inputs. The zero endpoint also spends the full budget. -/
theorem half_sharp_control (n : ℕ) (x : ℝ) :
    let y := (1 / 2 : ℝ) ^ n * x
    y ^ 2 + (y - x) ^ 2 ≤ x ^ 2 ∧
      (0 < n → x ≠ 0 → y ^ 2 + (y - x) ^ 2 < x ^ 2) ∧
      (0 : ℝ) ^ 2 + (0 - x) ^ 2 = x ^ 2 := by
  dsimp only
  let r := (1 / 2 : ℝ) ^ n
  have hr : 0 < r := by positivity
  have h₁ : r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have slack : x ^ 2 - ((r * x) ^ 2 + (r * x - x) ^ 2) = 2 * r * (1 - r) * x ^ 2 := by ring
  change (r * x) ^ 2 + (r * x - x) ^ 2 ≤ x ^ 2 ∧
    (0 < n → x ≠ 0 → (r * x) ^ 2 + (r * x - x) ^ 2 < x ^ 2) ∧ _
  refine ⟨sub_nonneg.mp (slack ▸ mul_nonneg (by positivity) (sq_nonneg x)), ?_, by ring⟩
  intro hn hx
  have hlt : r < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hn.ne'
  exact sub_pos.mp (slack ▸ mul_pos (mul_pos (by positivity) (sub_pos.mpr hlt)) (sq_pos_of_ne_zero hx))

/-- The closure sign gives the least coefficient for all finite halving depths. -/
theorem half_least_coefficient :
    IsLeast {c : ℝ | ∀ (n : ℕ) (x : ℝ), (half^[n] x - x) ^ 2 ≤ c * (x ^ 2 - (half^[n] x) ^ 2)} 1 := by
  constructor
  · intro n x
    have h := (half_sharp_control n x).1
    rw [half_iterate, one_mul]
    linarith
  · intro c hc
    have drift := (half_pow_limit.sub (tendsto_const_nhds (x := (1 : ℝ)))).pow 2
    have loss := (tendsto_const_nhds (x := c)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (half_pow_limit.pow 2))
    have bound (n : ℕ) := hc n (1 : ℝ)
    have lower := le_of_tendsto_of_tendsto' drift loss fun n => by
      simpa only [half_iterate, mul_one, one_pow] using bound n
    norm_num at lower
    exact lower

/-- The same halving return defeats every finite globally quadratic graph.
An excursion between the lines spanned by `(1, 0)` and `(1, 1)` has this
center-coordinate action. -/
theorem half_single_storage_impossible {V : Type*} [Fintype V] {S : V → BilinForm ℝ (ℝ × ℝ)}
    (symm : ∀ v, (S v).IsSymm)
    (trace : Trace S (freeze half) (terminal scalarMetric LinearMap.id 1) (Fintype.card V)) :
    1 < S (trace.vertex 0) (1, 1) (1, 1) := by
  have hinj : Injective (freeze half) := by
    intro ⟨y, a⟩ ⟨z, b⟩ h
    rw [freeze_apply, freeze_apply, Prod.mk.injEq] at h
    change (1 / 2 : ℝ) * y = (1 / 2 : ℝ) * z ∧ a = b at h
    exact Prod.ext (by linarith [h.1]) h.2
  have hpos : ∀ x ≠ 0, 0 < terminal scalarMetric LinearMap.id 1 x x :=
    terminal_positive (by simpa only [scalarMetric_apply, ← sq] using
      fun (x : ℝ) (hx : x ≠ 0) => sq_pos_of_ne_zero hx) _ (by norm_num)
  have hlimit : Tendsto (fun n : ℕ => (freeze half)^[n] ((1, 1) : ℝ × ℝ)) atTop (𝓝 (0, 1)) := by
    simp only [freeze_iterate, half_iterate, mul_one]
    exact half_pow_limit.prodMk_nhds tendsto_const_nhds
  have h := no_trace_at_saturated_limit symm hinj hpos (by norm_num) (by simp [half]) hlimit trace
  simpa [terminal_diag, scalarMetric_apply] using h

end ScalarControl

end

end Max.WhitneyTerminalStorage
