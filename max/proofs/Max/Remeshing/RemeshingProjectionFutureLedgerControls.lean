import Max.Remeshing.RemeshingProjectionFutureLedger
import Max.Remeshing.RemeshingProjectionLedgerControls
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Controls for pairwise and future ledgers

A pairwise certificate measures each consecutive pair against its own
intersection. Embedding an open word of `E` into the L² product `E × ℝ`
alternates with the projector onto `E × 0`. Each consecutive pair then
commutes and, for a read fixed by that projector, has the pairwise
certificate with coefficient `‖e‖`. The word map and loss on `E × 0` are
those of the open word. The rotating lines of
`RemeshingProjectionReversal` therefore defeat every uniform pairwise
coefficient on closed words. A planar control shows that the static future
pair form fails without containment of each step projector in the source of
its step. An exact four-dimensional fixture separates the common-space ledger
constant from the residual budget.
-/

namespace Max.RemeshingProjectionFutureLedgerControls

open RemeshingProjectionCycle RemeshingProjectionReadBudget RemeshingProjectionLedger
  RemeshingProjectionFutureLedger RemeshingProjectionReversal
open scoped InnerProductSpace

set_option autoImplicit false

section Meet

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `meet` fixes a field exactly when both `source` and `target` fix it. -/
def IsMeet (source target meet : Projection H) : Prop :=
  ∀ y, meet y = y ↔ source y = y ∧ target y = y

/-- Two projectors that are both meets of the same pair agree on every field. -/
theorem IsMeet.unique {source target meet other : Projection H}
    (h : IsMeet source target meet) (h' : IsMeet source target other) (y : H) :
    meet y = other y := by
  have fix (z : H) : other (meet z) = meet z := (h' _).mpr ((h _).mp (meet.idempotent z))
  have fix' (z : H) : meet (other z) = other z := (h _).mpr ((h' _).mp (other.idempotent z))
  apply ext_inner_right ℝ
  intro z
  rw [← fix y, other.symmetric, meet.symmetric, fix', ← other.symmetric]

/-- The pairwise certificate with read `e` and coefficient `c`: some projector is a meet of
`source` and `target`, and the static pair certificate holds relative to it. -/
def PairwiseCertificate (e : H) (c : ℝ) (source target : Projection H) : Prop :=
  ∃ meet, IsMeet source target meet ∧ PairCertificate source target meet e c

end Meet

section Embedding

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The projector `z ↦ (P z.fst, Q z.snd)` on the L² product. -/
noncomputable def prodProjection (P : Projection E) (Q : Projection F) :
    Projection (WithLp 2 (E × F)) where
  toLinearMap :=
    { toFun := fun z => WithLp.toLp 2 (P z.fst, Q z.snd)
      map_add' := fun z z' => by
        simp only [WithLp.add_fst, WithLp.add_snd, map_add]
        rfl
      map_smul' := fun a z => by
        simp only [WithLp.smul_fst, WithLp.smul_snd, map_smul, RingHom.id_apply]
        rfl }
  symmetric := fun z z' => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.prod_inner_apply, WithLp.ofLp_fst,
      WithLp.ofLp_snd]
    rw [P.symmetric, Q.symmetric]
  idempotent := fun z => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.toLp_fst, WithLp.toLp_snd,
      P.idempotent, Q.idempotent]

/-- The identity projector. -/
def identity : Projection F where
  toLinearMap := LinearMap.id
  symmetric := fun _ _ => rfl
  idempotent := fun _ => rfl

/-- The zero projector. -/
def vanish : Projection F where
  toLinearMap := 0
  symmetric := fun _ _ => by simp
  idempotent := fun _ => rfl

/-- The projector onto `E × 0`. -/
noncomputable def flat : Projection (WithLp 2 (E × ℝ)) := prodProjection identity vanish

/-- The projector onto `range Y × ℝ`. -/
noncomputable def cylinder (Y : Projection E) : Projection (WithLp 2 (E × ℝ)) :=
  prodProjection Y identity

/-- The projector onto `range Y × 0`. -/
noncomputable def floor (Y : Projection E) : Projection (WithLp 2 (E × ℝ)) :=
  prodProjection Y vanish

/-- The word `Y₁ × ℝ, E × 0, ..., Yₙ × ℝ, E × 0` for the open word `Y₁, ..., Yₙ`. -/
noncomputable def alternate : List (Projection E) → List (Projection (WithLp 2 (E × ℝ)))
  | [] => []
  | Y :: Ys => cylinder Y :: flat :: alternate Ys

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem toLp_eq_iff (a : E) (t : ℝ) (y : WithLp 2 (E × ℝ)) :
    WithLp.toLp 2 (a, t) = y ↔ a = y.fst ∧ t = y.snd := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The projectors onto `E × 0` and `range Y × ℝ` commute, and their product is the projector
onto `range Y × 0`. -/
theorem flat_cylinder (Y : Projection E) (z : WithLp 2 (E × ℝ)) :
    flat (cylinder Y z) = floor Y z ∧ cylinder Y (flat z) = floor Y z := by
  refine ⟨rfl, ?_⟩
  change WithLp.toLp 2 (Y z.fst, (0 : ℝ)) = WithLp.toLp 2 (Y z.fst, (0 : ℝ))
  rfl

/-- The projector onto `range Y × 0` is a meet of the projectors onto `E × 0` and
`range Y × ℝ`, in both orders. -/
theorem isMeet_flat_cylinder (Y : Projection E) :
    IsMeet flat (cylinder Y) (floor Y) ∧ IsMeet (cylinder Y) flat (floor Y) := by
  have key (y : WithLp 2 (E × ℝ)) :
      floor Y y = y ↔ flat y = y ∧ cylinder Y y = y := by
    change WithLp.toLp 2 (Y y.fst, (0 : ℝ)) = y ↔
      WithLp.toLp 2 (y.fst, (0 : ℝ)) = y ∧ WithLp.toLp 2 (Y y.fst, y.snd) = y
    simp only [toLp_eq_iff]
    tauto
  exact ⟨key, fun y => (key y).trans and_comm⟩

/-- For `e` fixed by the projector onto `E × 0`, both consecutive pairs of that projector and the
projector onto `range Y × ℝ` have the static pair certificate with coefficient `‖e‖` relative to
the projector onto `range Y × 0`. -/
theorem pairCertificate_flat_cylinder (Y : Projection E) (e : WithLp 2 (E × ℝ))
    (he : flat e = e) :
    PairCertificate flat (cylinder Y) (floor Y) e ‖e‖ ∧
      PairCertificate (cylinder Y) flat (floor Y) e ‖e‖ := by
  have e_snd : e.snd = 0 := by
    have h := congrArg WithLp.snd he
    exact h.symm
  constructor
  · intro y hy hm
    have y_snd : y.snd = 0 := (congrArg WithLp.snd hy).symm
    have y_fst : Y y.fst = 0 := congrArg WithLp.fst hm
    have moved : cylinder Y y = 0 := by
      change WithLp.toLp 2 (Y y.fst, y.snd) = 0
      rw [y_fst, y_snd]
      rfl
    rw [moved, sub_zero]
    have bound := abs_real_inner_le_norm e y
    nlinarith [norm_nonneg y, norm_nonneg e]
  · intro y hy hm
    have y_fst : y.fst = 0 := by
      have fixed : Y y.fst = y.fst := congrArg WithLp.fst hy
      have zero : Y y.fst = 0 := congrArg WithLp.fst hm
      rw [← fixed, zero]
    have read : ⟪e, y - flat y⟫_ℝ = 0 := by
      rw [WithLp.prod_inner_apply]
      change ⟪e.fst, y.fst - y.fst⟫_ℝ + ⟪e.snd, y.snd - 0⟫_ℝ = 0
      rw [sub_self, e_snd, inner_zero_right, inner_zero_left, add_zero]
    rw [read, abs_zero, zero_mul]
    exact mul_nonneg (norm_nonneg e) (sq_nonneg _)

/-- For `e` fixed by the projector onto `E × 0`, every consecutive pair of the alternating closed
word starting with that projector has the pairwise certificate with coefficient `‖e‖`. -/
theorem alternate_isChain (Ys : List (Projection E)) (e : WithLp 2 (E × ℝ)) (he : flat e = e) :
    (flat :: alternate Ys).IsChain (PairwiseCertificate e ‖e‖) := by
  induction Ys with
  | nil => exact List.IsChain.singleton _
  | cons Y Ys ih =>
    obtain ⟨forward, backward⟩ := pairCertificate_flat_cylinder Y e he
    obtain ⟨meetForward, meetBackward⟩ := isMeet_flat_cylinder Y
    exact List.IsChain.cons_cons ⟨floor Y, meetForward, forward⟩
      (List.IsChain.cons_cons ⟨floor Y, meetBackward, backward⟩ ih)

omit [InnerProductSpace ℝ E] in
private theorem norm_sq_toLp_zero (a : E) :
    ‖(WithLp.toLp 2 (a, (0 : ℝ)) : WithLp 2 (E × ℝ))‖ ^ 2 = ‖a‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖a‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 = ‖a‖ ^ 2
  rw [norm_zero]
  ring

/-- On `E × 0`, the alternating word has the word map and the loss of the open word. -/
theorem alternate_apply (Ys : List (Projection E)) (x : E) :
    wordMap (alternate Ys) (WithLp.toLp 2 (x, (0 : ℝ))) = WithLp.toLp 2 (wordMap Ys x, 0) ∧
      loss (alternate Ys) (WithLp.toLp 2 (x, (0 : ℝ))) = loss Ys x := by
  have endpoint : ∀ (Ys : List (Projection E)) (x : E),
      wordMap (alternate Ys) (WithLp.toLp 2 (x, (0 : ℝ))) = WithLp.toLp 2 (wordMap Ys x, 0) := by
    intro Ys
    induction Ys with
    | nil => intro x; rfl
    | cons Y Ys ih => intro x; exact ih (Y x)
  refine ⟨endpoint Ys x, ?_⟩
  have long := word_loss (alternate Ys) (WithLp.toLp 2 (x, (0 : ℝ)))
  have short := word_loss Ys x
  rw [endpoint, norm_sq_toLp_zero, norm_sq_toLp_zero] at long
  linarith

end Embedding

section Rotating

/-- For every `K` there are a closed word on the projector `base`, a unit read `e`, and an input
`v`, with `e`, `v`, and the endpoint fixed by `base`, such that every consecutive pair of
`base :: w` has the pairwise certificate with coefficient one while the absolute signed read
change exceeds `K` times the root of twice the loss. -/
theorem no_uniform_pairwise_ledger (K : ℝ) :
    ∃ (base : Projection (WithLp 2 (Plane × ℝ))) (w : List (Projection (WithLp 2 (Plane × ℝ))))
      (e v : WithLp 2 (Plane × ℝ)),
      ‖e‖ = 1 ∧ base e = e ∧ base v = v ∧ base (wordMap w v) = wordMap w v ∧
      (base :: w).IsChain (PairwiseCertificate e 1) ∧
      K * Real.sqrt (2 * loss w v) < |⟪e, wordMap w v - v⟫_ℝ| := by
  obtain ⟨n, hn, large⟩ : ∃ n : ℕ, 2 ≤ n ∧ K ^ 2 * (2 * loss (word n) (u 0)) <
      (wordMap (word n) (u 0) 0 - u 0 0) ^ 2 := by
    by_contra! small
    exact no_uniform_squared_coefficient ⟨K ^ 2, small⟩
  let v : WithLp 2 (Plane × ℝ) := WithLp.toLp 2 (u 0, 0)
  have unit : ‖v‖ = 1 := by
    have square : ‖v‖ ^ 2 = 1 := by
      rw [norm_sq_toLp_zero, ← real_inner_self_eq_norm_sq, u_unit]
    nlinarith [norm_nonneg v]
  obtain ⟨endpoint, same⟩ := alternate_apply (word n) (u 0)
  have read : ⟪v, wordMap (alternate (word n)) v - v⟫_ℝ =
      wordMap (word n) (u 0) 0 - u 0 0 := by
    rw [endpoint, WithLp.prod_inner_apply]
    change ⟪u 0, wordMap (word n) (u 0) - u 0⟫_ℝ + ⟪(0 : ℝ), 0 - 0⟫_ℝ = _
    rw [sub_self, inner_zero_right, add_zero,
      RemeshingProjectionLedgerControls.read_eq_coordinate hn]
  refine ⟨flat, alternate (word n), v, v, unit, rfl, rfl, ?_, ?_, ?_⟩
  · rw [endpoint]
    rfl
  · simpa only [unit] using alternate_isChain (word n) v rfl
  · rw [same, read]
    have energy := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (loss_nonnegative (word n) (u 0))
    apply (abs_lt_of_sq_lt_sq' _ (abs_nonneg _)).2
    rw [mul_pow, Real.sq_sqrt energy, sq_abs]
    exact large

end Rotating

section SourceContainment

private noncomputable def axis (i : Fin 2) : Plane := EuclideanSpace.single i 1

private theorem axis_inner (i j : Fin 2) :
    ⟪axis i, axis j⟫_ℝ = if i = j then 1 else 0 := by
  simp [axis, EuclideanSpace.inner_single_left]

private noncomputable def line (q : Plane) : Projection Plane :=
  Projection.ofSubmodule (Submodule.span ℝ {q})

private theorem line_apply (q x : Plane) : line q x = (⟪q, x⟫_ℝ / ‖q‖ ^ 2) • q :=
  Submodule.starProjection_singleton ℝ x

/-- There are planar projectors `start`, `p`, `q`, a family `common`, a read `e`, and an input
`x` such that the start fixes the input and the range of `common 0`, the target of step `j` of
`[p, q]` fixes the range of `common k` whenever `k ≤ j`, and both consecutive pairs of
`start :: [p, q]` have the static certificate for `common k` with coefficient zero, while `p`,
the source of step one, does not fix the range of `common 1`. Step one fails the ledger for
`common 1` with coefficient zero, and the signed read change is `-1`. -/
theorem source_containment_needed :
    ∃ (start p q : Projection Plane) (common : ℕ → Projection Plane) (e x : Plane),
      start x = x ∧ (∀ y, start (common 0 y) = common 0 y) ∧
      (∀ k j (hj : j < [p, q].length), k ≤ j → ∀ y, [p, q][j] (common k y) = common k y) ∧
      EachPair (fun k source target => PairCertificate source target (common k) e 0)
        start [p, q] ∧
      ¬ (∀ y, p (common 1 y) = common 1 y) ∧
      ¬ EachStep (fun k => LedgerStep (common k) e 0) [p, q] x ∧
      ⟪e, wordMap [p, q] x - x⟫_ℝ = -1 := by
  let v := axis 0
  let g := axis 1
  have vv : ⟪v, v⟫_ℝ = 1 := (axis_inner 0 0).trans (if_pos rfl)
  have gg : ⟪g, g⟫_ℝ = 1 := (axis_inner 1 1).trans (if_pos rfl)
  have vg : ⟪v, g⟫_ℝ = 0 := by simp [v, g, axis_inner]
  have gv : ⟪g, v⟫_ℝ = 0 := (real_inner_comm v g).trans vg
  have v_sq : ‖v‖ ^ 2 = 1 := (real_inner_self_eq_norm_sq v).symm.trans vv
  have g_norm : ‖g‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg g), ← real_inner_self_eq_norm_sq, gg, Real.sqrt_one]
  let s := v + g
  have vs : ⟪v, s⟫_ℝ = 1 := by simp only [s, inner_add_right, vv, vg, add_zero]
  have sv : ⟪s, v⟫_ℝ = 1 := (real_inner_comm v s).trans vs
  have gs : ⟪g, s⟫_ℝ = 1 := by simp only [s, inner_add_right, gv, gg, zero_add]
  have ss : ⟪s, s⟫_ℝ = 2 := by
    simp only [s, inner_add_left, inner_add_right, vv, vg, gv, gg]
    norm_num
  have s_sq : ‖s‖ ^ 2 = 2 := (real_inner_self_eq_norm_sq s).symm.trans ss
  have line_v (y : Plane) : line v y = ⟪v, y⟫_ℝ • v := by rw [line_apply, v_sq, div_one]
  have line_s_s : line s s = s := by rw [line_apply, ss, s_sq, div_self two_ne_zero, one_smul]
  have target_s : line v s = v := by rw [line_v, vs, one_smul]
  have residual : s - v = g := add_sub_cancel_left v g
  let common : ℕ → Projection Plane := fun k => if k = 0 then vanish else line v
  have common_zero : common 0 = vanish := if_pos rfl
  have common_one : common 1 = line v := if_neg one_ne_zero
  have vanish_apply (y : Plane) : (vanish : Projection Plane) y = 0 := rfl
  refine ⟨line s, line s, line v, common, g, s, line_s_s, ?_, ?_, ⟨?_, ?_, trivial⟩, ?_, ?_, ?_⟩
  · intro y
    rw [common_zero, vanish_apply, map_zero]
  · intro k j hj hk y
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j
    · interval_cases k
      change line s (common 0 y) = common 0 y
      rw [common_zero, vanish_apply, map_zero]
    · interval_cases k
      · change line v (common 0 y) = common 0 y
        rw [common_zero, vanish_apply, map_zero]
      · change line v (common 1 y) = common 1 y
        rw [common_one]
        exact (line v).idempotent y
  · intro y hy _
    change |⟪g, y - line s y⟫_ℝ| * ‖y‖ ≤ 0 * ‖y - line s y‖ ^ 2
    rw [hy, sub_self, inner_zero_right, abs_zero, zero_mul, zero_mul]
  · intro y hy hc
    change line v y = 0 at hc
    rw [line_v] at hc
    rw [line_apply, s_sq] at hy
    have hvy : ⟪v, y⟫_ℝ = 0 := by
      have h := congrArg (fun z => ⟪v, z⟫_ℝ) hc
      simpa only [real_inner_smul_right, vv, mul_one, inner_zero_right] using h
    have hsy : ⟪s, y⟫_ℝ = 0 := by
      have h := congrArg (fun z => ⟪v, z⟫_ℝ) hy
      simp only [real_inner_smul_right, vs, hvy, mul_one] at h
      linarith
    have zero : y = 0 := by rw [← hy, hsy, zero_div, zero_smul]
    change |⟪g, y - line v y⟫_ℝ| * ‖y‖ ≤ 0 * ‖y - line v y‖ ^ 2
    rw [zero, map_zero, sub_zero, norm_zero, mul_zero, zero_mul]
  · intro all
    have h := all v
    rw [common_one, line_v v, vv, one_smul, line_apply, s_sq, sv] at h
    have read := congrArg (fun z => ⟪g, z⟫_ℝ) h
    simp only [real_inner_smul_right, gs, gv] at read
    norm_num at read
  · rintro ⟨-, second, -⟩
    change LedgerStep (common 1) g 0 (line v) (line s s) at second
    unfold LedgerStep at second
    rw [common_one, line_s_s, target_s, residual, gg, abs_one, g_norm] at second
    norm_num at second
  · change ⟪g, line v (line s s) - s⟫_ℝ = -1
    rw [line_s_s, target_s, inner_sub_right, gv, gs]
    norm_num

end SourceContainment

section FixtureB

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The projector onto the span of two orthogonal vectors `u` and `v` with nonzero norms. -/
noncomputable def plane (u v : H) (hu : ⟪u, u⟫_ℝ ≠ 0) (hv : ⟪v, v⟫_ℝ ≠ 0) (uv : ⟪u, v⟫_ℝ = 0) :
    Projection H where
  toLinearMap :=
    { toFun := fun x => (⟪u, x⟫_ℝ / ⟪u, u⟫_ℝ) • u + (⟪v, x⟫_ℝ / ⟪v, v⟫_ℝ) • v
      map_add' := fun x y => by
        simp only [inner_add_right, add_div, add_smul]
        abel
      map_smul' := fun a x => by
        simp only [real_inner_smul_right, mul_div_assoc, smul_add, smul_smul, RingHom.id_apply] }
  symmetric := fun x y => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm u x, real_inner_comm v x]
    ring
  idempotent := fun x => by
    have vu : ⟪v, u⟫_ℝ = 0 := (real_inner_comm u v).trans uv
    simp only [LinearMap.coe_mk, AddHom.coe_mk, inner_add_right, real_inner_smul_right, uv, vu,
      mul_zero, add_zero, zero_add]
    rw [div_mul_cancel₀ _ hu, div_mul_cancel₀ _ hv]

theorem plane_apply (u v : H) (hu : ⟪u, u⟫_ℝ ≠ 0) (hv : ⟪v, v⟫_ℝ ≠ 0) (uv : ⟪u, v⟫_ℝ = 0)
    (x : H) : plane u v hu hv uv x = (⟪u, x⟫_ℝ / ⟪u, u⟫_ℝ) • u + (⟪v, x⟫_ℝ / ⟪v, v⟫_ℝ) • v :=
  rfl

/-- The standard unit vector with index `i` in four-dimensional Euclidean space. -/
noncomputable def unit (i : Fin 4) : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single i 1

theorem unit_inner (i j : Fin 4) : ⟪unit i, unit j⟫_ℝ = if i = j then 1 else 0 := by
  simp [unit, EuclideanSpace.inner_single_left]

private theorem unit_values :
    ⟪unit 0, unit 0⟫_ℝ = 1 ∧ ⟪unit 1, unit 1⟫_ℝ = 1 ∧ ⟪unit 2, unit 2⟫_ℝ = 1 ∧
      ⟪unit 0, unit 1⟫_ℝ = 0 ∧ ⟪unit 1, unit 0⟫_ℝ = 0 ∧ ⟪unit 2, unit 0⟫_ℝ = 0 ∧
      ⟪unit 2, unit 1⟫_ℝ = 0 ∧ ⟪unit 3, unit 0⟫_ℝ = 0 ∧ ⟪unit 3, unit 1⟫_ℝ = 0 ∧
      ⟪unit 3, unit 3⟫_ℝ = 1 ∧ ⟪unit 0, unit 3⟫_ℝ = 0 ∧ ⟪unit 1, unit 3⟫_ℝ = 0 ∧
      ⟪unit 2, unit 3⟫_ℝ = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | exact (unit_inner _ _).trans (if_pos rfl)
    | exact (unit_inner _ _).trans (if_neg (by decide))

/-- The vector `q • unit 1 + unit 3`. -/
noncomputable def slant (q : ℝ) : EuclideanSpace ℝ (Fin 4) := q • unit 1 + unit 3

private theorem slant_inner (q : ℝ) :
    ⟪unit 0, slant q⟫_ℝ = 0 ∧ ⟪unit 1, slant q⟫_ℝ = q ∧ ⟪unit 2, slant q⟫_ℝ = 0 ∧
      ⟪unit 3, slant q⟫_ℝ = 1 ∧ ⟪slant q, slant q⟫_ℝ = q ^ 2 + 1 := by
  obtain ⟨u00, u11, u22, u01, u10, u20, u21, u30, u31, u33, u03, u13, u23⟩ := unit_values
  simp only [slant, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    u11, u01, u21, u31, u33, u03, u13, u23]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

private theorem slant_ne (q : ℝ) : ⟪slant q, slant q⟫_ℝ ≠ 0 := by
  rw [(slant_inner q).2.2.2.2]
  positivity

/-- The projector onto the span of `unit 0` and `unit 1`. -/
noncomputable def fixtureA : Projection (EuclideanSpace ℝ (Fin 4)) :=
  plane (unit 0) (unit 1) (by rw [unit_values.1]; norm_num) (by rw [unit_values.2.1]; norm_num)
    unit_values.2.2.2.1

/-- The projector onto the span of `unit 2` and `slant q`. -/
noncomputable def fixtureB (q : ℝ) : Projection (EuclideanSpace ℝ (Fin 4)) :=
  plane (unit 2) (slant q) (by rw [unit_values.2.2.1]; norm_num) (slant_ne q)
    (slant_inner q).2.2.1

/-- The projector onto the span of `unit 0` and `slant q`. -/
noncomputable def fixtureC (q : ℝ) : Projection (EuclideanSpace ℝ (Fin 4)) :=
  plane (unit 0) (slant q) (by rw [unit_values.1]; norm_num) (slant_ne q) (slant_inner q).1

private theorem combo_inner (i : Fin 4) (a b : ℝ) :
    ⟪unit i, a • unit 0 + b • unit 1⟫_ℝ = a * ⟪unit i, unit 0⟫_ℝ + b * ⟪unit i, unit 1⟫_ℝ := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]

private theorem fixtureA_fixed {y : EuclideanSpace ℝ (Fin 4)} (hy : fixtureA y = y) :
    y = ⟪unit 0, y⟫_ℝ • unit 0 + ⟪unit 1, y⟫_ℝ • unit 1 := by
  have image : fixtureA y = ⟪unit 0, y⟫_ℝ • unit 0 + ⟪unit 1, y⟫_ℝ • unit 1 := by
    change (⟪unit 0, y⟫_ℝ / ⟪unit 0, unit 0⟫_ℝ) • unit 0 +
      (⟪unit 1, y⟫_ℝ / ⟪unit 1, unit 1⟫_ℝ) • unit 1 = _
    rw [unit_values.1, unit_values.2.1, div_one, div_one]
  rw [← image, hy]

private theorem fixtureB_on_A (q a b : ℝ) :
    ⟪unit 0, (a • unit 0 + b • unit 1) - fixtureB q (a • unit 0 + b • unit 1)⟫_ℝ = a ∧
      ‖a • unit 0 + b • unit 1‖ ^ 2 = a ^ 2 + b ^ 2 ∧
      ‖(a • unit 0 + b • unit 1) - fixtureB q (a • unit 0 + b • unit 1)‖ ^ 2 =
        a ^ 2 + b ^ 2 / (q ^ 2 + 1) ∧
      ⟪unit 3, fixtureB q (a • unit 0 + b • unit 1)⟫_ℝ = q * b / (q ^ 2 + 1) := by
  obtain ⟨u00, u11, u22, u01, u10, u20, u21, u30, u31, u33, u03, u13, u23⟩ := unit_values
  obtain ⟨s0, s1, s2, s3, ss⟩ := slant_inner q
  have positive : 0 < q ^ 2 + 1 := by positivity
  set y := a • unit 0 + b • unit 1 with hy
  have ys : ⟪slant q, y⟫_ℝ = q * b := by
    rw [hy, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm,
      s0, real_inner_comm, s1]
    ring
  have image : fixtureB q y = (q * b / (q ^ 2 + 1)) • slant q := by
    change (⟪unit 2, y⟫_ℝ / ⟪unit 2, unit 2⟫_ℝ) • unit 2 +
      (⟪slant q, y⟫_ℝ / ⟪slant q, slant q⟫_ℝ) • slant q = _
    rw [hy, combo_inner, u20, u21, ← hy, ys, ss]
    simp
  have yy : ⟪y, y⟫_ℝ = a ^ 2 + b ^ 2 := by
    rw [hy, inner_add_left, real_inner_smul_left, real_inner_smul_left, combo_inner, combo_inner,
      u00, u01, u10, u11]
    ring
  refine ⟨?_, by rw [← real_inner_self_eq_norm_sq, yy], ?_, ?_⟩
  · rw [image, inner_sub_right, real_inner_smul_right, s0, hy, combo_inner, u00, u01]
    ring
  · rw [← real_inner_self_eq_norm_sq, image, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (slant q) y, ys, ss, yy]
    field_simp
    ring
  · rw [image, real_inner_smul_right, s3, mul_one]

/-- For `1 ≤ q`, the only field fixed by both `fixtureA` and `fixtureB q` is zero. For `1 ≤ q`,
the least coefficient of the static pair certificate of `fixtureA`, `fixtureB q` relative to the
zero projector, with read `unit 0`, is `(q ^ 2 + 1) / (2 * q)`. For `1 ≤ q`, the residual budget
of the word `[fixtureB q, fixtureC q, fixtureA]` for `unit 0` is one, and the absolute signed read
change of every input is at most the root of twice the loss. -/
theorem fixtureB_constant {q : ℝ} (hq : 1 ≤ q) :
    (∀ z, fixtureA z = z → fixtureB q z = z → z = 0) ∧
      IsLeast {c : ℝ | PairCertificate fixtureA (fixtureB q) vanish (unit 0) c}
        ((q ^ 2 + 1) / (2 * q)) ∧
      readBudget [fixtureB q, fixtureC q, fixtureA] (unit 0) = 1 ∧
      ∀ x, |⟪unit 0, wordMap [fixtureB q, fixtureC q, fixtureA] x - x⟫_ℝ| ≤
        Real.sqrt (2 * loss [fixtureB q, fixtureC q, fixtureA] x) := by
  have q_pos : 0 < q := by linarith
  have positive : 0 < q ^ 2 + 1 := by positivity
  obtain ⟨u00, u11, u22, u01, u10, u20, u21, u30, u31, u33, u03, u13, u23⟩ := unit_values
  obtain ⟨s0, s1, s2, s3, ss⟩ := slant_inner q
  have budget : readBudget [fixtureB q, fixtureC q, fixtureA] (unit 0) = 1 := by
    have b0 : fixtureB q (unit 0) = 0 := by
      change (⟪unit 2, unit 0⟫_ℝ / ⟪unit 2, unit 2⟫_ℝ) • unit 2 +
        (⟪slant q, unit 0⟫_ℝ / ⟪slant q, slant q⟫_ℝ) • slant q = 0
      rw [real_inner_comm (unit 0) (slant q), s0, u20]
      simp
    have c0 : fixtureC q (unit 0) = unit 0 := by
      change (⟪unit 0, unit 0⟫_ℝ / ⟪unit 0, unit 0⟫_ℝ) • unit 0 +
        (⟪slant q, unit 0⟫_ℝ / ⟪slant q, slant q⟫_ℝ) • slant q = unit 0
      rw [real_inner_comm (unit 0) (slant q), s0, u00]
      simp
    have a0 : fixtureA (unit 0) = unit 0 := by
      change (⟪unit 0, unit 0⟫_ℝ / ⟪unit 0, unit 0⟫_ℝ) • unit 0 +
        (⟪unit 1, unit 0⟫_ℝ / ⟪unit 1, unit 1⟫_ℝ) • unit 1 = unit 0
      rw [u00, u10]
      simp
    have n0 : ‖unit 0‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, u00]
    simp only [readBudget, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, b0, c0, a0,
      sub_zero, sub_self, norm_zero, n0]
    norm_num
  refine ⟨?_, ⟨?_, ?_⟩, budget, ?_⟩
  · intro z hA hB
    have form := fixtureA_fixed hA
    obtain ⟨first, -, -, last⟩ := fixtureB_on_A q ⟪unit 0, z⟫_ℝ ⟪unit 1, z⟫_ℝ
    rw [← form, hB, sub_self, inner_zero_right] at first
    rw [← form, hB] at last
    have z3 : ⟪unit 3, z⟫_ℝ = 0 := by
      rw [form, combo_inner, u30, u31]
      ring
    rw [z3, eq_div_iff positive.ne', zero_mul] at last
    have b_zero : ⟪unit 1, z⟫_ℝ = 0 := by
      rcases mul_eq_zero.mp last.symm with h | h
      · exact absurd h q_pos.ne'
      · exact h
    rw [form, ← first, b_zero, zero_smul, zero_smul, add_zero]
  · intro y hy _
    obtain ⟨read, norm_y, norm_r, -⟩ := fixtureB_on_A q ⟪unit 0, y⟫_ℝ ⟪unit 1, y⟫_ℝ
    rw [← fixtureA_fixed hy] at read norm_y norm_r
    rw [read, norm_r]
    set a := ⟪unit 0, y⟫_ℝ
    set b := ⟪unit 1, y⟫_ℝ
    have root : ‖y‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
      rw [← norm_y, Real.sqrt_sq (norm_nonneg y)]
    rw [root]
    have S := Real.sq_sqrt (add_nonneg (sq_nonneg a) (sq_nonneg b))
    have rhs : (q ^ 2 + 1) / (2 * q) * (a ^ 2 + b ^ 2 / (q ^ 2 + 1)) =
        ((q ^ 2 + 1) * a ^ 2 + b ^ 2) / (2 * q) := by
      field_simp
    rw [rhs, le_div_iff₀ (by positivity)]
    have key : (|a| * Real.sqrt (a ^ 2 + b ^ 2) * (2 * q)) ^ 2 ≤
        ((q ^ 2 + 1) * a ^ 2 + b ^ 2) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs, S]
      nlinarith [sq_nonneg ((q ^ 2 - 1) * a ^ 2 - b ^ 2)]
    have lhs0 : 0 ≤ |a| * Real.sqrt (a ^ 2 + b ^ 2) * (2 * q) := by positivity
    have rhs0 : 0 ≤ (q ^ 2 + 1) * a ^ 2 + b ^ 2 := by positivity
    exact (pow_le_pow_iff_left₀ lhs0 rhs0 two_ne_zero).mp key
  · intro c hc
    set r := Real.sqrt (q ^ 2 - 1) with hr
    have r_sq : r ^ 2 = q ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    obtain ⟨read, norm_y, norm_r, -⟩ := fixtureB_on_A q 1 r
    have fixed : fixtureA ((1 : ℝ) • unit 0 + r • unit 1) = (1 : ℝ) • unit 0 + r • unit 1 := by
      change (⟪unit 0, (1 : ℝ) • unit 0 + r • unit 1⟫_ℝ / ⟪unit 0, unit 0⟫_ℝ) • unit 0 +
        (⟪unit 1, (1 : ℝ) • unit 0 + r • unit 1⟫_ℝ / ⟪unit 1, unit 1⟫_ℝ) • unit 1 = _
      rw [combo_inner, combo_inner, u00, u01, u10, u11]
      congr 2 <;> ring
    have bound := hc _ fixed rfl
    change |⟪unit 0, ((1 : ℝ) • unit 0 + r • unit 1) -
        fixtureB q ((1 : ℝ) • unit 0 + r • unit 1)⟫_ℝ| * ‖(1 : ℝ) • unit 0 + r • unit 1‖ ≤
      c * ‖((1 : ℝ) • unit 0 + r • unit 1) - fixtureB q ((1 : ℝ) • unit 0 + r • unit 1)‖ ^ 2
      at bound
    have y_norm : ‖(1 : ℝ) • unit 0 + r • unit 1‖ = q := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_y, r_sq,
        show (1 : ℝ) ^ 2 + (q ^ 2 - 1) = q ^ 2 by ring, Real.sqrt_sq q_pos.le]
    rw [read, norm_r, r_sq, y_norm, abs_one, one_mul] at bound
    have simplified : (1 : ℝ) ^ 2 + (q ^ 2 - 1) / (q ^ 2 + 1) = 2 * q ^ 2 / (q ^ 2 + 1) := by
      field_simp
      ring
    rw [simplified, mul_div_assoc', le_div_iff₀ positive] at bound
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · intro x
    have read := signed_read_le [fixtureB q, fixtureC q, fixtureA] (unit 0) x
    rwa [budget, Real.sqrt_one, one_mul] at read

end FixtureB

end Max.RemeshingProjectionFutureLedgerControls

/-- info: 'Max.RemeshingProjectionFutureLedgerControls.alternate_isChain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionFutureLedgerControls.alternate_isChain

/-- info: 'Max.RemeshingProjectionFutureLedgerControls.no_uniform_pairwise_ledger' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionFutureLedgerControls.no_uniform_pairwise_ledger

/-- info: 'Max.RemeshingProjectionFutureLedgerControls.source_containment_needed' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionFutureLedgerControls.source_containment_needed

/-- info: 'Max.RemeshingProjectionFutureLedgerControls.fixtureB_constant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionFutureLedgerControls.fixtureB_constant
