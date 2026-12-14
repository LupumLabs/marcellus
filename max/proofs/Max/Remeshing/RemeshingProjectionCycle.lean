import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Orthogonal projection words in one physical metric

Each move is an actual self-adjoint idempotent in the common real inner
product. The word is in chronological order. Loss is half the sum of squared
residuals. A retrace compares the operators in order, including their metric
and constraint spaces. Mesh assembly and executable admission are separate.
-/

namespace Max.RemeshingProjectionCycle

open Function
open scoped InnerProductSpace

set_option autoImplicit false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Projection (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  toLinearMap : H →ₗ[ℝ] H
  symmetric : toLinearMap.IsSymmetric
  idempotent : ∀ x, toLinearMap (toLinearMap x) = toLinearMap x

instance : CoeFun (Projection H) (fun _ => H → H) := ⟨fun p => p.toLinearMap⟩

noncomputable def Projection.ofSubmodule (K : Submodule ℝ H) [K.HasOrthogonalProjection] :
    Projection H where
  toLinearMap := K.starProjection.toLinearMap
  symmetric := K.starProjection_isSymmetric
  idempotent := fun x => Submodule.starProjection_eq_self_iff.mpr (by simp)

theorem Projection.pythagoras (p : Projection H) (x : H) :
    ‖x‖ ^ 2 = ‖p x‖ ^ 2 + ‖x - p x‖ ^ 2 := by
  have orthogonal : ⟪p x, x - p x⟫_ℝ = 0 := by
    rw [inner_sub_right, show ⟪p x, x⟫_ℝ = ⟪x, p x⟫_ℝ from p.symmetric x x,
      show ⟪p x, p x⟫_ℝ = ⟪x, p (p x)⟫_ℝ from p.symmetric x (p x), p.idempotent, sub_self]
  have vec : p x + (x - p x) = x := by abel
  simpa only [vec, pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real orthogonal

theorem Projection.sq_contraction (p : Projection H) (x : H) : ‖p x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [p.pythagoras x]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem Projection.residual_sq_le (p : Projection H) (x : H) : ‖x - p x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [p.pythagoras x]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem Projection.residual_le_of_fixed (p : Projection H) (x y : H) (fixed : p y = y) :
    ‖x - p x‖ ≤ ‖x - y‖ := by
  have line : p (x - y) = p x - y := by
    rw [show p (x - y) = p x - p y from p.toLinearMap.map_sub x y, fixed]
  have bound := p.residual_sq_le (x - y)
  rw [line, sub_sub_sub_cancel_right] at bound
  nlinarith [norm_nonneg (x - p x), norm_nonneg (x - y)]

/-- Compose the physical projectors in the order their targets are visited. -/
def wordMap : List (Projection H) → H →ₗ[ℝ] H
  | [] => LinearMap.id
  | p :: w => (wordMap w).comp p.toLinearMap

@[simp] theorem wordMap_nil (x : H) : wordMap [] x = x := rfl
@[simp] theorem wordMap_cons (p : Projection H) (w : List (Projection H)) (x : H) :
    wordMap (p :: w) x = wordMap w (p x) := rfl
@[simp] theorem wordMap_single (p : Projection H) (x : H) : wordMap [p] x = p x := rfl

theorem wordMap_append (u v : List (Projection H)) (x : H) :
    wordMap (u ++ v) x = wordMap v (wordMap u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons p u ih => exact ih (p x)

theorem wordMap_sq_contraction (w : List (Projection H)) (x : H) :
    ‖wordMap w x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  induction w generalizing x with
  | nil => exact le_rfl
  | cons p w ih => exact (ih (p x)).trans (p.sq_contraction x)

theorem wordMap_contraction (w : List (Projection H)) (x : H) :
    ‖wordMap w x‖ ≤ ‖x‖ := by
  nlinarith [wordMap_sq_contraction w x, norm_nonneg (wordMap w x), norm_nonneg x]

theorem wordMap_fixes (w : List (Projection H)) (x : H)
    (fixed : ∀ p ∈ w, p x = x) : wordMap w x = x := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rw [wordMap_cons, fixed p (List.mem_cons_self ..)]
    exact ih (fun q hq => fixed q (List.mem_cons_of_mem _ hq))

/-- Accumulated physical energy loss, including the factor of one half. -/
noncomputable def loss : List (Projection H) → H → ℝ
  | [], _ => 0
  | p :: w, x => ‖x - p x‖ ^ 2 / 2 + loss w (p x)

theorem word_loss (w : List (Projection H)) (x : H) :
    2 * loss w x = ‖x‖ ^ 2 - ‖wordMap w x‖ ^ 2 := by
  induction w generalizing x with
  | nil => simp [loss]
  | cons p w ih =>
    simp only [loss, wordMap_cons, mul_add]
    linarith [p.pythagoras x, ih (p x)]

theorem loss_nonnegative (w : List (Projection H)) (x : H) : 0 ≤ loss w x := by
  linarith [word_loss w x, wordMap_sq_contraction w x]

/-- Zero accumulated loss forces every move to leave the field fixed. -/
theorem zero_loss_iff (w : List (Projection H)) (x : H) :
    loss w x = 0 ↔ ∀ p ∈ w, p x = x := by
  constructor
  · induction w with
    | nil => simp
    | cons p w ih =>
      intro hz
      change ‖x - p x‖ ^ 2 / 2 + loss w (p x) = 0 at hz
      have root : ‖x - p x‖ = 0 := by
        nlinarith [loss_nonnegative w (p x), sq_nonneg ‖x - p x‖]
      have fixed : p x = x := (sub_eq_zero.mp (norm_eq_zero.mp root)).symm
      have tail : loss w x = 0 := by simpa [root, fixed] using hz
      intro q hq
      rcases List.mem_cons.mp hq with h | h
      · exact h ▸ fixed
      · exact ih tail q h
  · intro fixed
    have value := word_loss w x
    rw [wordMap_fixes w x fixed] at value
    linarith

theorem identity_insertion (u v : List (Projection H)) (p : Projection H) (x : H)
    (fixed : p (wordMap u x) = wordMap u x) :
    wordMap (u ++ [p] ++ v) x = wordMap (u ++ v) x ∧
      loss (u ++ [p] ++ v) x = loss (u ++ v) x := by
  have value : wordMap (u ++ [p] ++ v) x = wordMap (u ++ v) x := by
    simp only [wordMap_append, wordMap_single, fixed]
  refine ⟨value, ?_⟩
  have eq := word_loss (u ++ [p] ++ v) x
  rw [value] at eq
  linarith [word_loss (u ++ v) x]

/-- Reversing the chronological order gives the physical adjoint. -/
theorem wordMap_reverse_inner (w : List (Projection H)) (x y : H) :
    ⟪wordMap w x, y⟫_ℝ = ⟪x, wordMap w.reverse y⟫_ℝ := by
  induction w generalizing x y with
  | nil => rfl
  | cons p w ih =>
    rw [wordMap_cons, List.reverse_cons, wordMap_append, wordMap_single, ih]
    exact p.symmetric x (wordMap w.reverse y)

/-- The effective retrace, without a duplicate projector at the turning point. -/
def retrace (base : Projection H) (path : List (Projection H)) (tip : Projection H) :
    List (Projection H) := path ++ [tip] ++ path.reverse ++ [base]

/-- The base projector and duplicate at the tip give the complete forward/reverse factor. -/
theorem retrace_eq_factor (base : Projection H) (path : List (Projection H))
    (tip : Projection H) (x : H) :
    wordMap (retrace base path tip) (base x) =
      wordMap ((base :: (path ++ [tip])) ++ (base :: (path ++ [tip])).reverse) x := by
  simp [retrace, wordMap_append, tip.idempotent]

private theorem retrace_fixes_base (base : Projection H) (path : List (Projection H))
    (tip : Projection H) (x : H) :
    base (wordMap (retrace base path tip) x) = wordMap (retrace base path tip) x := by
  simp only [retrace, wordMap_append, wordMap_single, base.idempotent]

private theorem firm_factor (w : List (Projection H)) (x : H) :
    ‖wordMap (w ++ w.reverse) x‖ ^ 2 ≤ ⟪x, wordMap (w ++ w.reverse) x⟫_ℝ := by
  rw [wordMap_append, ← wordMap_reverse_inner w x (wordMap w x), real_inner_self_eq_norm_sq]
  exact wordMap_sq_contraction w.reverse (wordMap w x)

private theorem symmetric_factor (w : List (Projection H)) (x y : H) :
    ⟪wordMap (w ++ w.reverse) x, y⟫_ℝ = ⟪x, wordMap (w ++ w.reverse) y⟫_ℝ := by
  rw [wordMap_append, wordMap_reverse_inner w.reverse, List.reverse_reverse,
    wordMap_reverse_inner w, wordMap_append]

private theorem firm_iterate (T : H → H)
    (symmetric : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (contractive : ∀ x, ‖T x‖ ^ 2 ≤ ‖x‖ ^ 2)
    (firm : ∀ x, ‖T x‖ ^ 2 ≤ ⟪x, T x⟫_ℝ) :
    ∀ (n : ℕ) (x : H), ‖(T^[n]) x‖ ^ 2 ≤ ⟪x, (T^[n]) x⟫_ℝ := by
  apply Nat.twoStepInduction
  · intro x
    simp only [iterate_zero_apply, real_inner_self_eq_norm_sq, le_refl]
  · simpa only [iterate_one] using firm
  · intro n ih _ x
    rw [iterate_succ_apply' T (n + 1), iterate_succ_apply T n]
    exact (contractive ((T^[n]) (T x))).trans ((ih (T x)).trans_eq (symmetric x _))

private theorem displacement_of_firm {x y : H} (firm : ‖y‖ ^ 2 ≤ ⟪x, y⟫_ℝ) :
    ‖y - x‖ ^ 2 ≤ ‖x‖ ^ 2 - ‖y‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_comm x y]
  linarith

/-- Repetition of the identical effective retrace, in chronological order. -/
def repeatedRetrace (base : Projection H) (path : List (Projection H))
    (tip : Projection H) (n : ℕ) : List (Projection H) :=
  (List.replicate n (retrace base path tip)).flatten

theorem repeated_retrace_bound (base : Projection H) (path : List (Projection H))
    (tip : Projection H) (n : ℕ) (x : H) (fixed : base x = x) :
    ‖wordMap (repeatedRetrace base path tip n) x - x‖ ^ 2 ≤
      2 * loss (repeatedRetrace base path tip n) x := by
  let w := base :: (path ++ [tip])
  let T : H → H := wordMap (w ++ w.reverse)
  have actual : ∀ (n : ℕ) (z : H), base z = z →
      wordMap (repeatedRetrace base path tip n) z = (T^[n]) z := by
    intro k
    induction k with
    | zero => intro z _; rfl
    | succ k ih =>
      intro z hz
      change wordMap (retrace base path tip ++ repeatedRetrace base path tip k) z = _
      rw [wordMap_append, ih _ (retrace_fixes_base base path tip z), iterate_succ_apply]
      have factor := retrace_eq_factor base path tip z
      rw [hz] at factor
      rw [factor]
  have bound := firm_iterate T (symmetric_factor w) (wordMap_sq_contraction (w ++ w.reverse))
    (firm_factor w) n x
  rw [word_loss, actual n x fixed]
  exact displacement_of_firm bound

theorem retrace_bound (base : Projection H) (path : List (Projection H))
    (tip : Projection H) (x : H) (fixed : base x = x) :
    ‖wordMap (retrace base path tip) x - x‖ ^ 2 ≤ 2 * loss (retrace base path tip) x := by
  simpa [repeatedRetrace] using repeated_retrace_bound base path tip 1 x fixed

theorem repeatedRetrace_apply (base : Projection H) (path : List (Projection H))
    (tip : Projection H) (n : ℕ) (x : H) :
    wordMap (repeatedRetrace base path tip n) x = ((wordMap (retrace base path tip))^[n]) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change wordMap (retrace base path tip ++ repeatedRetrace base path tip n) x = _
    rw [wordMap_append, ih, iterate_succ_apply]

private theorem two_targets_normalize (base other : Projection H) (x : H) (fixed : base x = x)
    (w : List (Projection H)) (members : ∀ p ∈ w, p = base ∨ p = other) :
    ∃ n : ℕ, wordMap w x = ((wordMap (retrace base [] other))^[n]) x ∨
      wordMap w x = other (((wordMap (retrace base [] other))^[n]) x) := by
  let T : H → H := wordMap (retrace base [] other)
  have applyT (z : H) : T z = base (other z) := rfl
  have baseFix (n : ℕ) : base ((T^[n]) x) = (T^[n]) x := by
    cases n with
    | zero => exact fixed
    | succ n =>
      rw [iterate_succ_apply', applyT]
      exact base.idempotent _
  change ∃ n, wordMap w x = (T^[n]) x ∨ wordMap w x = other ((T^[n]) x)
  induction w using List.reverseRecOn with
  | nil => exact ⟨0, Or.inl rfl⟩
  | append_singleton w p ih =>
    obtain ⟨n, old⟩ := ih (fun q hq => members q (List.mem_append_left _ hq))
    simp only [wordMap_append, wordMap_single]
    rcases members p (List.mem_append_right _ (List.mem_singleton_self _)) with h | h
    · subst p
      rcases old with old | old
      · exact ⟨n, Or.inl (by rw [old, baseFix])⟩
      · exact ⟨n + 1, Or.inl (by rw [old, iterate_succ_apply', applyT])⟩
    · subst p
      rcases old with old | old
      · exact ⟨n, Or.inr (by rw [old])⟩
      · exact ⟨n, Or.inr (by rw [old]; exact other.idempotent _)⟩

/-- Every closed word using two effective projectors obeys the same constant-one bound. -/
theorem two_targets_bound (base other : Projection H) (x : H) (fixed : base x = x)
    (w : List (Projection H)) (members : ∀ p ∈ w, p = base ∨ p = other)
    (finish : base (wordMap w x) = wordMap w x) :
    ‖wordMap w x - x‖ ^ 2 ≤ 2 * loss w x := by
  let T : H → H := wordMap (retrace base [] other)
  have applyT (z : H) : T z = base (other z) := rfl
  obtain ⟨n, endpoint⟩ := two_targets_normalize base other x fixed w members
  change wordMap w x = (T^[n]) x ∨ wordMap w x = other ((T^[n]) x) at endpoint
  have normalized : ∃ k, wordMap w x = (T^[k]) x := by
    rcases endpoint with direct | pending
    · exact ⟨n, direct⟩
    · refine ⟨n + 1, ?_⟩
      calc
        wordMap w x = base (wordMap w x) := finish.symm
        _ = (T^[n + 1]) x := by rw [pending, iterate_succ_apply', applyT]
  obtain ⟨k, common⟩ := normalized
  have identical : wordMap w x = wordMap (repeatedRetrace base [] other k) x :=
    common.trans (repeatedRetrace_apply base [] other k x).symm
  rw [word_loss, identical, ← word_loss]
  exact repeated_retrace_bound base [] other k x fixed

private noncomputable def lineProjection (u : H) (nonzero : ⟪u, u⟫_ℝ ≠ 0) : Projection H where
  toLinearMap :=
    { toFun := fun x => (⟪u, x⟫_ℝ / ⟪u, u⟫_ℝ) • u
      map_add' := fun x y => by simp [inner_add_right, add_div, add_smul]
      map_smul' := fun a x => by simp [real_inner_smul_right, smul_smul, mul_div_assoc] }
  symmetric := by
    intro x y
    dsimp
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm u x]
    ring
  idempotent := fun x => by
    dsimp
    rw [real_inner_smul_right, div_mul_cancel₀ _ nonzero]

/-- Even the same multiset of physical projectors does not identify a retrace.
The exactly reversed route has endpoint u/4, and the permuted route has endpoint zero. -/
theorem same_membership_distinct_return (u v : H) (uu : ⟪u, u⟫_ℝ = 1)
    (vv : ⟪v, v⟫_ℝ = 1) (uv : ⟪u, v⟫_ℝ = 0) :
    ∃ (A B C : Projection H), A u = u ∧
      (retrace A [C] B).Perm [C, C, B, A] ∧
      wordMap (retrace A [C] B) u = (1 / 4 : ℝ) • u ∧
      wordMap [C, C, B, A] u = 0 ∧
      wordMap (retrace A [C] B) u ≠ wordMap [C, C, B, A] u := by
  have vu := (real_inner_comm u v).trans uv
  have diagonal : ⟪u + v, u + v⟫_ℝ = 2 := by
    simp only [inner_add_left, inner_add_right, uu, vv, uv, vu]
    norm_num
  let A := lineProjection u (by rw [uu]; norm_num)
  let B := lineProjection v (by rw [vv]; norm_num)
  let C := lineProjection (u + v) (by rw [diagonal]; norm_num)
  have au : A u = u := by
    change (⟪u, u⟫_ℝ / ⟪u, u⟫_ℝ) • u = u
    rw [uu, div_one, one_smul]
  have av : A v = 0 := by
    change (⟪u, v⟫_ℝ / ⟪u, u⟫_ℝ) • u = 0
    rw [uv, zero_div, zero_smul]
  have bu : B u = 0 := by
    change (⟪v, u⟫_ℝ / ⟪v, v⟫_ℝ) • v = 0
    rw [vu, zero_div, zero_smul]
  have bv : B v = v := by
    change (⟪v, v⟫_ℝ / ⟪v, v⟫_ℝ) • v = v
    rw [vv, div_one, one_smul]
  have cu : C u = (1 / 2 : ℝ) • (u + v) := by
    change (⟪u + v, u⟫_ℝ / ⟪u + v, u + v⟫_ℝ) • (u + v) = _
    rw [inner_add_left, uu, vu, add_zero, diagonal]
  have cv : C v = (1 / 2 : ℝ) • (u + v) := by
    change (⟪u + v, v⟫_ℝ / ⟪u + v, u + v⟫_ℝ) • (u + v) = _
    rw [inner_add_left, uv, vv, zero_add, diagonal]
  have bcu : B (C u) = (1 / 2 : ℝ) • v := by
    rw [cu, B.toLinearMap.map_smul, B.toLinearMap.map_add, bu, bv, zero_add]
  have right : wordMap (retrace A [C] B) u = (1 / 4 : ℝ) • u := by
    change A (C (B (C u))) = _
    rw [bcu, C.toLinearMap.map_smul, cv, smul_smul,
      A.toLinearMap.map_smul, A.toLinearMap.map_add, au, av, add_zero]
    norm_num
  have wrong : wordMap [C, C, B, A] u = 0 := by
    change A (B (C (C u))) = 0
    rw [C.idempotent, bcu, A.toLinearMap.map_smul, av, smul_zero]
  refine ⟨A, B, C, au, List.Perm.cons C (List.Perm.swap C B [A]), right, wrong, ?_⟩
  rw [right, wrong]
  exact smul_ne_zero (by norm_num) (fun h => by simp [h] at uu)

end Max.RemeshingProjectionCycle
