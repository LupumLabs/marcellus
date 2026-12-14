import Max.BackwardEuler.RecurrentStepCertificate
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! # Observation error along a midpoint word and through a coarse waypoint -/

namespace Max.RemeshingObservationResidualWord

open LinearMap (BilinForm)
open RecurrentStepCertificate (Path)

set_option autoImplicit false

section Midpoint

variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y]

def denominator (h : K) (J : X →ₗ[K] X) : X →ₗ[K] X :=
  LinearMap.id - (h / 2) • J

/-- A solve for the actual midpoint denominator in both compositions. -/
structure CayleyStep (h : K) (J : X →ₗ[K] X) where
  solve : X →ₗ[K] X
  left : (denominator h J).comp solve = LinearMap.id
  right : solve.comp (denominator h J) = LinearMap.id

namespace CayleyStep

variable {h : K} {J : X →ₗ[K] X} (u : CayleyStep h J)

@[simp] theorem left_apply (x : X) : denominator h J (u.solve x) = x :=
  LinearMap.congr_fun u.left x

@[simp] theorem right_apply (x : X) : u.solve (denominator h J x) = x :=
  LinearMap.congr_fun u.right x

def advance : X →ₗ[K] X := u.solve.comp (LinearMap.id + (h / 2) • J)

theorem advance_eq : u.advance = (2 : K) • u.solve - LinearMap.id := by
  ext x
  have solved : u.solve x - (h / 2) • u.solve (J x) = x := by
    simpa only [denominator, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
      map_sub, map_smul] using u.right_apply x
  simp only [advance, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
    LinearMap.smul_apply, LinearMap.sub_apply, map_add, map_smul]
  calc
    _ = (2 : K) • u.solve x - (u.solve x - (h / 2) • u.solve (J x)) := by
      rw [two_smul]
      abel
    _ = _ := by rw [solved]

theorem advance_add (x : X) : u.advance x + x = (2 : K) • u.solve x := by
  rw [u.advance_eq, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, sub_add_cancel]

variable [CharZero K]

theorem advance_sub (x : X) : u.advance x - x = h • J (u.solve x) := by
  have solved : u.solve x - (h / 2) • J (u.solve x) = x := u.left_apply x
  have difference : u.solve x - x = (h / 2) • J (u.solve x) := by
    exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp solved).trans (add_comm _ _))
  calc
    _ = (2 : K) • (u.solve x - x) := by
      rw [u.advance_eq, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, two_smul,
        two_smul]
      abel
    _ = _ := by rw [difference, smul_smul, mul_comm 2 (h / 2), div_mul_cancel₀ h (by norm_num)]

end CayleyStep

def generatorDefect (B : X →ₗ[K] Y) (J : X →ₗ[K] X) (A : Y →ₗ[K] Y) : X →ₗ[K] Y :=
  B.comp J - A.comp B

variable [CharZero K] {h : K} {J : X →ₗ[K] X} {A : Y →ₗ[K] Y}
  (u : CayleyStep h J) (v : CayleyStep h A) (B : X →ₗ[K] Y)

/-- The one-step intertwining defect has the original solve on the right
and the reduced solve on the left. -/
theorem cayley_defect (x : X) :
    B (u.advance x) - v.advance (B x) =
      h • v.solve (generatorDefect B J A (u.solve x)) := by
  have original : B (u.solve x) - (h / 2) • B (J (u.solve x)) = B x := by
    simpa only [denominator, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
      map_sub, map_smul] using congrArg B (u.left_apply x)
  have reduced : denominator h A (B (u.solve x) - v.solve (B x)) =
      (h / 2) • generatorDefect B J A (u.solve x) := by
    rw [map_sub, v.left_apply, ← original]
    simp only [denominator, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
      generatorDefect, LinearMap.comp_apply, smul_sub]
    abel
  have solved : B (u.solve x) - v.solve (B x) =
      (h / 2) • v.solve (generatorDefect B J A (u.solve x)) := by
    simpa only [v.right_apply, map_smul] using congrArg v.solve reduced
  calc
    _ = (2 : K) • (B (u.solve x) - v.solve (B x)) := by
      rw [u.advance_eq, v.advance_eq]
      simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, map_sub,
        map_smul, smul_sub]
      abel
    _ = _ := by rw [solved, smul_smul, mul_comm 2 (h / 2), div_mul_cancel₀ h (by norm_num)]

/-- The midpoint error equation allows an existing error in the reduced state. -/
theorem midpoint_error (x : X) (y : Y) :
    let before := B x - y
    let after := B (u.advance x) - v.advance y
    after - before = (h / 2) • A (after + before) + h • generatorDefect B J A (u.solve x) := by
  dsimp only
  have sum : B (u.advance x) - v.advance y + (B x - y) =
      (2 : K) • (B (u.solve x) - v.solve y) := by
    calc
      _ = B (u.advance x + x) - (v.advance y + y) := by rw [map_add]; abel
      _ = _ := by rw [u.advance_add, v.advance_add, map_smul, smul_sub]
  rw [sum, map_smul, smul_smul, div_mul_cancel₀ h (by norm_num)]
  calc
    _ = B (u.advance x - x) - (v.advance y - y) := by rw [map_sub]; abel
    _ = _ := by
      rw [u.advance_sub, v.advance_sub]
      simp only [generatorDefect, LinearMap.sub_apply, LinearMap.comp_apply, map_smul, map_sub,
        smul_sub]
      abel

omit [CharZero K] in
private theorem quadratic_sub (Q : BilinForm K Y) (symm : Q.IsSymm) (a b : Y) :
    Q a a - Q b b = Q (a - b) (a + b) := by
  rw [BilinForm.sub_left, BilinForm.add_right, BilinForm.add_right, symm.eq b a]
  ring

/-- The change in squared error energy is the work of the defect at the midpoint. -/
theorem midpoint_error_work (Q : BilinForm K Y) (symm : Q.IsSymm)
    (skew : ∀ y, Q (A y) y = 0) (x : X) (y : Y) :
    let before := B x - y
    let after := B (u.advance x) - v.advance y
    Q after after - Q before before = h * Q (generatorDefect B J A (u.solve x)) (after + before) := by
  dsimp only
  rw [quadratic_sub Q symm, midpoint_error u v B, BilinForm.add_left, BilinForm.smul_left,
    BilinForm.smul_left, skew, mul_zero, zero_add]

end Midpoint

section Word

variable {X Y O : Type*} [NormedAddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [NormedAddCommGroup O] [NormedSpace ℝ O]
  {J : X →ₗ[ℝ] X} {A : Y →ₗ[ℝ] Y}

/-- The same duration is used for the two solves in each edge of the word. -/
structure MidpointPair (J : X →ₗ[ℝ] X) (A : Y →ₗ[ℝ] Y) where
  duration : ℝ
  original : CayleyStep duration J
  reduced : CayleyStep duration A

/-- The earliest edge acts first. -/
def wordMap {E S : Type*} [AddCommGroup S] [Module ℝ S] (step : E → S →ₗ[ℝ] S) :
    List E → S →ₗ[ℝ] S
  | [] => LinearMap.id
  | e :: rest => (wordMap step rest).comp (step e)

/-- List each edge with the exact suffix following that occurrence. -/
def edgeSuffixes {E : Type*} : List E → List (E × List E)
  | [] => []
  | e :: rest => (e, rest) :: edgeSuffixes rest

private theorem original_word_norm_le (word : List (MidpointPair J A))
    (contractive : ∀ e ∈ word, ∀ x, ‖e.original.advance x‖ ≤ ‖x‖) (x : X) :
    ‖wordMap (fun e => e.original.advance) word x‖ ≤ ‖x‖ := by
  induction word generalizing x with
  | nil => exact le_rfl
  | cons e rest ih =>
    exact (ih (fun f hf => contractive f (List.mem_cons_of_mem _ hf))
      (e.original.advance x)).trans (contractive e List.mem_cons_self x)

private theorem word_defect_le (B : X →ₗ[ℝ] Y) (C : Y →ₗ[ℝ] O)
    (word : List (MidpointPair J A)) (δ : MidpointPair J A → ℝ)
    (contractive : ∀ e ∈ word, ∀ x, ‖e.original.advance x‖ ≤ ‖x‖)
    (nonneg : ∀ e ∈ word, 0 ≤ δ e)
    (weighted : ∀ e tail, (e, tail) ∈ edgeSuffixes word → ∀ x,
      ‖C (wordMap (fun f => f.reduced.advance) tail
        (e.reduced.solve (generatorDefect B J A (e.original.solve x))))‖ ≤ δ e * ‖x‖)
    (x : X) :
    ‖C (B (wordMap (fun e => e.original.advance) word x) -
      wordMap (fun e => e.reduced.advance) word (B x))‖ ≤
      (word.map (fun e => |e.duration| * δ e)).sum * ‖x‖ := by
  induction word generalizing x with
  | nil => simp [wordMap]
  | cons e rest ih =>
    let U := wordMap (fun f : MidpointPair J A => f.original.advance) rest
    let V := wordMap (fun f : MidpointPair J A => f.reduced.advance) rest
    let cost := (rest.map (fun f => |f.duration| * δ f)).sum
    have costNonneg : 0 ≤ cost := by
      apply List.sum_nonneg
      intro value hv
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hv
      exact mul_nonneg (abs_nonneg _) (nonneg f (List.mem_cons_of_mem _ hf))
    have remaining := ih (fun f hf => contractive f (List.mem_cons_of_mem _ hf))
      (fun f hf => nonneg f (List.mem_cons_of_mem _ hf))
      (fun f tail hf => weighted f tail (List.mem_cons_of_mem _ hf)) (e.original.advance x)
    have first := weighted e rest List.mem_cons_self x
    change ‖C (B (U (e.original.advance x)) - V (e.reduced.advance (B x)))‖ ≤
      (|e.duration| * δ e + cost) * ‖x‖
    calc
      _ = ‖C (B (U (e.original.advance x)) - V (B (e.original.advance x))) +
          e.duration • C (V (e.reduced.solve (generatorDefect B J A (e.original.solve x))))‖ := by
        rw [← map_smul C, ← map_smul V, ← cayley_defect]
        simp only [map_sub]
        congr 1
        abel
      _ ≤ ‖C (B (U (e.original.advance x)) - V (B (e.original.advance x)))‖ +
          |e.duration| * ‖C (V (e.reduced.solve (generatorDefect B J A (e.original.solve x))))‖ := by
        rw [← Real.norm_eq_abs, ← norm_smul]
        exact norm_add_le _ _
      _ ≤ cost * ‖x‖ + |e.duration| * (δ e * ‖x‖) :=
        add_le_add (remaining.trans (mul_le_mul_of_nonneg_left (contractive e List.mem_cons_self x)
          costNonneg)) (mul_le_mul_of_nonneg_left first (abs_nonneg _))
      _ = _ := by ring

/-- Compare with the original terminal read using a uniform initial output
residual and an output-weighted defect bound for every actual reduced suffix. -/
theorem word_read_error_le (B : X →ₗ[ℝ] Y) (F : X →ₗ[ℝ] O) (C : Y →ₗ[ℝ] O)
    (word : List (MidpointPair J A)) {η : ℝ} (ηnonneg : 0 ≤ η)
    (δ : MidpointPair J A → ℝ) (nonneg : ∀ e ∈ word, 0 ≤ δ e)
    (contractive : ∀ e ∈ word, ∀ x, ‖e.original.advance x‖ ≤ ‖x‖)
    (output : ∀ x, ‖F x - C (B x)‖ ≤ η * ‖x‖)
    (weighted : ∀ e tail, (e, tail) ∈ edgeSuffixes word → ∀ x,
      ‖C (wordMap (fun f => f.reduced.advance) tail
        (e.reduced.solve (generatorDefect B J A (e.original.solve x))))‖ ≤ δ e * ‖x‖)
    (x : X) :
    ‖F (wordMap (fun e => e.original.advance) word x) -
      C (wordMap (fun e => e.reduced.advance) word (B x))‖ ≤
      (η + (word.map (fun e => |e.duration| * δ e)).sum) * ‖x‖ := by
  let U := wordMap (fun e => e.original.advance) word
  let V := wordMap (fun e => e.reduced.advance) word
  change ‖F (U x) - C (V (B x))‖ ≤ _
  calc
    _ = ‖(F (U x) - C (B (U x))) + C (B (U x) - V (B x))‖ := by
      rw [map_sub]
      congr 1
      abel
    _ ≤ ‖F (U x) - C (B (U x))‖ + ‖C (B (U x) - V (B x))‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add ((output (U x)).trans
        (mul_le_mul_of_nonneg_left (original_word_norm_le word contractive x) ηnonneg))
        (word_defect_le B C word δ contractive nonneg weighted x)

end Word

section Covariance

open scoped InnerProductSpace

namespace CayleyStep

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {h : ℝ} {J : X →ₗ[ℝ] X}

private theorem preserves_form (u : CayleyStep h J) (Q : BilinForm ℝ X) (symm : Q.IsSymm)
    (skew : ∀ x, Q (J x) x = 0) (x : X) : Q (u.advance x) (u.advance x) = Q x x := by
  apply sub_eq_zero.mp
  rw [quadratic_sub Q symm, u.advance_sub, u.advance_add, BilinForm.smul_left, BilinForm.smul_right,
    skew, mul_zero, mul_zero]

private theorem solve_form_le (u : CayleyStep h J) (Q : BilinForm ℝ X) (psd : Q.IsPosSemidef)
    (skew : ∀ x, Q (J x) x = 0) (x : X) : Q (u.solve x) (u.solve x) ≤ Q x x := by
  let y := u.solve x
  have solved : x = y - (h / 2) • J y := (u.left_apply x).symm
  have other : Q y (J y) = 0 := (psd.isSymm.eq y (J y)).trans (skew y)
  change Q y y ≤ Q x x
  rw [solved]
  simp only [BilinForm.sub_left, BilinForm.sub_right, BilinForm.smul_left, BilinForm.smul_right,
    skew y, other, mul_zero, sub_zero, zero_sub]
  nlinarith only [mul_nonneg (sq_nonneg (h / 2)) (psd.isNonneg.nonneg (J y))]

variable [FiniteDimensional ℝ X]

private noncomputable def adjointStep (u : CayleyStep h J) : CayleyStep h J.adjoint where
  solve := u.solve.adjoint
  left := by
    simpa only [denominator, LinearMap.adjoint_comp, map_sub, map_smulₛₗ, RCLike.conj_to_real,
      LinearMap.adjoint_id] using congrArg (fun f : X →ₗ[ℝ] X => f.adjoint) u.right
  right := by
    simpa only [denominator, LinearMap.adjoint_comp, map_sub, map_smulₛₗ, RCLike.conj_to_real,
      LinearMap.adjoint_id] using congrArg (fun f : X →ₗ[ℝ] X => f.adjoint) u.left

private theorem adjoint_advance (u : CayleyStep h J) : u.advance.adjoint = u.adjointStep.advance := by
  simp only [advance_eq, map_sub, map_smulₛₗ, RCLike.conj_to_real, LinearMap.adjoint_id, adjointStep]

end CayleyStep

variable {X Y O : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup O] [InnerProductSpace ℝ O] [FiniteDimensional ℝ O]
  {J : X →ₗ[ℝ] X} {A : Y →ₗ[ℝ] Y}

private theorem norm_apply_le_of_adjoint_sq (T : X →ₗ[ℝ] O) {a : ℝ} (aNonneg : 0 ≤ a)
    (bound : ∀ z, ‖T.adjoint z‖ ^ 2 ≤ a ^ 2 * ‖z‖ ^ 2) (x : X) : ‖T x‖ ≤ a * ‖x‖ := by
  by_cases zero : T x = 0
  · rw [zero, norm_zero]
    exact mul_nonneg aNonneg (norm_nonneg _)
  have dual : ‖T.adjoint (T x)‖ ≤ a * ‖T x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg aNonneg (norm_nonneg _))).mp
    rw [mul_pow]
    exact bound (T x)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr zero)
  calc
    ‖T x‖ * ‖T x‖ = ⟪T x, T x⟫_ℝ := by rw [real_inner_self_eq_norm_sq, pow_two]
    _ = ⟪x, T.adjoint (T x)⟫_ℝ := (T.adjoint_inner_right _ _).symm
    _ ≤ ‖x‖ * ‖T.adjoint (T x)‖ := real_inner_le_norm _ _
    _ ≤ ‖x‖ * (a * ‖T x‖) := mul_le_mul_of_nonneg_left dual (norm_nonneg _)
    _ = (a * ‖x‖) * ‖T x‖ := (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm

omit [FiniteDimensional ℝ X] in
private theorem covariance_word_eq (Q : BilinForm ℝ Y) (symm : Q.IsSymm)
    (skew : ∀ y, Q (A.adjoint y) y = 0) (word : List (MidpointPair J A)) (y : Y) :
    let z := (wordMap (fun e => e.reduced.advance) word).adjoint y
    Q z z = Q y y := by
  induction word generalizing y with
  | nil => simp [wordMap]
  | cons e rest ih =>
    simpa only [wordMap, LinearMap.adjoint_comp, LinearMap.comp_apply, CayleyStep.adjoint_advance,
      CayleyStep.preserves_form _ Q symm skew] using ih y

/-- The covariance inequalities on finite-dimensional Hilbert spaces
supply the suffix premises. The adjoint on the original space uses its given
inner product, so original energy determines the defect and output Grams. -/
theorem word_read_error_le_of_commuting_covariance
    (B : X →ₗ[ℝ] Y) (F : X →ₗ[ℝ] O) (C : Y →ₗ[ℝ] O)
    (word : List (MidpointPair J A)) (Ξ : Y →ₗ[ℝ] Y)
    (psd : BilinForm.IsPosSemidef ((innerₗ Y).comp Ξ)) (commutes : Ξ.comp A = A.comp Ξ)
    (originalSkew : J.adjoint = -J) (reducedSkew : A.adjoint = -A)
    {η δ : ℝ} (ηnonneg : 0 ≤ η) (δnonneg : 0 ≤ δ)
    (output : ∀ z, ‖(F - C.comp B).adjoint z‖ ^ 2 ≤ η ^ 2 * ‖z‖ ^ 2)
    (defect : ∀ y, ‖(generatorDefect B J A).adjoint y‖ ^ 2 ≤ ⟪Ξ y, y⟫_ℝ)
    (observed : ∀ z, ⟪Ξ (C.adjoint z), C.adjoint z⟫_ℝ ≤ δ ^ 2 * ‖z‖ ^ 2) (x : X) :
    ‖F (wordMap (fun e => e.original.advance) word x) -
      C (wordMap (fun e => e.reduced.advance) word (B x))‖ ≤
      (η + (word.map (fun e => |e.duration| * δ)).sum) * ‖x‖ := by
  let Q : BilinForm ℝ Y := (innerₗ Y).comp Ξ
  have innerPsd : BilinForm.IsPosSemidef (innerₗ X) :=
    ⟨⟨fun a b => real_inner_comm b a⟩, ⟨fun _ => real_inner_self_nonneg⟩⟩
  have diag : ∀ x, ⟪J x, x⟫_ℝ = 0 := by
    intro x
    have eq := J.adjoint_inner_right x x
    rw [originalSkew, LinearMap.neg_apply, inner_neg_right, real_inner_comm (J x) x] at eq
    linarith only [eq]
  have adjointDiag : ∀ x, ⟪J.adjoint x, x⟫_ℝ = 0 := by
    intro x
    rw [originalSkew, LinearMap.neg_apply, inner_neg_left, diag, neg_zero]
  have covarianceDiag : ∀ y, Q (A.adjoint y) y = 0 := by
    intro y
    have commute : Ξ (A y) = A (Ξ y) := LinearMap.congr_fun commutes y
    have eq := A.adjoint_inner_right (Ξ y) y
    rw [reducedSkew, LinearMap.neg_apply, inner_neg_right, ← commute] at eq
    have reverse : ⟪Ξ y, A y⟫_ℝ = ⟪Ξ (A y), y⟫_ℝ := psd.isSymm.eq y (A y)
    change ⟪Ξ (A.adjoint y), y⟫_ℝ = 0
    rw [reducedSkew, LinearMap.neg_apply, map_neg, inner_neg_left]
    linarith only [eq, reverse]
  apply word_read_error_le B F C word ηnonneg (fun _ => δ) (fun _ _ => δnonneg) _ _ _ x
  · intro e _ y
    have energy := e.original.preserves_form (innerₗ X) innerPsd.isSymm diag y
    simp only [innerₗ_apply_apply, real_inner_self_eq_norm_sq] at energy
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp energy.le
  · exact norm_apply_le_of_adjoint_sq _ ηnonneg output
  · intro e tail _ y
    let V := wordMap (fun f : MidpointPair J A => f.reduced.advance) tail
    let D := generatorDefect B J A
    let T := C.comp (V.comp (e.reduced.solve.comp (D.comp e.original.solve)))
    change ‖T y‖ ≤ δ * ‖y‖
    apply norm_apply_le_of_adjoint_sq T δnonneg
    intro z
    let seed := V.adjoint (C.adjoint z)
    let r := e.reduced.solve.adjoint seed
    calc
      ‖T.adjoint z‖ ^ 2 = ‖e.original.solve.adjoint (D.adjoint r)‖ ^ 2 := by
        simp only [T, LinearMap.adjoint_comp, LinearMap.comp_apply, r, seed]
      _ ≤ ‖D.adjoint r‖ ^ 2 := by
        simpa only [CayleyStep.adjointStep, innerₗ_apply_apply, real_inner_self_eq_norm_sq] using
          e.original.adjointStep.solve_form_le (innerₗ X) innerPsd adjointDiag (D.adjoint r)
      _ ≤ Q r r := defect r
      _ ≤ Q seed seed := e.reduced.adjointStep.solve_form_le Q psd covarianceDiag seed
      _ = Q (C.adjoint z) (C.adjoint z) := covariance_word_eq Q psd.isSymm covarianceDiag tail _
      _ ≤ δ ^ 2 * ‖z‖ ^ 2 := observed z

end Covariance

section Waypoint

variable {V : Type*} {S : V → Type*} [∀ v, NormedAddCommGroup (S v)] [∀ v, Module ℝ (S v)]

/-- A typed edge on the prescribed affine fibers, in their respective energy norms. -/
structure AffineEdge (base : ∀ v, S v) (W : ∀ v, Submodule ℝ (S v)) (v w : V) where
  action : S v → S w
  direction : W v →ₗ[ℝ] W w
  affine : ∀ x : W v, action (base v + (x : S v)) = base w + (direction x : S w)
  contractive : ∀ x, ‖direction x‖ ≤ ‖x‖

namespace AffineEdge

variable {base : ∀ v, S v} {W : ∀ v, Submodule ℝ (S v)} {v w : V}

def actionPath : {w : V} → Path (AffineEdge base W) v w → S v → S w
  | _, .nil => id
  | _, .snoc p e => e.action ∘ actionPath p
termination_by structural _ p => p

def directionPath : {w : V} → Path (AffineEdge base W) v w → W v →ₗ[ℝ] W w
  | _, .nil => LinearMap.id
  | _, .snoc p e => e.direction.comp (directionPath p)
termination_by structural _ p => p

theorem action_affine (p : Path (AffineEdge base W) v w) (x : W v) :
    actionPath p (base v + (x : S v)) = base w + (directionPath p x : S w) := by
  induction p with
  | nil => rfl
  | snoc p e ih =>
    simp only [actionPath, Function.comp_apply, ih, e.affine, directionPath, LinearMap.comp_apply]

theorem direction_norm_le (p : Path (AffineEdge base W) v w) (x : W v) :
    ‖directionPath p x‖ ≤ ‖x‖ := by
  induction p with
  | nil => exact le_rfl
  | snoc p e ih => exact (e.contractive _).trans ih

end AffineEdge

open AffineEdge (actionPath directionPath)

variable {base : ∀ v, S v} {W : ∀ v, Submodule ℝ (S v)}
  {start fine coarse : V} {O : Type*} [NormedAddCommGroup O] [Module ℝ O]

/-- Every request follows a fine prefix and the same declared coarse crossing,
then a typed suffix in its own prescribed fibers. -/
structure WaypointRead (base : ∀ v, S v) (W : ∀ v, Submodule ℝ (S v))
    (start fine coarse : V) (O : Type*) [AddCommGroup O] [Module ℝ O] where
  upstream : Path (AffineEdge base W) start fine
  terminal : V
  downstream : Path (AffineEdge base W) coarse terminal
  row : S terminal →ₗ[ℝ] O

namespace WaypointRead

variable (q : WaypointRead base W start fine coarse O) (cross : AffineEdge base W fine coarse)

def coarseDirection (x : W start) : W coarse := directionPath (q.upstream.snoc cross) x

def original (x : W start) : O :=
  q.row (actionPath q.downstream (actionPath (q.upstream.snoc cross) (base start + (x : S start))))

def decoded (z : W coarse) : O := q.row (actionPath q.downstream (base coarse + (z : S coarse)))

/-- Both reads evolve from the coarse affine fiber. The terminal norm gain
on differences is applied after the downstream contraction. -/
theorem read_error_le {G : ℝ} (gainNonneg : 0 ≤ G)
    (gain : ∀ y : W q.terminal, ‖q.row (y : S q.terminal)‖ ≤ G * ‖y‖)
    (x : W start) (z : W coarse) :
    ‖q.original cross x - q.decoded z‖ ≤ G * ‖q.coarseDirection cross x - z‖ := by
  have readDiff : q.original cross x - q.decoded z =
      q.row (directionPath q.downstream (q.coarseDirection cross x - z) : S q.terminal) := by
    simp only [original, decoded, coarseDirection, AffineEdge.action_affine, map_add, map_sub,
      Submodule.coe_sub]
    abel
  rw [readDiff]
  exact (gain _).trans (mul_le_mul_of_nonneg_left (AffineEdge.direction_norm_le _ _) gainNonneg)

end WaypointRead

/-- Different prefixes and suffixes can share one retained value. The capture
budget is the sum of squared errors in the corresponding coarse states. -/
theorem joint_waypoint_read_error_le {Label Captured : Type*} [Fintype Label]
    (query : Label → WaypointRead base W start fine coarse O) (cross : AffineEdge base W fine coarse)
    (capture : S start → Captured) (decode : Captured → Label → W coarse)
    {G ε : ℝ} (gainNonneg : 0 ≤ G)
    (gain : ∀ l (y : W (query l).terminal), ‖(query l).row (y : S (query l).terminal)‖ ≤ G * ‖y‖)
    (x : W start) :
    let z := decode (capture (base start + (x : S start)))
    (∑ l, ‖(query l).coarseDirection cross x - z l‖ ^ 2) ≤ ε ^ 2 →
    (∑ l, ‖(query l).original cross x - (query l).decoded (z l)‖ ^ 2) ≤ G ^ 2 * ε ^ 2 := by
  intro z captureBound
  calc
    _ ≤ ∑ l, G ^ 2 * ‖(query l).coarseDirection cross x - z l‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro l _
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((query l).read_error_le cross gainNonneg (gain l) x (z l)) 2
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left captureBound (sq_nonneg _)

end Waypoint

namespace Controls

private def bank : ℚ →ₗ[ℚ] ℚ × ℚ where
  toFun x := (x, 0)
  map_add' x y := by simp
  map_smul' a x := by simp

private def read : ℚ × ℚ →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ ℚ

private def rotation : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ where
  toFun y := (-y.2, y.1)
  map_add' y z := by simp [add_comm]
  map_smul' a y := by simp [mul_neg]

private def majorant : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ where
  toFun y := (0, y.2)
  map_add' y z := by simp
  map_smul' a y := by simp

private def defectTranspose : ℚ × ℚ →ₗ[ℚ] ℚ := -LinearMap.snd ℚ ℚ ℚ

private def originalStep : CayleyStep (1 : ℚ) (0 : ℚ →ₗ[ℚ] ℚ) where
  solve := LinearMap.id
  left := by simp [denominator]
  right := by simp [denominator]

private def rotationSolve : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ where
  toFun y := ((4 * y.1 - 2 * y.2) / 5, (2 * y.1 + 4 * y.2) / 5)
  map_add' y z := by ext <;> simp <;> ring
  map_smul' a y := by ext <;> simp <;> ring

private def reducedStep : CayleyStep (1 : ℚ) rotation where
  solve := rotationSolve
  left := by
    apply LinearMap.ext
    intro y
    apply Prod.ext <;> simp [denominator, rotationSolve, rotation] <;> ring
  right := by
    apply LinearMap.ext
    intro y
    apply Prod.ext <;> simp [denominator, rotationSolve, rotation] <;> ring

/-- Both instantaneous output residuals vanish. The positive majorant is
exact for this defect, and its failure to commute allows a signed error of `2/5`. -/
theorem hidden_defect_becomes_visible :
    LinearMap.id - read.comp bank = 0 ∧
    read.comp (majorant.comp bank) = 0 ∧
    read.comp (generatorDefect bank 0 rotation) = 0 ∧
    (generatorDefect bank 0 rotation).comp defectTranspose = majorant ∧
    (∀ z : ℚ × ℚ, 0 ≤ (majorant z).1 * z.1 + (majorant z).2 * z.2) ∧
    rotation.comp majorant ≠ majorant.comp rotation ∧
    originalStep.advance 1 - read (reducedStep.advance (bank 1)) = 2 / 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    simp [read, bank]
  · apply LinearMap.ext
    intro x
    simp [read, bank, majorant]
  · apply LinearMap.ext
    intro x
    simp [read, bank, generatorDefect, rotation]
  · apply LinearMap.ext
    intro x
    apply Prod.ext <;> simp [defectTranspose, bank, generatorDefect, rotation, majorant]
  · intro z
    simpa [majorant, pow_two] using sq_nonneg z.2
  · intro commutes
    have entry := congrArg (fun y : ℚ × ℚ => y.1) (LinearMap.congr_fun commutes (0, 1))
    norm_num [majorant, rotation] at entry
  · have observed := congrArg read (cayley_defect originalStep reducedStep bank 1)
    simp only [map_sub, one_smul] at observed
    have reconstruct : ∀ x, read (bank x) = x := fun _ => rfl
    rw [reconstruct] at observed
    rw [observed]
    norm_num [originalStep, reducedStep, rotationSolve, bank, read, generatorDefect, rotation]

private def duplicateRead (_ : Fin 2) : ℚ →ₗ[ℚ] ℚ := LinearMap.id

/-- Two copies of the identity suffix read each meet a unit tolerance. Their
joint squared error is two, so a unit joint tolerance fails. -/
theorem duplicate_suffix_reads :
    let joint := ∑ l, |duplicateRead l 1 - duplicateRead l 0| ^ 2
    (∀ l, |duplicateRead l 1 - duplicateRead l 0| ≤ 1) ∧
    joint = 2 ∧ 1 ^ 2 < joint := by
  refine ⟨?_, ?_, ?_⟩
  · intro l
    norm_num [duplicateRead]
  · norm_num [duplicateRead, Fin.sum_univ_two]
  · norm_num [duplicateRead, Fin.sum_univ_two]

end Controls

end Max.RemeshingObservationResidualWord

/-- info: 'Max.RemeshingObservationResidualWord.cayley_defect' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingObservationResidualWord.cayley_defect

/-- info: 'Max.RemeshingObservationResidualWord.word_read_error_le_of_commuting_covariance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingObservationResidualWord.word_read_error_le_of_commuting_covariance

/-- info: 'Max.RemeshingObservationResidualWord.joint_waypoint_read_error_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingObservationResidualWord.joint_waypoint_read_error_le
