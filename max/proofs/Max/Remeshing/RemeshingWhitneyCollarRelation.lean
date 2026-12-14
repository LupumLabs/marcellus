import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complete boundary relations for Whitney collars

The section state carries a midpoint trace and a conormal in the direction
of propagation. A condensed relation imposes all cell means and both
conormal vectors. Interface gluing is defined before any graph test.
-/

namespace Max.RemeshingWhitneyCollarRelation

set_option autoImplicit false

/-- Trace and conormal in propagation order. The inner state's conormal is
the negative of the block's inner outward conormal. -/
abbrev State (E : Type*) := E × E

section Relations

variable {R E F M : Type*} [Ring R]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
  [AddCommGroup M] [Module R M]

private def traces : State E × State F →ₗ[R] E × F where
  toFun z := (z.1.1, z.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def outwardConormals : State E × State F →ₗ[R] E × F where
  toFun z := (-z.1.2, z.2.2)
  map_add' _ _ := by simp [add_comm]
  map_smul' _ _ := by simp [smul_neg]

/-- The mean rows and Schur stiffness can be supplied after a checked interior
elimination. The conormal equation keeps both boundary row blocks. -/
def condensed (means : (E × F) →ₗ[R] M) (stiffness : (E × F) →ₗ[R] (E × F)) :
    Submodule R (State E × State F) :=
  LinearMap.ker (means.comp traces) ⊓
    LinearMap.ker (stiffness.comp traces - outwardConormals)

@[simp]
theorem mem_condensed (means : (E × F) →ₗ[R] M) (stiffness : (E × F) →ₗ[R] (E × F))
    (x : State E) (y : State F) :
    (x, y) ∈ condensed means stiffness ↔
      means (x.1, y.1) = 0 ∧ stiffness (x.1, y.1) = (-x.2, y.2) := by
  simp only [condensed, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.comp_apply,
    LinearMap.sub_apply, sub_eq_zero]
  rfl

/-- Sharing the intermediate state enforces both midpoint continuity and
opposite outward conormals. Section spaces on either end may differ. -/
def join {G : Type*} [AddCommGroup G] [Module R G]
    (A : Submodule R (E × F)) (B : Submodule R (F × G)) : Submodule R (E × G) where
  carrier := {xz | ∃ y, (xz.1, y) ∈ A ∧ (y, xz.2) ∈ B}
  zero_mem' := ⟨0, A.zero_mem, B.zero_mem⟩
  add_mem' := fun ⟨y, hy₁, hy₂⟩ ⟨z, hz₁, hz₂⟩ =>
    ⟨y + z, A.add_mem hy₁ hz₁, B.add_mem hy₂ hz₂⟩
  smul_mem' := fun a _ ⟨y, hy₁, hy₂⟩ => ⟨a • y, A.smul_mem a hy₁, B.smul_mem a hy₂⟩

@[simp]
theorem mem_join {G : Type*} [AddCommGroup G] [Module R G]
    (A : Submodule R (E × F)) (B : Submodule R (F × G)) (x : E) (z : G) :
    (x, z) ∈ join A B ↔ ∃ y, (x, y) ∈ A ∧ (y, z) ∈ B := Iff.rfl

theorem join_assoc {G H : Type*} [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
    (A : Submodule R (E × F)) (B : Submodule R (F × G)) (C : Submodule R (G × H)) :
    join (join A B) C = join A (join B C) := by
  ext ⟨x, w⟩
  simp only [mem_join]
  constructor
  · rintro ⟨z, ⟨y, hy, hyz⟩, hz⟩
    exact ⟨y, hy, z, hyz, hz⟩
  · rintro ⟨y, hy, z, hyz, hz⟩
    exact ⟨z, ⟨y, hy, hyz⟩, hz⟩

def innerProjection (A : Submodule R (E × E)) : A →ₗ[R] E :=
  (LinearMap.fst R E E).comp A.subtype

def outerProjection (A : Submodule R (E × E)) : A →ₗ[R] E :=
  (LinearMap.snd R E E).comp A.subtype

/-- The full relation gives an invertible transition on the common projection
image once both projections have been certified injective. -/
noncomputable def transition (A : Submodule R (E × E))
    (inner : Function.Injective (innerProjection A)) (outer : Function.Injective (outerProjection A))
    (images : LinearMap.range (innerProjection A) = LinearMap.range (outerProjection A)) :
    LinearMap.range (innerProjection A) ≃ₗ[R] LinearMap.range (innerProjection A) :=
  ((LinearEquiv.ofInjective (innerProjection A) inner).symm.trans
    (LinearEquiv.ofInjective (outerProjection A) outer)).trans
      (LinearEquiv.ofEq _ _ images.symm)

/-- The transition recognizes exactly the original relation on the common
image. In particular, a graph construction cannot add or omit states there. -/
theorem transition_mem_iff (A : Submodule R (E × E))
    (inner : Function.Injective (innerProjection A)) (outer : Function.Injective (outerProjection A))
    (images : LinearMap.range (innerProjection A) = LinearMap.range (outerProjection A))
    (x y : LinearMap.range (innerProjection A)) :
    ((x : E), (y : E)) ∈ A ↔ transition A inner outer images x = y := by
  let z := (LinearEquiv.ofInjective (innerProjection A) inner).symm x
  have hz : innerProjection A z = x := LinearEquiv.ofInjective_symm_apply _ x
  have houter : (transition A inner outer images x : E) = outerProjection A z := by
    simp [transition, z]
  constructor
  · intro h
    have eq : z = (⟨((x : E), (y : E)), h⟩ : A) := inner hz
    apply Subtype.ext
    rw [houter, eq]
    rfl
  · intro h
    have eq : z.val = ((x : E), (y : E)) :=
      Prod.ext hz (houter.symm.trans (congrArg Subtype.val h))
    exact eq ▸ z.property

/-- The graph characterization also covers arbitrary ambient states. -/
theorem mem_iff_exists_transition (A : Submodule R (E × E))
    (inner : Function.Injective (innerProjection A)) (outer : Function.Injective (outerProjection A))
    (images : LinearMap.range (innerProjection A) = LinearMap.range (outerProjection A))
    (x y : E) :
    (x, y) ∈ A ↔ ∃ a : LinearMap.range (innerProjection A),
      (a : E) = x ∧ (transition A inner outer images a : E) = y := by
  constructor
  · intro h
    let z : A := ⟨(x, y), h⟩
    let a : LinearMap.range (innerProjection A) := ⟨x, LinearMap.mem_range.mpr ⟨z, rfl⟩⟩
    let b : LinearMap.range (innerProjection A) := ⟨y, images.symm ▸
      LinearMap.mem_range.mpr ⟨z, rfl⟩⟩
    exact ⟨a, rfl, congrArg Subtype.val ((transition_mem_iff A inner outer images a b).mp h)⟩
  · rintro ⟨a, rfl, rfl⟩
    exact (transition_mem_iff A inner outer images a _).mpr rfl

end Relations

section Work

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

def work (pairing : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x : State E) : ℝ := pairing x.1 x.2

theorem work_smul (pairing : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (r : ℝ) (x : State E) :
    work pairing (r • x) = r ^ 2 * work pairing x := by
  change pairing (r • x.1) (r • x.2) = r ^ 2 * pairing x.1 x.2
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem block_work_eq {M : Type*} [AddCommGroup M] [Module ℝ M]
    {means : (E × F) →ₗ[ℝ] M} {stiffness : (E × F) →ₗ[ℝ] (E × F)}
    (inner : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (outer : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    {x : State E} {y : State F} (related : (x, y) ∈ condensed means stiffness) :
    inner x.1 (stiffness (x.1, y.1)).1 + outer y.1 (stiffness (x.1, y.1)).2 =
      work outer y - work inner x := by
  rw [((mem_condensed _ _ _ _).mp related).2]
  simp [work, sub_eq_add_neg, add_comm]

/-- The cap's energy sign is necessary for an actual matching cap. -/
theorem outer_work_nonpos_of_passive_cap (pairing : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    {x : State E} {capConormal : E} (matchConormal : x.2 + capConormal = 0)
    (capPassive : 0 ≤ pairing x.1 capConormal) : work pairing x ≤ 0 := by
  rw [eq_neg_of_add_eq_zero_right matchConormal, map_neg] at capPassive
  exact neg_nonneg.mp capPassive

/-- Two positive outward impedances on the same section force its trace to
zero even when the layers have different geometries. -/
theorem zero_trace_of_positive_impedances {u : E} {outer inner : ℝ}
    (outer_pos : 0 < outer) (inner_pos : 0 < inner)
    (matchConormal : outer • u + inner • u = 0) : u = 0 := by
  rw [← add_smul] at matchConormal
  exact (smul_eq_zero.mp matchConormal).resolve_left (add_pos outer_pos inner_pos).ne'

/-- Positive block energy excludes a real unit-modulus mode. For a nonzero
contracting mode it gives strictly negative outer work. -/
theorem contracting_work_neg (pairing : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {r : ℝ} (x : State E)
    (nonzero : r ≠ 0) (contracting : r ^ 2 ≤ 1)
    (energy_pos : 0 < work pairing (r • x) - work pairing x) :
    r ^ 2 < 1 ∧ work pairing (r • x) < 0 := by
  rw [work_smul] at energy_pos ⊢
  have strict : r ^ 2 < 1 := lt_of_le_of_ne contracting (by
    intro same
    rw [same, one_mul, sub_self] at energy_pos
    exact lt_irrefl _ energy_pos)
  have inner_neg : work pairing x < 0 := by
    by_contra! h
    exact energy_pos.not_ge (sub_nonpos.mpr
      (mul_le_of_le_one_left h contracting))
  exact ⟨strict, mul_neg_of_pos_of_neg (sq_pos_of_ne_zero nonzero) inner_neg⟩

end Work

namespace Controls

/-- The scalar identity Schur matrix is positive definite. Its zero cross
block still permits multiple outputs for one inner state. -/
theorem alg_singular :
    (∀ u v : ℝ, (u, v) ≠ (0, 0) → 0 < u * u + v * v) ∧
    ¬ Function.Injective (innerProjection
      (condensed (0 : (ℝ × ℝ) →ₗ[ℝ] ℝ) (LinearMap.id : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)))) := by
  constructor
  · intro u v h
    by_contra! hnonpos
    have hu : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    have hv : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    exact h (Prod.ext hu hv)
  · intro injective
    let A := condensed (0 : (ℝ × ℝ) →ₗ[ℝ] ℝ) (LinearMap.id : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
    let z : A := ⟨(0, (1, 1)), by simp [A]⟩
    have eq : z = 0 := injective (show innerProjection A z = innerProjection A 0 from rfl)
    have impossible : (1 : ℝ) = 0 := congrArg (fun a : A => a.val.2.1) eq
    exact one_ne_zero impossible

abbrev JordanTrace := ℝ × ℝ

private noncomputable def jordanConormals
    (uv : JordanTrace × JordanTrace) : JordanTrace × JordanTrace :=
  let (u, v) := uv
  ((9 / 8 * u.1 + 1 / 16 * u.2 - v.1 / 2,
      u.1 / 16 + 37 / 32 * u.2 - v.1 / 4 - v.2 / 2),
    (v.1 - u.1 / 2 - u.2 / 4, v.2 - u.2 / 2))

/-- The exact symmetric Schur matrix of the report's ALG-JORDAN control. -/
noncomputable def jordanStiffness : (JordanTrace × JordanTrace) →ₗ[ℝ] (JordanTrace × JordanTrace) where
  toFun := jordanConormals
  map_add' x y := by
    apply Prod.ext <;> apply Prod.ext <;> dsimp [jordanConormals] <;> ring
  map_smul' a x := by
    rcases x with ⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩
    apply Prod.ext <;> apply Prod.ext <;> simp [jordanConormals, smul_eq_mul] <;> ring

private def dot (u v : JordanTrace) : ℝ := u.1 * v.1 + u.2 * v.2

theorem jordanStiffness_pos (u v : JordanTrace) (nonzero : (u, v) ≠ 0) :
    0 < dot u (jordanStiffness (u, v)).1 + dot v (jordanStiffness (u, v)).2 := by
  have energy :
      dot u (jordanStiffness (u, v)).1 + dot v (jordanStiffness (u, v)).2 =
        (v.1 - u.1 / 2 - u.2 / 4) ^ 2 + (v.2 - u.2 / 2) ^ 2 +
          (u.1 - u.2) ^ 2 / 16 + 13 / 16 * u.1 ^ 2 + 25 / 32 * u.2 ^ 2 := by
    dsimp [dot, jordanStiffness, jordanConormals]
    ring
  rw [energy]
  by_contra! h
  have r₁ := sq_nonneg (v.1 - u.1 / 2 - u.2 / 4)
  have r₂ := sq_nonneg (v.2 - u.2 / 2)
  have s := sq_nonneg (u.1 - u.2)
  have u₁ : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
  have u₂ : u.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
  have v₁ : v.1 = 0 := by
    rw [u₁, u₂] at h
    nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  have v₂ : v.2 = 0 := by
    rw [u₁, u₂, v₁] at h
    nlinarith [sq_nonneg v.2]
  exact nonzero (Prod.ext (Prod.ext u₁ u₂) (Prod.ext v₁ v₂))

noncomputable def jordanTrace (n : ℕ) : JordanTrace :=
  ((n : ℝ) / 2 * (1 / 4) ^ n, (1 / 4) ^ n)

noncomputable def jordanState (n : ℕ) : State JordanTrace := (jordanTrace n, -jordanTrace n)

/-- Every stage obeys the block relation and shares its whole state with the
next stage. The mean map is zero in this abstract control. -/
theorem alg_jordan_step (n : ℕ) :
    (jordanState n, jordanState (n + 1)) ∈
      condensed (0 : (JordanTrace × JordanTrace) →ₗ[ℝ] ℝ) jordanStiffness := by
  rw [mem_condensed]
  refine ⟨rfl, ?_⟩
  apply Prod.ext <;> apply Prod.ext <;>
    simp [jordanState, jordanTrace, jordanStiffness, jordanConormals, pow_succ] <;> ring

/-- The two fixed cap laws match the complete chain. The exterior has
nonnegative work for every length. -/
theorem alg_jordan_caps (n : ℕ) :
    jordanTrace 0 - (2 : ℝ) • ((0, 1) : JordanTrace) - (jordanState 0).2 = 0 ∧
      (jordanState n).2 + jordanTrace n = 0 ∧ 0 ≤ dot (jordanTrace n) (jordanTrace n) := by
  refine ⟨?_, neg_add_cancel _, ?_⟩
  · apply Prod.ext <;> norm_num [jordanTrace, jordanState, smul_eq_mul]
  · dsimp [dot]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem alg_jordan_ratio (n : ℕ) :
    (jordanTrace n).1 ^ 2 / ((1 / 2 : ℝ) ^ n) ^ 4 = (n : ℝ) ^ 2 / 4 := by
  have h : ((1 / 4 : ℝ) ^ n) ^ 2 = ((1 / 2 : ℝ) ^ n) ^ 4 := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm n 2, Nat.mul_comm n 4, pow_mul, pow_mul]
    norm_num
  rw [jordanTrace, mul_pow, h, mul_div_cancel_right₀ _ (by positivity)]
  ring

/-- All-length endpoint failure for the abstract capped relation. Its first
coordinate is observed at dilation two. -/
theorem alg_jordan_no_uniform_quartic :
    ¬ ∃ C : ℝ, ∀ n : ℕ, (jordanTrace n).1 ^ 2 ≤ C * ((1 / 2 : ℝ) ^ n) ^ 4 := by
  rintro ⟨C, bound⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max (4 * C) 1)
  have large : 4 * C < (n : ℝ) := (le_max_left _ _).trans_lt hn
  have one_le : 1 ≤ (n : ℝ) := (le_max_right _ _).trans hn.le
  have n_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have ratio_le : (jordanTrace n).1 ^ 2 / ((1 / 2 : ℝ) ^ n) ^ 4 ≤ C :=
    (div_le_iff₀ (by positivity)).mpr (bound n)
  rw [alg_jordan_ratio] at ratio_le
  linarith [large.trans_le n_le_sq]

end Controls

end Max.RemeshingWhitneyCollarRelation
