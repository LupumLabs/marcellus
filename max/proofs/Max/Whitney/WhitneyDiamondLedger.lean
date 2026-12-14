import Max.Remeshing.RemeshingProjectionLedgerForm
import Max.Remeshing.RemeshingSignedReturn
import Max.Remeshing.RemeshingWhitneyControls
import Max.Whitney.WhitneyDiamondLedgerCoarseChecks
import Max.Whitney.WhitneyDiamondLedgerReturnChecks
import Max.Whitney.WhitneyDiamondLedgerSteps
import Max.Whitney.WhitneyDiamondLedgerTransferChecks

/-!
# A length-free read ledger on the diamond Whitney word

`Tables φ g` says that fields `φ k i` of a real inner product space and a read
field `g` have the literal Gram, cross Gram, and load tables of
`WhitneyDiamondLedgerData`. `proofs/whitney-diamond-ledger-tables.py` computes
those tables from the diamond geometry; Lean does not check that geometry and
constructs no family that realizes the tables. For every such family,
`closed_read_le` bounds the read of the change under the word
`0 → 1/16 → 1/8 → -1/16 → 0` by `2 * (1247 / 10000)` times the root of twice the
loss, through `closed_read_le_of_pairs` with `q = 0`. `sharp_return` gives the
least coefficient of the squared read, and `sharp_lt_ledger` places it below the
squared ledger coefficient. `word_skew` shows that the word is not self-adjoint
on the mesh 0 span. `WhitneyDriftTableChecks.diamond_eta_squared`, in
`WhitneyDriftDiamondChecks`, gives the squared mass norm `17/1152` for the tables
`diamondRepresentative` and `diamondMass` of `WhitneyDriftTableData`, whose
entries are those of `representative` and `mass0`.
-/

namespace Max.WhitneyDiamondLedger

open Matrix RemeshingProjectionCycle RemeshingProjectionLedger RemeshingProjectionLedgerForm
open WhitneyDiamondLedgerData
open RemeshingWhitneyControls (Mat realMat realMat_mul realMat_one)
open scoped InnerProductSpace

set_option autoImplicit false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section Spans

/-- The span of a finite family of fields. -/
abbrev span {n : ℕ} (φ : Fin n → H) : Submodule ℝ H := Submodule.span ℝ (Set.range φ)

instance {n : ℕ} (φ : Fin n → H) : (span φ).HasOrthogonalProjection := by
  haveI := FiniteDimensional.span_of_finite ℝ (Set.finite_range φ)
  infer_instance

/-- The orthogonal projector onto the span of a finite family. -/
noncomputable def proj {n : ℕ} (φ : Fin n → H) : Projection H := Projection.ofSubmodule (span φ)

theorem proj_of_mem {n : ℕ} {φ : Fin n → H} {x : H} (mem : x ∈ span φ) : proj φ x = x :=
  Submodule.starProjection_eq_self_iff.mpr mem

theorem mem_of_proj {n : ℕ} {φ : Fin n → H} {x : H} (fixed : proj φ x = x) : x ∈ span φ :=
  Submodule.starProjection_eq_self_iff.mp fixed

/-- A field of the span whose difference from `x` is orthogonal to every `φ b` is the projection
of `x`. -/
theorem proj_eq_of_orthogonal {n : ℕ} (φ : Fin n → H) {x p : H} (mem : p ∈ span φ)
    (orthogonal : ∀ b, ⟪x - p, φ b⟫_ℝ = 0) : proj φ x = p := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero mem
  intro w hw
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
  simp [inner_sum, real_inner_smul_right, orthogonal]

theorem sum_mem_span {n : ℕ} (φ : Fin n → H) (a : Fin n → ℝ) : ∑ i, a i • φ i ∈ span φ :=
  (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨a, rfl⟩

@[simp] theorem realMat_apply {m n : ℕ} (A : Mat m n) (i : Fin m) (j : Fin n) :
    realMat A i j = A i j := rfl

theorem realMat_add {m n : ℕ} (A B : Mat m n) : realMat (A + B) = realMat A + realMat B := by
  ext i j
  simp

theorem realMat_sub {m n : ℕ} (A B : Mat m n) : realMat (A - B) = realMat A - realMat B := by
  ext i j
  simp

theorem realMat_transpose {m n : ℕ} (A : Mat m n) : realMat Aᵀ = (realMat A)ᵀ := rfl

theorem realMat_diagonal {n : ℕ} (d : Fin n → ℚ) :
    realMat (diagonal d) = diagonal fun i => (d i : ℝ) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- The combination of `φ` with the rational coefficients in column `j` of `A`. -/
noncomputable def comb {m p : ℕ} (φ : Fin m → H) (A : Mat m p) (j : Fin p) : H :=
  ∑ i, (A i j : ℝ) • φ i

theorem comb_mem {m p : ℕ} (φ : Fin m → H) (A : Mat m p) (j : Fin p) : comb φ A j ∈ span φ :=
  sum_mem_span φ _

theorem comb_one {m : ℕ} (φ : Fin m → H) (j : Fin m) : comb φ 1 j = φ j := by
  simp only [comb, Matrix.one_apply]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- If `B a b` is the inner product of `φ a` and `χ b`, the combinations by columns `i` of `A`
and `j` of `C` have inner product `(Aᵀ * B * C) i j`. -/
theorem inner_comb {m n p q : ℕ} {φ : Fin m → H} {χ : Fin n → H} {B : Mat m n}
    (gram : ∀ a b, ⟪φ a, χ b⟫_ℝ = B a b) (A : Mat m p) (C : Mat n q) (i : Fin p) (j : Fin q) :
    ⟪comb φ A i, comb χ C j⟫_ℝ = (Aᵀ * B * C) i j := by
  simp only [comb, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, gram,
    Matrix.mul_apply, Matrix.transpose_apply, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

/-- If `B a b` is the inner product of `φ a` and `χ b`, the combination by column `i` of `A` and
the combination of `χ` by `w` have inner product `(realMat (Aᵀ * B) *ᵥ w) i`. -/
theorem inner_comb_sum {m n p : ℕ} {φ : Fin m → H} {χ : Fin n → H} {B : Mat m n}
    (gram : ∀ a b, ⟪φ a, χ b⟫_ℝ = B a b) (A : Mat m p) (i : Fin p) (w : Fin n → ℝ) :
    ⟪comb φ A i, ∑ b, w b • χ b⟫_ℝ = (realMat (Aᵀ * B) *ᵥ w) i := by
  rw [comb, inner_combination φ χ (realMat B) gram, realMat_mul, ← Matrix.mulVec_mulVec]
  rfl

theorem sum_smul_comb {m p : ℕ} (φ : Fin m → H) (A : Mat m p) (u : Fin p → ℝ) :
    ∑ j, u j • comb φ A j = ∑ i, (realMat A *ᵥ u) i • φ i := by
  simp only [comb, Finset.smul_sum, smul_smul, mulVec, dotProduct, Finset.sum_smul, realMat_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

/-- If `B a b` is the inner product of `φ a` and `χ b`, the combination of `φ` by `a` and `χ b`
have inner product `(a ᵥ* B) b`. -/
theorem inner_sum_field {m n : ℕ} {φ : Fin m → H} {χ : Fin n → H}
    {B : Matrix (Fin m) (Fin n) ℝ} (gram : ∀ a b, ⟪φ a, χ b⟫_ℝ = B a b) (a : Fin m → ℝ)
    (b : Fin n) : ⟪∑ j, a j • φ j, χ b⟫_ℝ = (a ᵥ* B) b := by
  simp [sum_inner, real_inner_smul_left, gram, vecMul, dotProduct]

end Spans

section Step

/-- Let `Ms` and `Mt` be the Gram tables of `φs` and `φt`, and `Bts`, `B0s` and `B0t` the cross
Gram tables of `φt, φs`, `φ0, φs` and `φ0, φt`. If the source combinations of `Xs` are the fields
`x` and `s` passes its rational checks for these tables and `e`, the pair `proj φs, proj φt` has
the static certificate with coefficient `s.coefficient` for the common space spanned by `x` and
the read `comb φ0 e 0`. -/
theorem step_pair {φs φt φ0 : Fin 8 → H} {x : Fin 5 → H} {Ms Mt Bts B0s B0t : Mat 8 8}
    {Xs : Mat 8 5} {e : Mat 8 1} {s : StepData}
    (hs : ∀ i j, ⟪φs i, φs j⟫_ℝ = Ms i j) (ht : ∀ i j, ⟪φt i, φt j⟫_ℝ = Mt i j)
    (hts : ∀ i j, ⟪φt i, φs j⟫_ℝ = Bts i j) (h0s : ∀ i j, ⟪φ0 i, φs j⟫_ℝ = B0s i j)
    (h0t : ∀ i j, ⟪φ0 i, φt j⟫_ℝ = B0t i j) (coarse : ∀ c, x c = comb φs Xs c)
    (checks : s.Checks Ms Mt Bts B0s B0t Xs e) :
    PairCertificate (proj φs) (proj φt) (proj x) (comb φ0 e 0) s.coefficient := by
  have hst : ∀ i j, ⟪φs i, φt j⟫_ℝ = Btsᵀ i j := fun i j => by
    rw [real_inner_comm, hts j i, Matrix.transpose_apply]
  have target : ∀ j, proj φt (comb φs s.active j) = comb φt s.solve j := by
    intro j
    apply proj_eq_of_orthogonal φt (comb_mem φt s.solve j)
    intro b
    rw [inner_sub_left, ← comb_one φt b, inner_comb hst, inner_comb ht, Matrix.mul_one,
      Matrix.mul_one, checks.orthogonal, sub_self]
  have weight : (0 : ℝ) < s.weight := by exact_mod_cast checks.weight_pos
  apply pairCertificate_of_coordinates (comb φs s.active) (realMat s.gram) (realMat s.residual)
    (fun j => (s.increments 0 j : ℝ)) weight
  · intro y hy hc
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (mem_of_proj hy)
    have perpendicular := (Submodule.starProjection_apply_eq_zero_iff _).mp hc
    have kill : realMat (Xsᵀ * Ms) *ᵥ a = 0 := by
      ext c
      rw [← inner_comb_sum hs, ← coarse c]
      exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self c))
        perpendicular
    have one : realMat s.active * realMat s.coordinates +
        realMat s.complement * realMat (Xsᵀ * Ms) = 1 := by
      rw [← realMat_mul, ← realMat_mul, ← realMat_add, checks.split, realMat_one]
    have coordinates : a = realMat s.active *ᵥ (realMat s.coordinates *ᵥ a) := by
      conv_lhs => rw [← Matrix.one_mulVec a, ← one]
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kill,
        Matrix.mulVec_zero, add_zero]
    refine ⟨realMat s.coordinates *ᵥ a, ?_⟩
    rw [sum_smul_comb]
    conv_rhs => rw [coordinates]
  · intro i j
    rw [inner_comb hs, checks.gram]
    rfl
  · intro i j
    have entry := congrArg (fun M : Mat 3 3 => ((M i j : ℚ) : ℝ)) checks.residual
    simp only [Matrix.add_apply, Matrix.sub_apply, Rat.cast_add, Rat.cast_sub] at entry
    rw [target i, target j, inner_sub_left, inner_sub_right, inner_sub_right, inner_comb hs,
      inner_comb hst, inner_comb hts, inner_comb ht,
      realMat_apply, ← entry]
    ring
  · intro j
    have entry := congrArg (fun M : Mat 1 3 => ((M 0 j : ℚ) : ℝ)) checks.increments
    simp only [Matrix.sub_apply, Rat.cast_sub] at entry
    rw [target j, inner_sub_right, inner_comb h0s, inner_comb h0t, ← entry]
  · have key : (2 * (s.coefficient : ℝ)) • realMat s.residual -
        (s.weight : ℝ) • vecMulVec (fun j => (s.increments 0 j : ℝ))
          (fun j => (s.increments 0 j : ℝ)) -
        (s.weight : ℝ)⁻¹ • realMat s.gram =
        realMat ((2 * s.coefficient) • s.residual - s.weight • (s.incrementsᵀ * s.increments) -
          s.weight⁻¹ • s.gram) := by
      ext i j
      simp [vecMulVec_apply, Matrix.mul_apply]
    rw [key, checks.factor, realMat_mul, realMat_mul, realMat_transpose, realMat_diagonal,
      ← conjTranspose_eq_transpose_of_trivial]
    apply PosSemidef.mul_mul_conjTranspose_same
    apply PosSemidef.diagonal
    intro i
    simpa using checks.pivots_nonneg i

end Step

section Word

/-- Let `Mφ` and `Mχ` be the Gram tables of `φ` and `χ`, and `C` and `C'` the cross Gram tables
of `φ, χ` and `χ, φ`. If the distance Gram of the combinations by `Xφ` and `Xχ` vanishes, the
combinations agree. -/
theorem comb_eq_of_distance {φ χ : Fin 8 → H} {Mφ Mχ C C' : Mat 8 8} {Xφ Xχ : Mat 8 5}
    (hφ : ∀ i j, ⟪φ i, φ j⟫_ℝ = Mφ i j) (hχ : ∀ i j, ⟪χ i, χ j⟫_ℝ = Mχ i j)
    (hc : ∀ i j, ⟪φ i, χ j⟫_ℝ = C i j) (hc' : ∀ i j, ⟪χ i, φ j⟫_ℝ = C' i j)
    (zero : Xφᵀ * Mφ * Xφ - Xφᵀ * C * Xχ - Xχᵀ * C' * Xφ + Xχᵀ * Mχ * Xχ = 0) (c : Fin 5) :
    comb φ Xφ c = comb χ Xχ c := by
  have entry := congrArg (fun M : Mat 5 5 => ((M c c : ℚ) : ℝ)) zero
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, Rat.cast_add, Rat.cast_sub,
    Rat.cast_zero] at entry
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_comb hφ, inner_comb hc,
    inner_comb hc', inner_comb hχ, ← entry]
  ring

/-- The Gram tables of the four meshes. -/
def masses : Fin 4 → Mat 8 8 := ![mass0, mass1, mass2, mass3]

/-- The consecutive cross Gram tables: rows mesh `k + 1`, columns mesh `k`. -/
def crosses : Fin 4 → Mat 8 8 := ![step0, step1, step2, step3]

/-- The fields `φ k i`, mesh `k` and edge `i`, and the read field `g` realize the diamond tables:
the Gram table of each mesh, the cross Gram table of each consecutive pair `k + 1, k` modulo 4,
the mesh 0 to mesh 2 cross Gram table, and the load table of `g` against mesh 0. -/
structure Tables (φ : Fin 4 → Fin 8 → H) (g : H) : Prop where
  gram : ∀ k i j, ⟪φ k i, φ k j⟫_ℝ = masses k i j
  cross : ∀ k i j, ⟪φ (k + 1) i, φ k j⟫_ℝ = crosses k i j
  start_second : ∀ i j, ⟪φ 0 i, φ 2 j⟫_ℝ = startSecond i j
  reads : ∀ i, ⟪g, φ 0 i⟫_ℝ = load i

/-- The word `0 → 1/16 → 1/8 → -1/16 → 0`: projections onto the spans of meshes 1, 2, 3, 0. -/
noncomputable def word (φ : Fin 4 → Fin 8 → H) : List (Projection H) :=
  [proj (φ 1), proj (φ 2), proj (φ 3), proj (φ 0)]

/-- The common space: the span of the mesh 0 combinations of the coarse basis. -/
noncomputable def common (φ : Fin 4 → Fin 8 → H) : Projection H := proj (comb (φ 0) coarse0)

/-- If `φ` and `g` realize the diamond tables, the projection of `g` onto the mesh 0 span is the
combination by `representative`. -/
theorem base_read {φ : Fin 4 → Fin 8 → H} {g : H} (tables : Tables φ g) :
    proj (φ 0) g = comb (φ 0) representative 0 := by
  apply proj_eq_of_orthogonal _ (comb_mem _ _ _)
  intro b
  have entry := congrArg (fun M : Mat 1 8 => ((M 0 b : ℚ) : ℝ)) representative_load
  rw [inner_sub_left, tables.reads b, ← comb_one (φ 0) b, inner_comb (tables.gram 0),
    Matrix.mul_one]
  simp only [Matrix.of_apply] at entry
  rw [show masses 0 = mass0 from rfl, entry, sub_self]

/-- If `φ` and `g` realize the diamond tables, every mesh span contains the common space. -/
theorem common_contained {φ : Fin 4 → Fin 8 → H} {g : H} (tables : Tables φ g) (k : Fin 4)
    (y : H) : proj (φ k) (common φ y) = common φ y := by
  have c10 : ∀ i j, ⟪φ 0 i, φ 1 j⟫_ℝ = step0ᵀ i j := fun i j => by
    rw [real_inner_comm, Matrix.transpose_apply]
    exact tables.cross 0 j i
  have c20 : ∀ i j, ⟪φ 2 i, φ 0 j⟫_ℝ = startSecondᵀ i j := fun i j => by
    rw [real_inner_comm, Matrix.transpose_apply]
    exact tables.start_second j i
  have c30 : ∀ i j, ⟪φ 3 i, φ 0 j⟫_ℝ = step3ᵀ i j := fun i j => by
    rw [real_inner_comm, Matrix.transpose_apply]
    exact tables.cross 3 j i
  have inside : ∀ c, comb (φ 0) coarse0 c ∈ span (φ k) := by
    intro c
    fin_cases k
    · exact comb_mem _ _ c
    · rw [← comb_eq_of_distance (tables.gram 1) (tables.gram 0) (tables.cross 0) c10
        coarse_agree.1 c]
      exact comb_mem _ _ c
    · rw [← comb_eq_of_distance (tables.gram 2) (tables.gram 0) c20 tables.start_second
        coarse_agree.2.1 c]
      exact comb_mem _ _ c
    · rw [← comb_eq_of_distance (tables.gram 3) (tables.gram 0) c30 (tables.cross 3)
        coarse_agree.2.2 c]
      exact comb_mem _ _ c
  apply proj_of_mem
  exact Submodule.span_le.mpr (Set.range_subset_iff.mpr inside)
    (Submodule.starProjection_apply_mem _ y)

/-- Let `φ` and `g` realize the diamond tables. For every field `v` in the span of mesh 0, the
absolute read by `g` of the change of `v` under the word is at most `2 * (1247 / 10000)` times the
root of twice the loss. -/
theorem closed_read_le {φ : Fin 4 → Fin 8 → H} {g : H} (tables : Tables φ g) {v : H}
    (start : v ∈ span (φ 0)) :
    |⟪g, wordMap (word φ) v - v⟫_ℝ| ≤ 2 * (1247 / 10000) * Real.sqrt (2 * loss (word φ) v) := by
  have c10 : ∀ i j, ⟪φ 0 i, φ 1 j⟫_ℝ = step0ᵀ i j := fun i j => by
    rw [real_inner_comm, Matrix.transpose_apply]
    exact tables.cross 0 j i
  have c20 : ∀ i j, ⟪φ 2 i, φ 0 j⟫_ℝ = startSecondᵀ i j := fun i j => by
    rw [real_inner_comm, Matrix.transpose_apply]
    exact tables.start_second j i
  have first_pair := step_pair (tables.gram 0) (tables.gram 1) (tables.cross 0) (tables.gram 0)
    c10 (fun _ => rfl) first_checks
  have second_pair := step_pair (tables.gram 1) (tables.gram 2) (tables.cross 1) c10
    tables.start_second (fun c => (comb_eq_of_distance (tables.gram 1) (tables.gram 0)
      (tables.cross 0) c10 coarse_agree.1 c).symm) second_checks
  have third_pair := step_pair (tables.gram 2) (tables.gram 3) (tables.cross 2)
    tables.start_second (tables.cross 3) (fun c => (comb_eq_of_distance (tables.gram 2)
      (tables.gram 0) c20 tables.start_second coarse_agree.2.1 c).symm) third_checks
  have last_pair : PairCertificate (proj (φ 3)) (proj (φ 0)) (common φ) (proj (φ 0) g)
      (1247 / 10000) :=
    pairCertificate_of_fixed_read ((proj (φ 0)).idempotent g) (by norm_num)
  apply closed_read_le_of_pairs (proj (φ 0)) (common φ) (word φ) g 0 v (1247 / 10000)
    (by norm_num) (proj_of_mem start) ((proj (φ 0)).idempotent _)
    (fun p _ => map_zero p.toLinearMap) (common_contained tables 0)
  · intro p hp y
    simp only [word, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> exact common_contained tables _ y
  · rw [sub_zero]
    simp only [word, List.isChain_cons_cons, List.isChain_singleton, and_true]
    refine ⟨?_, ?_, ?_, last_pair⟩
    · rw [base_read tables]
      exact pairCertificate_mono first_pair
        (by rw [show first.coefficient = 1247 / 10000 from rfl]; norm_num)
    · rw [base_read tables]
      exact pairCertificate_mono second_pair
        (by rw [show second.coefficient = 11 / 100 from rfl]; norm_num)
    · rw [base_read tables]
      exact pairCertificate_mono third_pair
        (by rw [show third.coefficient = 397 / 10000 from rfl]; norm_num)

end Word

section Controls

open RemeshingSignedReturn (witness_isLeast)

variable {K : Type*} [Field K] [LinearOrder K] [StarRing K] [TrivialStar K] [StarOrderedRing K]

/-- A symmetric matrix `D = Fᵀ * diagonal w * F` with `0 ≤ w`, and a row solve `y ᵥ* D = d`, give
`d ⬝ᵥ y` as the least nonnegative coefficient `C` with `(d ⬝ᵥ x) ^ 2 ≤ C * (x ⬝ᵥ D *ᵥ x)`. -/
theorem least_of_factor {m n : ℕ} {D : Matrix (Fin n) (Fin n) K} {F : Matrix (Fin m) (Fin n) K}
    {w : Fin m → K} {d y : Fin n → K} (nonneg : ∀ i, 0 ≤ w i) (factor : Fᵀ * diagonal w * F = D)
    (symm : Dᵀ = D) (solved : y ᵥ* D = d) :
    IsLeast {C : K | 0 ≤ C ∧ ∀ x, (d ⬝ᵥ x) ^ 2 ≤ C * (x ⬝ᵥ D *ᵥ x)} (d ⬝ᵥ y) := by
  have psd : (Matrix.toBilin' D).IsPosSemidef := by
    refine ⟨Matrix.isSymm_toBilin'_iff_isSymm.mpr symm, ⟨fun x => ?_⟩⟩
    rw [Matrix.toBilin'_apply', ← factor, ← conjTranspose_eq_transpose_of_trivial]
    simpa only [star_trivial] using
      ((PosSemidef.diagonal nonneg).conjTranspose_mul_mul_same F).dotProduct_mulVec_nonneg x
  have range : Matrix.toBilin' D y = dotProductBilin K K d := by
    refine LinearMap.ext fun x => ?_
    simp only [Matrix.toBilin'_apply', dotProduct_mulVec, solved, dotProductBilin_apply_apply]
  have least := witness_isLeast psd range
  simpa only [Matrix.toBilin'_apply', dotProductBilin_apply_apply] using least

/-- The literal return tables: `sharpCoefficient` is the least nonnegative `C` with
`(returnDefect ⬝ᵥ x) ^ 2 ≤ C * (x ⬝ᵥ returnLoss *ᵥ x)` for every rational `x`. -/
theorem least_return_coefficient :
    IsLeast {C : ℚ | 0 ≤ C ∧ ∀ x, (returnDefect ⬝ᵥ x) ^ 2 ≤ C * (x ⬝ᵥ returnLoss *ᵥ x)}
      sharpCoefficient := by
  rw [← return_value]
  exact least_of_factor lossWeights_nonneg return_factor returnLoss_symm return_witness

/-- The squared ledger coefficient `(2 * (1247 / 10000)) ^ 2` exceeds `sharpCoefficient`. -/
theorem sharp_lt_ledger : sharpCoefficient < (2 * (1247 / 10000)) ^ 2 := by
  rw [sharpCoefficient]
  norm_num

end Controls

section Return

private theorem dotProduct_transpose_mulVec (T : Matrix (Fin 8) (Fin 8) ℝ) (a y : Fin 8 → ℝ) :
    a ⬝ᵥ (Tᵀ *ᵥ y) = (T *ᵥ a) ⬝ᵥ y := by
  rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm]

theorem sum_single {n : ℕ} (φ : Fin n → H) (j : Fin n) :
    ∑ i, (Pi.single j (1 : ℝ) : Fin n → ℝ) i • φ i = φ j := by
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- Let `Mt` be the Gram table of `φt` and `Bst` the cross Gram table of `φs, φt`. If
`Tᵀ * Mt = Bst`, the projection onto the span of `φt` maps the combination of `φs` by `a` to the
combination of `φt` by `realMat T *ᵥ a`. -/
theorem proj_transfer {φs φt : Fin 8 → H} {Mt Bst T : Mat 8 8}
    (ht : ∀ i j, ⟪φt i, φt j⟫_ℝ = Mt i j) (hst : ∀ i j, ⟪φs i, φt j⟫_ℝ = Bst i j)
    (normal : Tᵀ * Mt = Bst) (a : Fin 8 → ℝ) :
    proj φt (∑ j, a j • φs j) = ∑ i, (realMat T *ᵥ a) i • φt i := by
  apply proj_eq_of_orthogonal φt (sum_mem_span φt _)
  intro b
  rw [inner_sub_left, inner_sum_field (B := realMat Bst) hst,
    inner_sum_field (B := realMat Mt) ht, ← vecMul_transpose, vecMul_vecMul, ← realMat_transpose,
    ← realMat_mul, normal, sub_self]

/-- If `φ` and `g` realize the diamond tables, the word acts by `returnMap` in mesh 0
coordinates. -/
theorem word_coordinates {φ : Fin 4 → Fin 8 → H} {g : H} (tables : Tables φ g)
    (a : Fin 8 → ℝ) :
    wordMap (word φ) (∑ i, a i • φ 0 i) = ∑ i, (realMat returnMap *ᵥ a) i • φ 0 i := by
  have flip : ∀ k : Fin 4, ∀ i j, ⟪φ k i, φ (k + 1) j⟫_ℝ = (crosses k)ᵀ i j := fun k i j => by
    rw [real_inner_comm, Matrix.transpose_apply]
    exact tables.cross k j i
  simp only [word, wordMap_cons, wordMap_nil]
  rw [proj_transfer (tables.gram 1) (flip 0) transfer_checks.1,
    proj_transfer (tables.gram 2) (flip 1) transfer_checks.2.1,
    proj_transfer (tables.gram 3) (flip 2) transfer_checks.2.2.1,
    proj_transfer (tables.gram 0) (flip 3) transfer_checks.2.2.2, mulVec_mulVec, mulVec_mulVec,
    mulVec_mulVec, ← realMat_mul, ← realMat_mul, ← realMat_mul, return_product]

/-- If `φ` and `g` realize the diamond tables, the read by `g` of the change of the mesh 0
combination by `a` under the word is `returnDefect ⬝ᵥ a`. -/
theorem word_read {φ : Fin 4 → Fin 8 → H} {g : H} (tables : Tables φ g) (a : Fin 8 → ℝ) :
    ⟪g, wordMap (word φ) (∑ i, a i • φ 0 i) - ∑ i, a i • φ 0 i⟫_ℝ =
      (fun i => (returnDefect i : ℝ)) ⬝ᵥ a := by
  have reads : ∀ w : Fin 8 → ℝ, ⟪g, ∑ i, w i • φ 0 i⟫_ℝ = (fun i => (load i : ℝ)) ⬝ᵥ w := by
    intro w
    simp only [inner_sum, real_inner_smul_right, tables.reads, dotProduct]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have defect : (fun i => (returnDefect i : ℝ)) =
      (fun i => (load i : ℝ)) ᵥ* realMat returnMap - fun i => (load i : ℝ) := by
    ext i
    rw [← return_defect]
    simp only [Pi.sub_apply, Rat.cast_sub]
    exact congrArg (fun t : ℝ => t - (load i : ℝ)) ((Rat.castHom ℝ).map_vecMul returnMap load i)
  rw [word_coordinates tables, inner_sub_right, reads, reads, defect, sub_dotProduct,
    ← dotProduct_mulVec]

/-- If `φ` and `g` realize the diamond tables, twice the loss of the word at the mesh 0
combination by `a` is `a ⬝ᵥ (returnLoss *ᵥ a)`. -/
theorem word_loss_coordinates {φ : Fin 4 → Fin 8 → H} {g : H} (tables : Tables φ g)
    (a : Fin 8 → ℝ) :
    2 * loss (word φ) (∑ i, a i • φ 0 i) = a ⬝ᵥ (realMat returnLoss *ᵥ a) := by
  rw [word_loss, word_coordinates tables, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_combination _ _ (realMat mass0) (tables.gram 0),
    inner_combination _ _ (realMat mass0) (tables.gram 0), ← return_loss, realMat_sub,
    realMat_mul, realMat_mul, realMat_transpose, sub_mulVec, dotProduct_sub, ← mulVec_mulVec,
    ← mulVec_mulVec, dotProduct_transpose_mulVec]

/-- Let `φ` and `g` realize the diamond tables. Then `sharpCoefficient` is the least nonnegative
`C` such that, for every field `v` in the span of mesh 0, the squared read by `g` of the change of
`v` under the word is at most `C` times twice the loss. -/
theorem sharp_return {φ : Fin 4 → Fin 8 → H} {g : H} (tables : Tables φ g) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ v ∈ span (φ 0),
      ⟪g, wordMap (word φ) v - v⟫_ℝ ^ 2 ≤ C * (2 * loss (word φ) v)} sharpCoefficient := by
  have least := least_of_factor (K := ℝ) (D := realMat returnLoss) (F := realMat lossFactor)
    (w := fun i => (lossWeights i : ℝ)) (d := fun i => (returnDefect i : ℝ))
    (y := fun i => (returnWitness i : ℝ)) (fun i => by exact_mod_cast lossWeights_nonneg i)
    (by rw [← return_factor, realMat_mul, realMat_mul, realMat_transpose, realMat_diagonal])
    (by rw [← realMat_transpose, returnLoss_symm])
    (by
      ext i
      rw [← return_witness]
      exact ((Rat.castHom ℝ).map_vecMul returnLoss returnWitness i).symm)
  have value : (fun i => (returnDefect i : ℝ)) ⬝ᵥ (fun i => (returnWitness i : ℝ)) =
      sharpCoefficient := by
    rw [← return_value]
    exact ((Rat.castHom ℝ).map_dotProduct _ _).symm
  rw [value] at least
  have sets : {C : ℝ | 0 ≤ C ∧ ∀ v ∈ span (φ 0),
      ⟪g, wordMap (word φ) v - v⟫_ℝ ^ 2 ≤ C * (2 * loss (word φ) v)} =
      {C : ℝ | 0 ≤ C ∧ ∀ x, ((fun i => (returnDefect i : ℝ)) ⬝ᵥ x) ^ 2 ≤
        C * (x ⬝ᵥ realMat returnLoss *ᵥ x)} := by
    ext C
    refine and_congr_right fun _ => ?_
    constructor
    · intro h a
      have bound := h _ (sum_mem_span (φ 0) a)
      rwa [word_read tables, word_loss_coordinates tables] at bound
    · intro h v hv
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
      rw [word_read tables, word_loss_coordinates tables]
      exact h a
  rw [sets]
  exact least

/-- If `φ` and `g` realize the diamond tables, the defect from self-adjointness of the word on the
mesh 0 combinations by `a` and `b` is the bilinear form of `mass0 * returnMap - returnMapᵀ * mass0`
at `a` and `b`. -/
theorem word_skew_coordinates {φ : Fin 4 → Fin 8 → H} {g : H} (tables : Tables φ g)
    (a b : Fin 8 → ℝ) :
    ⟪∑ i, a i • φ 0 i, wordMap (word φ) (∑ i, b i • φ 0 i)⟫_ℝ -
        ⟪wordMap (word φ) (∑ i, a i • φ 0 i), ∑ i, b i • φ 0 i⟫_ℝ =
      a ⬝ᵥ (realMat (mass0 * returnMap - returnMapᵀ * mass0) *ᵥ b) := by
  rw [word_coordinates tables, word_coordinates tables,
    inner_combination _ _ (realMat mass0) (tables.gram 0),
    inner_combination _ _ (realMat mass0) (tables.gram 0), realMat_sub, realMat_mul, realMat_mul,
    realMat_transpose, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_transpose_mulVec]

/-- Let `φ` and `g` realize the diamond tables. The word is not self-adjoint on the span of
mesh 0: the fields `φ 0 0` and `φ 0 4` give the defect `-12354048 / 70887928897`. -/
theorem word_skew {φ : Fin 4 → Fin 8 → H} {g : H} (tables : Tables φ g) :
    ⟪φ 0 0, wordMap (word φ) (φ 0 4)⟫_ℝ - ⟪wordMap (word φ) (φ 0 0), φ 0 4⟫_ℝ =
      -12354048 / 70887928897 := by
  rw [← sum_single (φ 0) 0, ← sum_single (φ 0) 4, word_skew_coordinates tables]
  have entry := congrArg (fun q : ℚ => (q : ℝ)) return_skew
  simp only [Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at entry
  rw [← entry]
  simp [mulVec, dotProduct, Pi.single_apply]

end Return

end Max.WhitneyDiamondLedger

/-- info: 'Max.WhitneyDiamondLedger.closed_read_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyDiamondLedger.closed_read_le

/-- info: 'Max.WhitneyDiamondLedger.least_return_coefficient' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyDiamondLedger.least_return_coefficient

/-- info: 'Max.WhitneyDiamondLedger.sharp_lt_ledger' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyDiamondLedger.sharp_lt_ledger

/-- info: 'Max.WhitneyDiamondLedger.sharp_return' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyDiamondLedger.sharp_return

/-- info: 'Max.WhitneyDiamondLedger.word_skew' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyDiamondLedger.word_skew
