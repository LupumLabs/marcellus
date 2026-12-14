import Max.Whitney.FanConstantOneModel
import Max.Remeshing.RemeshingProjectionContraction

/-! # The fan bridge alphabet: one bound for every word

The notation is that of `Max.FanConstantOne`: fields `b i k` of a real inner product space and a
read `g` realize the middle tables (`Tables middleGram middleLoad b g`), every `b i k` lies in
`Xᗮ` for a finite-dimensional subspace `X`, and `mesh X b i` projects onto `X ⊔ span (b i)`. The
middle fixture has the centers `0 = (1/2, 1/2)`, `1 = (1/4, 3/4)`, `2 = (1/4, 1/4)` and
`3 = (3/4, 3/4)`; this file uses the letters `mesh X b 0`, `mesh X b 1` and `mesh X b 3`.

`Tables` carries only the diagonal blocks and the blocks of cyclically adjacent centers `i + 1`,
`i`. Centers `1` and `3` are not adjacent, so the bound needs the block `block middleGram 3 1` as
the extra hypothesis `cross31 : ∀ k l, ⟪b 3 k, b 1 l⟫_ℝ = block middleGram 3 1 k l`.
`model_cross31` proves it for the fields `middleFields` of `Max.FanConstantOneModel`.

`direct_bound` and `centre_bound`: for every `z` in the span of `b 1`,
`‖mesh X b 3 z‖ ≤ 10/13 * ‖z‖` and `‖mesh X b 3 (mesh X b 0 z)‖ ≤ 10/13 * ‖z‖`. The kernel
computes the transfer matrices from the tracked tables by Gauss-Jordan elimination over `ℚ`, checks
their normal equations, and checks an exact factor `L * diagonal D * Lᵀ` with positive `D` of
`(10/13) ^ 2 * block middleGram 1 1 - Nᵀ * block middleGram 3 3 * N` for both transfers `N`. By
adjointness the same bounds hold from the span of `b 3` to the span of `b 1`
(`direct_bound_back`, `centre_bound_back`).

`bridge_contraction`: if every letter of `w : List (Fin 4)` is `0`, `1` or `3`, and `1` and `3`
both occur, then `‖W y‖ ≤ 10/13 * ‖y‖` for every `y ∈ Xᗮ`, where `W = wordMap (w.map (mesh X b))`.
Such a word contains a passage from one of the centers `1`, `3` to the other through letters `0`
only, and a run of letters `0` acts as `mesh X b 0` or as the identity.
`bridge_read_sq_le`: if `x` and `W x` lie in `K = span (b s)` for some center `s`, every read `r`
has `⟪r, W x - x⟫_ℝ ^ 2 ≤ 23 / 3 * ‖K.starProjection r‖ ^ 2 * (2 * loss (w.map (mesh X b)) x)`,
from `read_sq_le_of_contraction` with `q = 10/13`. `bridge_read_sq_le_center`: for every word over
`0`, `1`, `3`, with or without both `1` and `3`, and every `x` with `x` and `W x` in the span of
`b 0`, the squared read is at most `23 / 3 * (187 / 4788) * (2 * loss (w.map (mesh X b)) x)`;
`187 / 4788` is the squared norm of the projection of `g` onto the span of `b 0`. Words with
letters in `0` and one other center use `two_targets_bound`.

`bridge_constant_one_fails`: for the word with targets at the centers
`1, 0, 1, 0, 1, 0, 3, 0, 3, 0, 3, 0` (three excursions to each diagonal center) and the input
`x = b 0 0 + b 0 1 / 2 + b 0 4 / 2`, which `mesh X b 0` fixes, the absolute read exceeds
`‖P g - Q g‖ * √(2 * loss w x)`, where `P` and `Q` project onto `X ⊔ span (b 0)` and onto `X`.
So constant one fails on this alphabet, while `bridge_read_sq_le_center` holds with `23 / 3`.
The `model_` theorems state `bridge_read_sq_le_center` and `bridge_constant_one_fails` for the
fields and read of `Max.FanConstantOneModel`: the tables, `cross31` and the orthogonality are
proved there, and the conditions on the letters, on `x` and on `W x` remain.

`Max.WhitneyFanGeometry.tables` and `Max.WhitneyFanGeometry.block_31_inner` establish the
middle table hypotheses for the assembled Whitney fields. `Max.WhitneyFanSpace.whitneySpace_eq`
identifies the full spaces for the projections used there.
-/

namespace Max.FanBridgeGain

open Matrix RemeshingProjectionCycle FanConstantOneData FanConstantOne FanConstantOneModel
open RemeshingProjectionContraction
open scoped InnerProductSpace

set_option autoImplicit false

section Kernel

/-- `∑ i, a i * b i` for lists. -/
def dotL (a b : List ℚ) : ℚ := (List.zipWith (· * ·) a b).sum

/-- The rows of a `5 × 5` matrix. -/
def rowsOf (M : Matrix (Fin 5) (Fin 5) ℚ) : List (List ℚ) :=
  List.ofFn fun i => List.ofFn fun j => M i j

/-- The transpose of an `n`-column list matrix. -/
def transposeL (M : List (List ℚ)) (n : ℕ) : List (List ℚ) :=
  (List.range n).map fun j => M.map fun r => r.getD j 0

/-- The product of list matrices, the right factor with `n` columns. -/
def mulL (A B : List (List ℚ)) (n : ℕ) : List (List ℚ) :=
  A.map fun r => (transposeL B n).map fun c => dotL r c

/-- The product of a list matrix and a list vector. -/
def mulVecL (A : List (List ℚ)) (v : List ℚ) : List ℚ := A.map fun r => dotL r v

private def pivotRow (rows : List (List ℚ)) (c : ℕ) : ℕ :=
  ((List.range rows.length).filter fun i =>
    decide (c ≤ i) && decide ((rows.getD i []).getD c 0 ≠ 0)).headD c

private def swapL (rows : List (List ℚ)) (i j : ℕ) : List (List ℚ) :=
  (rows.set i (rows.getD j [])).set j (rows.getD i [])

private def stepGJ (rows : List (List ℚ)) (c : ℕ) : List (List ℚ) :=
  let rows := swapL rows c (pivotRow rows c)
  let pr := (rows.getD c []).map (· / (rows.getD c []).getD c 0)
  rows.mapIdx fun i r => if i = c then pr else List.zipWith (fun a b => a - r.getD c 0 * b) r pr

/-- Gauss-Jordan elimination on `A` augmented by the identity, for an `n × n` list matrix. The
result is a candidate inverse and nothing is proved about it here; the normal equations are checked
where it is used. -/
def invL (A : List (List ℚ)) (n : ℕ) : List (List ℚ) :=
  let aug := A.mapIdx fun i r => r ++ (List.range n).map fun j => if i = j then (1 : ℚ) else 0
  ((List.range n).foldl stepGJ aug).map fun r => r.drop n

/-- Unpivoted elimination on an `n × n` list matrix `M`, returning candidates `L` and `D` for
`M = L * diagonal D * Lᵀ`. Nothing is proved about them here, and a zero pivot yields a wrong
factor, as for `[[0, 1], [1, 0]]`. `direct_factor` and `centre_factor` check the two uses. -/
def ldlL : ℕ → List (List ℚ) → List (List ℚ) × List ℚ
  | 0, _ => ([], [])
  | n + 1, M =>
    let d := (M.headD []).headD 0
    let col := (M.drop 1).map fun r => if d = 0 then 0 else r.headD 0 / d
    let top := (M.headD []).drop 1
    let S := (List.zip col (M.drop 1)).map fun p =>
      List.zipWith (fun a t => a - p.1 * t) (p.2.drop 1) top
    let r := ldlL n S
    ((1 :: List.replicate n 0) :: (List.zip col r.1).map (fun p => p.1 :: p.2), d :: r.2)

/-- A `5 × 5` matrix from a list matrix. -/
def ofL (L : List (List ℚ)) : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.of fun i j => (L.getD i []).getD j 0

/-- A vector from a list. -/
def vecL (D : List ℚ) : Fin 5 → ℚ := fun i => D.getD i 0

/-- `(block middleGram t t)⁻¹ * block middleGram t s` by Gauss-Jordan elimination, the candidate
coordinate matrix of `mesh X b t` from the span of `b s` to the span of `b t`. The normal equations
are checked where it is used: `direct_normal`, `toCentre_normal`, `fromCentre_normal` and
`bridge_steps`. -/
def transferL (s t : Fin 4) : List (List ℚ) :=
  mulL (invL (rowsOf (block middleGram t t)) 5) (rowsOf (block middleGram t s)) 5

/-- The transfer from center `1` to center `3`. -/
def directN : Matrix (Fin 5) (Fin 5) ℚ := ofL (transferL 1 3)

/-- The transfer from center `1` to center `0`. -/
def toCentreN : Matrix (Fin 5) (Fin 5) ℚ := ofL (transferL 1 0)

/-- The transfer from center `0` to center `3`. -/
def fromCentreN : Matrix (Fin 5) (Fin 5) ℚ := ofL (transferL 0 3)

/-- `(10/13) ^ 2 * block middleGram 1 1 - Nᵀ * block middleGram 3 3 * N`. -/
def gap (N : Matrix (Fin 5) (Fin 5) ℚ) : Matrix (Fin 5) (Fin 5) ℚ :=
  (100 / 169 : ℚ) • block middleGram 1 1 - Nᵀ * block middleGram 3 3 * N

/-- The factor of `gap directN`. -/
def directLD : List (List ℚ) × List ℚ := ldlL 5 (rowsOf (gap directN))

/-- The factor of `gap (fromCentreN * toCentreN)`. -/
def centreLD : List (List ℚ) × List ℚ := ldlL 5 (rowsOf (gap (fromCentreN * toCentreN)))

theorem direct_normal : block middleGram 3 3 * directN = block middleGram 3 1 := by
  decide +kernel

theorem toCentre_normal : block middleGram 0 0 * toCentreN = block middleGram 0 1 := by
  decide +kernel

theorem fromCentre_normal : block middleGram 3 3 * fromCentreN = block middleGram 3 0 := by
  decide +kernel

theorem direct_factor : gap directN = ofL directLD.1 * diagonal (vecL directLD.2) *
    (ofL directLD.1)ᵀ ∧ ∀ i, 0 < vecL directLD.2 i := by
  decide +kernel

theorem centre_factor : gap (fromCentreN * toCentreN) = ofL centreLD.1 *
    diagonal (vecL centreLD.2) * (ofL centreLD.1)ᵀ ∧ ∀ i, 0 < vecL centreLD.2 i := by
  decide +kernel

end Kernel

section Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The real matrix of a rational one. -/
noncomputable def rm (M : Matrix (Fin 5) (Fin 5) ℚ) : Matrix (Fin 5) (Fin 5) ℝ :=
  M.map (Rat.castHom ℝ)

theorem rm_apply (M : Matrix (Fin 5) (Fin 5) ℚ) (k l : Fin 5) : rm M k l = (M k l : ℝ) := rfl

theorem rm_mul (M N : Matrix (Fin 5) (Fin 5) ℚ) : rm (M * N) = rm M * rm N := Matrix.map_mul

/-- `∑ k, c k • b i k` for real coefficients. -/
noncomputable def combR (b : Fin 4 → Fin 5 → H) (i : Fin 4) (c : Fin 5 → ℝ) : H :=
  ∑ k, c k • b i k

theorem combR_mem (b : Fin 4 → Fin 5 → H) (i : Fin 4) (c : Fin 5 → ℝ) :
    combR b i c ∈ Submodule.span ℝ (Set.range (b i)) :=
  Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

theorem exists_combR {b : Fin 4 → Fin 5 → H} {i : Fin 4} {z : H}
    (hz : z ∈ Submodule.span ℝ (Set.range (b i))) : ∃ c, z = combR b i c := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz
  exact ⟨c, rfl⟩

theorem inner_combR {b : Fin 4 → Fin 5 → H} {i j : Fin 4} {M : Matrix (Fin 5) (Fin 5) ℚ}
    (h : ∀ k l, ⟪b i k, b j l⟫_ℝ = M k l) (c d : Fin 5 → ℝ) :
    ⟪combR b i c, combR b j d⟫_ℝ = c ⬝ᵥ (rm M *ᵥ d) := by
  simp only [combR, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, h,
    dotProduct, mulVec, rm_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem norm_combR_sq {b : Fin 4 → Fin 5 → H} {i : Fin 4} {M : Matrix (Fin 5) (Fin 5) ℚ}
    (h : ∀ k l, ⟪b i k, b i l⟫_ℝ = M k l) (c : Fin 5 → ℝ) :
    ‖combR b i c‖ ^ 2 = c ⬝ᵥ (rm M *ᵥ c) := by
  rw [← real_inner_self_eq_norm_sq, inner_combR h]

variable {b : Fin 4 → Fin 5 → H} {g : H}

/-- If `A * N = B` for the Gram table `A` of `b t` and the cross table `B` of `b t, b s`, then
`mesh X b t` sends `combR b s c` to `combR b t (rm N *ᵥ c)`. -/
theorem mesh_combR (X : Submodule ℝ H) [FiniteDimensional ℝ X] (orth : ∀ i k, b i k ∈ Xᗮ)
    {s t : Fin 4} {A B N : Matrix (Fin 5) (Fin 5) ℚ} (hA : ∀ k l, ⟪b t k, b t l⟫_ℝ = A k l)
    (hB : ∀ k l, ⟪b t k, b s l⟫_ℝ = B k l) (normal : A * N = B) (c : Fin 5 → ℝ) :
    mesh X b t (combR b s c) = combR b t (rm N *ᵥ c) := by
  have comb : ∀ (i : Fin 4) (d : Fin 5 → ℝ), combR b i d ∈ Xᗮ := fun i d =>
    Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (orth i l)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.mem_sup_right (combR_mem b t _)) fun z hz => ?_
  obtain ⟨y, hy, β, hβ, rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hβ
  rw [inner_add_right, Submodule.inner_left_of_mem_orthogonal hy
    (Submodule.sub_mem _ (comb s _) (comb t _)), zero_add, inner_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  have hA' : ∀ l, ⟪b t l, b t m⟫_ℝ = A m l := fun l => by rw [real_inner_comm, hA]
  have hB' : ∀ l, ⟪b s l, b t m⟫_ℝ = B m l := fun l => by rw [real_inner_comm, hB]
  have e : (rm B *ᵥ c) m = (rm A *ᵥ (rm N *ᵥ c)) m := by
    rw [mulVec_mulVec, ← rm_mul, normal]
  simp only [mulVec, dotProduct, rm_apply] at e
  have key : ⟪combR b s c - combR b t (rm N *ᵥ c), b t m⟫_ℝ = 0 := by
    simp only [combR, inner_sub_left, sum_inner, real_inner_smul_left, hA', hB']
    rw [sub_eq_zero]
    calc ∑ l, c l * (B m l : ℝ) = ∑ l, (B m l : ℝ) * c l :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = ∑ l, (A m l : ℝ) * (rm N *ᵥ c) l := e
      _ = ∑ l, (rm N *ᵥ c) l * (A m l : ℝ) := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [real_inner_smul_right, key, mul_zero]

/-- A factor `L * diagonal D * Lᵀ` with `0 ≤ D` gives a nonnegative real quadratic form. -/
theorem quadratic_nonneg_of_factor {M L : Matrix (Fin 5) (Fin 5) ℚ} {D : Fin 5 → ℚ}
    (factor : M = L * diagonal D * Lᵀ) (hD : ∀ i, 0 ≤ D i) (c : Fin 5 → ℝ) :
    0 ≤ c ⬝ᵥ (rm M *ᵥ c) := by
  have e : rm M = rm L * diagonal (fun i => (D i : ℝ)) * (rm L)ᵀ := by
    rw [factor, rm_mul, rm_mul]
    congr 1
    congr 1
    ext i j
    simp only [rm_apply, diagonal_apply]
    split_ifs <;> simp
  have hv : c ᵥ* rm L = (rm L)ᵀ *ᵥ c := by rw [← vecMul_transpose, transpose_transpose]
  set v := (rm L)ᵀ *ᵥ c
  rw [e, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hv]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_nonneg fun i _ => by
    have h : (0 : ℝ) ≤ D i := by exact_mod_cast hD i
    nlinarith [sq_nonneg (v i)]

/-- A `mesh X b i` image of a vector of `Xᗮ` lies in the span of `b i`. -/
theorem mesh_mem_span (X : Submodule ℝ H) [FiniteDimensional ℝ X] (orth : ∀ i k, b i k ∈ Xᗮ)
    (i : Fin 4) {v : H} (hv : v ∈ Xᗮ) :
    mesh X b i v ∈ Submodule.span ℝ (Set.range (b i)) := by
  change (X ⊔ Submodule.span ℝ (Set.range (b i))).starProjection v ∈ _
  rw [starProjection_sup X (orth i), (Submodule.starProjection_apply_eq_zero_iff X).mpr hv,
    zero_add]
  exact Submodule.starProjection_apply_mem _ v

theorem span_le_orth (X : Submodule ℝ H) (orth : ∀ i k, b i k ∈ Xᗮ) (i : Fin 4) :
    Submodule.span ℝ (Set.range (b i)) ≤ Xᗮ :=
  Submodule.span_le.mpr (Set.range_subset_iff.mpr (orth i))

theorem mesh_fix_span (X : Submodule ℝ H) [FiniteDimensional ℝ X] (i : Fin 4) {v : H}
    (hv : v ∈ Submodule.span ℝ (Set.range (b i))) : mesh X b i v = v :=
  Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_sup_right hv)

private theorem norm_le_of_sq_le {a m : ℝ} (hm : 0 ≤ m) (h : a ^ 2 ≤ (10 / 13) ^ 2 * m ^ 2) :
    a ≤ 10 / 13 * m := by
  nlinarith [sq_nonneg (a - 10 / 13 * m), sq_nonneg (a + 10 / 13 * m)]

private theorem bound_of_gap {N : Matrix (Fin 5) (Fin 5) ℚ}
    (h11 : ∀ k l, ⟪b 1 k, b 1 l⟫_ℝ = block middleGram 1 1 k l)
    (h33 : ∀ k l, ⟪b 3 k, b 3 l⟫_ℝ = block middleGram 3 3 k l)
    (psd : ∀ c : Fin 5 → ℝ, 0 ≤ c ⬝ᵥ (rm (gap N) *ᵥ c)) (c : Fin 5 → ℝ) :
    ‖combR b 3 (rm N *ᵥ c)‖ ≤ 10 / 13 * ‖combR b 1 c‖ := by
  refine norm_le_of_sq_le (norm_nonneg _) ?_
  rw [norm_combR_sq h33, norm_combR_sq h11]
  have e : rm (gap N) = (100 / 169 : ℝ) • rm (block middleGram 1 1) -
      (rm N)ᵀ * rm (block middleGram 3 3) * rm N := by
    ext k l
    simp [gap, rm, Matrix.mul_apply, Rat.cast_sum, Rat.cast_mul, Rat.cast_sub]
  have form : c ⬝ᵥ (rm (gap N) *ᵥ c) = 100 / 169 * (c ⬝ᵥ (rm (block middleGram 1 1) *ᵥ c)) -
      (rm N *ᵥ c) ⬝ᵥ (rm (block middleGram 3 3) *ᵥ (rm N *ᵥ c)) := by
    rw [e, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec c (rm N)ᵀ, vecMul_transpose]
  have p := psd c
  rw [form] at p
  nlinarith [p]

variable (X : Submodule ℝ H) [FiniteDimensional ℝ X]

/-- For every `z` in the span of `b 1`, `‖mesh X b 3 z‖ ≤ 10/13 * ‖z‖`. -/
theorem direct_bound (tables : Tables middleGram middleLoad b g)
    (cross31 : ∀ k l, ⟪b 3 k, b 1 l⟫_ℝ = block middleGram 3 1 k l) (orth : ∀ i k, b i k ∈ Xᗮ)
    {z : H} (hz : z ∈ Submodule.span ℝ (Set.range (b 1))) :
    ‖mesh X b 3 z‖ ≤ 10 / 13 * ‖z‖ := by
  obtain ⟨c, rfl⟩ := exists_combR hz
  rw [mesh_combR X orth (tables.gram 3) cross31 direct_normal]
  exact bound_of_gap (tables.gram 1) (tables.gram 3)
    (quadratic_nonneg_of_factor direct_factor.1 fun i => (direct_factor.2 i).le) c

/-- For every `z` in the span of `b 1`, `‖mesh X b 3 (mesh X b 0 z)‖ ≤ 10/13 * ‖z‖`. -/
theorem centre_bound (tables : Tables middleGram middleLoad b g) (orth : ∀ i k, b i k ∈ Xᗮ)
    {z : H} (hz : z ∈ Submodule.span ℝ (Set.range (b 1))) :
    ‖mesh X b 3 (mesh X b 0 z)‖ ≤ 10 / 13 * ‖z‖ := by
  obtain ⟨c, rfl⟩ := exists_combR hz
  rw [mesh_combR X orth (tables.gram 0)
      (inner_adjacent tables middle_symm (Or.inr (by decide))) toCentre_normal,
    mesh_combR X orth (tables.gram 3)
      (inner_adjacent tables middle_symm (Or.inr (by decide))) fromCentre_normal,
    mulVec_mulVec, ← rm_mul]
  exact bound_of_gap (tables.gram 1) (tables.gram 3)
    (quadratic_nonneg_of_factor centre_factor.1 fun i => (centre_factor.2 i).le) c

private theorem proj_sq (p : Projection H) (v : H) : ‖p v‖ ^ 2 = ⟪v, p v⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, p.symmetric, p.idempotent]

/-- For every `z` in the span of `b 3`, `‖mesh X b 1 z‖ ≤ 10/13 * ‖z‖`. -/
theorem direct_bound_back (tables : Tables middleGram middleLoad b g)
    (cross31 : ∀ k l, ⟪b 3 k, b 1 l⟫_ℝ = block middleGram 3 1 k l) (orth : ∀ i k, b i k ∈ Xᗮ)
    {z : H} (hz : z ∈ Submodule.span ℝ (Set.range (b 3))) :
    ‖mesh X b 1 z‖ ≤ 10 / 13 * ‖z‖ := by
  set u := mesh X b 1 z
  have hu : u ∈ Submodule.span ℝ (Set.range (b 1)) :=
    mesh_mem_span X orth 1 (span_le_orth X orth 3 hz)
  have fwd := direct_bound X tables cross31 orth hu
  have e : ‖u‖ ^ 2 = ⟪z, mesh X b 3 u⟫_ℝ :=
    calc ‖u‖ ^ 2 = ⟪z, u⟫_ℝ := proj_sq _ _
      _ = ⟪mesh X b 3 z, u⟫_ℝ := by rw [mesh_fix_span X 3 hz]
      _ = ⟪z, mesh X b 3 u⟫_ℝ := (mesh X b 3).symmetric z u
  have cs := real_inner_le_norm z (mesh X b 3 u)
  have hz0 := norm_nonneg z
  have hu0 := norm_nonneg u
  have step : ‖u‖ ^ 2 ≤ ‖z‖ * (10 / 13 * ‖u‖) :=
    e ▸ cs.trans (mul_le_mul_of_nonneg_left fwd hz0)
  nlinarith

/-- For every `z` in the span of `b 3`, `‖mesh X b 1 (mesh X b 0 z)‖ ≤ 10/13 * ‖z‖`. -/
theorem centre_bound_back (tables : Tables middleGram middleLoad b g)
    (orth : ∀ i k, b i k ∈ Xᗮ) {z : H} (hz : z ∈ Submodule.span ℝ (Set.range (b 3))) :
    ‖mesh X b 1 (mesh X b 0 z)‖ ≤ 10 / 13 * ‖z‖ := by
  set u := mesh X b 1 (mesh X b 0 z)
  have h0 : mesh X b 0 z ∈ Xᗮ :=
    span_le_orth X orth 0 (mesh_mem_span X orth 0 (span_le_orth X orth 3 hz))
  have hu : u ∈ Submodule.span ℝ (Set.range (b 1)) := mesh_mem_span X orth 1 h0
  have fwd := centre_bound X tables orth hu
  have e : ‖u‖ ^ 2 = ⟪z, mesh X b 3 (mesh X b 0 u)⟫_ℝ :=
    calc ‖u‖ ^ 2 = ⟪mesh X b 0 z, u⟫_ℝ := proj_sq _ _
      _ = ⟪z, mesh X b 0 u⟫_ℝ := (mesh X b 0).symmetric z u
      _ = ⟪mesh X b 3 z, mesh X b 0 u⟫_ℝ := by rw [mesh_fix_span X 3 hz]
      _ = ⟪z, mesh X b 3 (mesh X b 0 u)⟫_ℝ := (mesh X b 3).symmetric z _
  have cs := real_inner_le_norm z (mesh X b 3 (mesh X b 0 u))
  have hz0 := norm_nonneg z
  have hu0 := norm_nonneg u
  have step : ‖u‖ ^ 2 ≤ ‖z‖ * (10 / 13 * ‖u‖) :=
    e ▸ cs.trans (mul_le_mul_of_nonneg_left fwd hz0)
  nlinarith

end Real

section Words

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {b : Fin 4 → Fin 5 → H} {g : H}
variable (X : Submodule ℝ H) [FiniteDimensional ℝ X]

private theorem proj_le (p : Projection H) (v : H) : ‖p v‖ ≤ ‖v‖ :=
  wordMap_contraction [p] v

private theorem passage (tables : Tables middleGram middleLoad b g)
    (cross31 : ∀ k l, ⟪b 3 k, b 1 l⟫_ℝ = block middleGram 3 1 k l) (orth : ∀ i k, b i k ∈ Xᗮ)
    {i j : Fin 4} (hij : i = 1 ∧ j = 3 ∨ i = 3 ∧ j = 1) {z : H}
    (hz : z ∈ Submodule.span ℝ (Set.range (b i))) :
    ‖mesh X b j z‖ ≤ 10 / 13 * ‖z‖ ∧ ‖mesh X b j (mesh X b 0 z)‖ ≤ 10 / 13 * ‖z‖ := by
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨direct_bound X tables cross31 orth hz, centre_bound X tables orth hz⟩
  · exact ⟨direct_bound_back X tables cross31 orth hz, centre_bound_back X tables orth hz⟩

/-- The state after a prefix `u` read from `y`: no diagonal letter yet, letters `0` and one
diagonal center `i` with the state at a vector of the span of `b i` or its `mesh X b 0` image,
or already contracted by `10/13`. -/
private def Inv (y : H) (u : List (Fin 4)) : Prop :=
  ((∀ k ∈ u, k = 0) ∧ (wordMap (u.map (mesh X b)) y = y ∨
      wordMap (u.map (mesh X b)) y = mesh X b 0 y)) ∨
    (∃ i : Fin 4, (i = 1 ∨ i = 3) ∧ (∀ k ∈ u, k = 0 ∨ k = i) ∧
      ∃ z ∈ Submodule.span ℝ (Set.range (b i)), ‖z‖ ≤ ‖y‖ ∧
        (wordMap (u.map (mesh X b)) y = z ∨ wordMap (u.map (mesh X b)) y = mesh X b 0 z)) ∨
    ‖wordMap (u.map (mesh X b)) y‖ ≤ 10 / 13 * ‖y‖

private theorem inv_all (tables : Tables middleGram middleLoad b g)
    (cross31 : ∀ k l, ⟪b 3 k, b 1 l⟫_ℝ = block middleGram 3 1 k l) (orth : ∀ i k, b i k ∈ Xᗮ)
    {y : H} (hy : y ∈ Xᗮ) (u : List (Fin 4)) (members : ∀ k ∈ u, k = 0 ∨ k = 1 ∨ k = 3) :
    Inv (b := b) X y u := by
  induction u using List.reverseRecOn with
  | nil => exact Or.inl ⟨fun k hk => absurd hk List.not_mem_nil, Or.inl rfl⟩
  | append_singleton u l ih =>
    have ih := ih fun k hk => members k (List.mem_append_left _ hk)
    have hl := members l (List.mem_append_right _ (List.mem_singleton_self l))
    have app : wordMap ((u ++ [l]).map (mesh X b)) y =
        mesh X b l (wordMap (u.map (mesh X b)) y) := by
      rw [List.map_append, wordMap_append, List.map_singleton, wordMap_single]
    have orth0 : ∀ i, ∀ v ∈ Submodule.span ℝ (Set.range (b i)), v ∈ Xᗮ := fun i v hv =>
      span_le_orth X orth i hv
    have mem_app : ∀ (P : Fin 4 → Prop), (∀ k ∈ u, P k) → P l → ∀ k ∈ u ++ [l], P k :=
      fun P hu hl' k hk => by
        rcases List.mem_append.mp hk with h | h
        · exact hu k h
        · rw [List.mem_singleton.mp h]; exact hl'
    unfold Inv at ih ⊢
    rw [app]
    generalize wordMap (u.map (mesh X b)) y = U at ih ⊢
    rcases ih with ⟨zero, hU⟩ | ⟨i, hi, letters, z, hz, hzy, hU⟩ | contracted
    · -- no diagonal letter yet
      have hUorth : U ∈ Xᗮ := by
        rcases hU with h | h
        · rw [h]; exact hy
        · rw [h]; exact orth0 0 _ (mesh_mem_span X orth 0 hy)
      rcases hl with rfl | hl1
      · refine Or.inl ⟨mem_app _ zero rfl, Or.inr ?_⟩
        rcases hU with h | h
        · rw [h]
        · rw [h]; exact (mesh X b 0).idempotent y
      · refine Or.inr (Or.inl ⟨l, hl1, mem_app _ (fun k hk => Or.inl (zero k hk)) (Or.inr rfl),
          mesh X b l U, mesh_mem_span X orth l hUorth, ?_, Or.inl rfl⟩)
        refine (proj_le _ U).trans ?_
        rcases hU with h | h
        · rw [h]
        · rw [h]; exact proj_le _ y
    · -- one diagonal center so far
      have hzorth := orth0 i z hz
      have hUz : ‖U‖ ≤ ‖z‖ := by
        rcases hU with h | h
        · rw [h]
        · rw [h]; exact proj_le _ z
      have hUorth : U ∈ Xᗮ := by
        rcases hU with h | h
        · rw [h]; exact hzorth
        · rw [h]; exact orth0 0 _ (mesh_mem_span X orth 0 hzorth)
      by_cases l0 : l = 0
      · subst l0
        refine Or.inr (Or.inl ⟨i, hi, mem_app _ letters (Or.inl rfl), z, hz, hzy, Or.inr ?_⟩)
        rcases hU with h | h
        · rw [h]
        · rw [h]; exact (mesh X b 0).idempotent z
      · by_cases li : l = i
        · subst li
          exact Or.inr (Or.inl ⟨l, hi, mem_app _ letters (Or.inr rfl), mesh X b l U,
            mesh_mem_span X orth l hUorth, ((proj_le _ U).trans hUz).trans hzy, Or.inl rfl⟩)
        · have hij : i = 1 ∧ l = 3 ∨ i = 3 ∧ l = 1 := by
            rcases hi with rfl | rfl <;> rcases hl with h | h | h <;>
              first | exact absurd h l0 | exact absurd h li | (left; exact ⟨rfl, h⟩) |
                (right; exact ⟨rfl, h⟩)
          obtain ⟨d1, d2⟩ := passage X tables cross31 orth hij hz
          refine Or.inr (Or.inr ?_)
          rcases hU with h | h
          · rw [h]; exact d1.trans (mul_le_mul_of_nonneg_left hzy (by norm_num))
          · rw [h]; exact d2.trans (mul_le_mul_of_nonneg_left hzy (by norm_num))
    · exact Or.inr (Or.inr ((proj_le _ U).trans contracted))

/-- If every letter of `w` is `0`, `1` or `3` and both `1` and `3` occur, then
`‖wordMap (w.map (mesh X b)) y‖ ≤ 10/13 * ‖y‖` for every `y ∈ Xᗮ`. -/
theorem bridge_contraction (tables : Tables middleGram middleLoad b g)
    (cross31 : ∀ k l, ⟪b 3 k, b 1 l⟫_ℝ = block middleGram 3 1 k l) (orth : ∀ i k, b i k ∈ Xᗮ)
    (w : List (Fin 4)) (members : ∀ k ∈ w, k = 0 ∨ k = 1 ∨ k = 3) (has1 : (1 : Fin 4) ∈ w)
    (has3 : (3 : Fin 4) ∈ w) {y : H} (hy : y ∈ Xᗮ) :
    ‖wordMap (w.map (mesh X b)) y‖ ≤ 10 / 13 * ‖y‖ := by
  rcases inv_all X tables cross31 orth hy w members with ⟨zero, -⟩ | ⟨i, -, letters, -⟩ | h
  · exact absurd (zero 1 has1) (by decide)
  · rcases letters 1 has1 with h1 | h1
    · exact absurd h1 (by decide)
    · rcases letters 3 has3 with h3 | h3
      · exact absurd h3 (by decide)
      · exact absurd (h1.trans h3.symm) (by decide)
  · exact h

/-- If every letter of `w` is `0`, `1` or `3`, both `1` and `3` occur, and `x` and `W x` lie in
`K = span (b s)`, every read `r` has
`⟪r, W x - x⟫_ℝ ^ 2 ≤ 23 / 3 * ‖K.starProjection r‖ ^ 2 * (2 * loss (w.map (mesh X b)) x)`. -/
theorem bridge_read_sq_le (tables : Tables middleGram middleLoad b g)
    (cross31 : ∀ k l, ⟪b 3 k, b 1 l⟫_ℝ = block middleGram 3 1 k l) (orth : ∀ i k, b i k ∈ Xᗮ)
    (w : List (Fin 4)) (members : ∀ k ∈ w, k = 0 ∨ k = 1 ∨ k = 3) (has1 : (1 : Fin 4) ∈ w)
    (has3 : (3 : Fin 4) ∈ w) (s : Fin 4) (r x : H)
    (hx : x ∈ Submodule.span ℝ (Set.range (b s)))
    (hWx : wordMap (w.map (mesh X b)) x ∈ Submodule.span ℝ (Set.range (b s))) :
    ⟪r, wordMap (w.map (mesh X b)) x - x⟫_ℝ ^ 2 ≤
      23 / 3 * ‖(Submodule.span ℝ (Set.range (b s))).starProjection r‖ ^ 2 *
        (2 * loss (w.map (mesh X b)) x) := by
  set K := Submodule.span ℝ (Set.range (b s))
  have e : ⟪r, wordMap (w.map (mesh X b)) x - x⟫_ℝ =
      ⟪K.starProjection r, wordMap (w.map (mesh X b)) x - x⟫_ℝ := by
    have h := K.starProjection_inner_eq_zero r _ (K.sub_mem hWx hx)
    rw [inner_sub_left, sub_eq_zero] at h
    exact h
  have c := bridge_contraction X tables cross31 orth w members has1 has3
    (span_le_orth X orth s hx)
  have bound := read_sq_le_of_contraction (w.map (mesh X b)) (K.starProjection r) x
    (by norm_num : (10 / 13 : ℝ) < 1) c
  have h23 : (1 + 10 / 13 : ℝ) / (1 - 10 / 13) = 23 / 3 := by norm_num
  rw [h23] at bound
  rw [e]
  exact bound

private theorem eta_value :
    middleProjection ⬝ᵥ (block middleGram 0 0 *ᵥ middleProjection) = 187 / 4788 := by
  decide +kernel

/-- The squared norm of the projection of `g` onto the span of `b 0` is `187 / 4788`. -/
theorem bridge_eta_sq (tables : Tables middleGram middleLoad b g) :
    ‖(Submodule.span ℝ (Set.range (b 0))).starProjection g‖ ^ 2 = 187 / 4788 := by
  rw [projection_eq tables middle_projection, ← real_inner_self_eq_norm_sq,
    inner_sums (tables.gram 0), eta_value]
  norm_num

private theorem two_targets_read (w : List (Fin 4)) (x g : H)
    (hx : x ∈ Submodule.span ℝ (Set.range (b 0)))
    (hWx : wordMap (w.map (mesh X b)) x ∈ Submodule.span ℝ (Set.range (b 0)))
    (eta : ‖(Submodule.span ℝ (Set.range (b 0))).starProjection g‖ ^ 2 = 187 / 4788)
    (two : ‖wordMap (w.map (mesh X b)) x - x‖ ^ 2 ≤ 2 * loss (w.map (mesh X b)) x) :
    ⟪g, wordMap (w.map (mesh X b)) x - x⟫_ℝ ^ 2 ≤
      23 / 3 * (187 / 4788) * (2 * loss (w.map (mesh X b)) x) := by
  set K := Submodule.span ℝ (Set.range (b 0))
  set v := wordMap (w.map (mesh X b)) x - x
  have e : ⟪g, v⟫_ℝ = ⟪K.starProjection g, v⟫_ℝ := by
    have h := K.starProjection_inner_eq_zero g v (K.sub_mem hWx hx)
    rw [inner_sub_left, sub_eq_zero] at h
    exact h
  have cs : ⟪K.starProjection g, v⟫_ℝ ^ 2 ≤ ‖K.starProjection g‖ ^ 2 * ‖v‖ ^ 2 := by
    have h := abs_real_inner_le_norm (K.starProjection g) v
    calc _ = |⟪K.starProjection g, v⟫_ℝ| ^ 2 := (sq_abs _).symm
      _ ≤ (‖K.starProjection g‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = _ := by ring
  have hl := loss_nonnegative (w.map (mesh X b)) x
  rw [e]
  rw [eta] at cs
  nlinarith [cs, two, sq_nonneg ‖v‖]

/-- For every word `w` whose letters are `0`, `1` or `3` and every `x` with `x` and `W x` in the
span of `b 0`, `⟪g, W x - x⟫_ℝ ^ 2 ≤ 23 / 3 * (187 / 4788) * (2 * loss (w.map (mesh X b)) x)`. -/
theorem bridge_read_sq_le_center (tables : Tables middleGram middleLoad b g)
    (cross31 : ∀ k l, ⟪b 3 k, b 1 l⟫_ℝ = block middleGram 3 1 k l) (orth : ∀ i k, b i k ∈ Xᗮ)
    (w : List (Fin 4)) (members : ∀ k ∈ w, k = 0 ∨ k = 1 ∨ k = 3) (x : H)
    (hx : x ∈ Submodule.span ℝ (Set.range (b 0)))
    (hWx : wordMap (w.map (mesh X b)) x ∈ Submodule.span ℝ (Set.range (b 0))) :
    ⟪g, wordMap (w.map (mesh X b)) x - x⟫_ℝ ^ 2 ≤
      23 / 3 * (187 / 4788) * (2 * loss (w.map (mesh X b)) x) := by
  set K := Submodule.span ℝ (Set.range (b 0))
  have eta := bridge_eta_sq tables
  by_cases has1 : (1 : Fin 4) ∈ w
  · by_cases has3 : (3 : Fin 4) ∈ w
    · have h := bridge_read_sq_le X tables cross31 orth w members has1 has3 0 g x hx hWx
      rwa [eta] at h
    · have two := two_targets_bound (mesh X b 0) (mesh X b 1) x (mesh_fix_span X 0 hx)
        (w.map (mesh X b)) (fun p hp => by
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
          rcases members k hk with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hk has3) (mesh_fix_span X 0 hWx)
      exact two_targets_read X w x g hx hWx eta two
  · have two := two_targets_bound (mesh X b 0) (mesh X b 3) x (mesh_fix_span X 0 hx)
      (w.map (mesh X b)) (fun p hp => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
        rcases members k hk with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hk has1
        · exact Or.inr rfl) (mesh_fix_span X 0 hWx)
    exact two_targets_read X w x g hx hWx eta two

end Words

section Witness

/-- The orbit rows along a path from the coordinates `v` at the center `s`. -/
def orbitL : Fin 4 → List (Fin 4) → List ℚ → List (List ℚ)
  | _, [], v => [v]
  | s, t :: rest, v => v :: orbitL t rest (mulVecL (transferL s t) v)

/-- Three excursions from center `0` to center `1`, then three to center `3`. -/
def bridgePath : List (Fin 4) := [1, 0, 1, 0, 1, 0, 3, 0, 3, 0, 3, 0]

/-- The coordinates `(1, 1/2, 0, 0, 1/2)`. -/
def bridgeWitness : Fin 5 → ℚ := ![1, 1 / 2, 0, 0, 1 / 2]

/-- Row `j` of the orbit of `bridgeWitness` along `bridgePath`, computed by the kernel. -/
def bridgeOrbit (j : ℕ) (k : Fin 5) : ℚ :=
  ((orbitL 0 bridgePath (List.ofFn bridgeWitness)).getD j []).getD k 0

private theorem bridge_start : bridgeOrbit 0 = bridgeWitness := by
  decide +kernel

private theorem bridge_steps : stepsHold middleGram bridgeOrbit 0 0 bridgePath = true := by
  decide +kernel

private theorem bridge_value :
    middleProjection ⬝ᵥ (block middleGram 0 0 *ᵥ middleProjection) *
        (bridgeWitness ⬝ᵥ (block middleGram 0 0 *ᵥ bridgeWitness) -
          bridgeOrbit 12 ⬝ᵥ (block middleGram 0 0 *ᵥ bridgeOrbit 12)) <
      (middleLoad ⬝ᵥ (bridgeOrbit 12 - bridgeWitness)) ^ 2 := by
  decide +kernel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {b : Fin 4 → Fin 5 → H} {g : H}

/-- For the word with targets `mesh X b` at the centers `1, 0, 1, 0, 1, 0, 3, 0, 3, 0, 3, 0` and
the input `x = ∑ k, bridgeWitness k • b 0 k`, `mesh X b 0` fixes `x` and the absolute read of `g`
exceeds `‖P g - Q g‖ * √(2 * loss w x)`, where `P` and `Q` are the orthogonal projections onto
`X ⊔ span (b 0)` and onto `X`. -/
theorem bridge_constant_one_fails (X : Submodule ℝ H) [FiniteDimensional ℝ X]
    (tables : Tables middleGram middleLoad b g) (orth : ∀ i k, b i k ∈ Xᗮ) :
    let x := ∑ k, (bridgeWitness k : ℝ) • b 0 k
    let w := bridgePath.map (mesh X b)
    mesh X b 0 x = x ∧
      ‖(X ⊔ Submodule.span ℝ (Set.range (b 0))).starProjection g - X.starProjection g‖ *
          Real.sqrt (2 * loss w x) < |⟪g, wordMap w x - x⟫_ℝ| := by
  intro x w
  refine ⟨mesh_fixes X _, ?_⟩
  have hx : x = ∑ k, (bridgeWitness k : ℝ) • b 0 k := rfl
  have word : wordMap w x = ∑ k, (bridgeOrbit 12 k : ℝ) • b 0 k := by
    rw [hx, ← bridge_start]
    exact wordMap_path X tables middle_symm orth bridgeOrbit bridgePath 0 0 bridge_steps
  have proj : (X ⊔ Submodule.span ℝ (Set.range (b 0))).starProjection g - X.starProjection g =
      ∑ k, (middleProjection k : ℝ) • b 0 k := by
    rw [starProjection_sup X (orth 0), add_sub_cancel_left, projection_eq tables middle_projection]
  have eta : ‖∑ k, (middleProjection k : ℝ) • b 0 k‖ ^ 2 =
      ((middleProjection ⬝ᵥ (block middleGram 0 0 *ᵥ middleProjection) : ℚ) : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, inner_sums (tables.gram 0)]
  have twice : 2 * loss w x = ((bridgeWitness ⬝ᵥ (block middleGram 0 0 *ᵥ bridgeWitness) -
      bridgeOrbit 12 ⬝ᵥ (block middleGram 0 0 *ᵥ bridgeOrbit 12) : ℚ) : ℝ) := by
    rw [word_loss, word, hx, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_sums (tables.gram 0), inner_sums (tables.gram 0), Rat.cast_sub]
  have read : ⟪g, wordMap w x - x⟫_ℝ =
      ((middleLoad ⬝ᵥ (bridgeOrbit 12 - bridgeWitness) : ℚ) : ℝ) := by
    rw [word, hx, inner_sub_right]
    simp only [inner_sum, real_inner_smul_right, tables.read, dotProduct, Pi.sub_apply,
      Rat.cast_sum, Rat.cast_mul, Rat.cast_sub]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [proj, ← Real.sqrt_sq (norm_nonneg (∑ k, (middleProjection k : ℝ) • b 0 k)), eta, twice,
    read]
  apply sqrt_mul_lt
  · rw [← eta]
    positivity
  · rw [← twice]
    linarith [loss_nonnegative w x]
  · exact_mod_cast bridge_value

end Witness

section Model

private theorem model_factor :
    middleFactor * diagonal middlePivots * middleFactorᵀ = middleGram := by
  decide +kernel

private theorem model_pivots : ∀ m, 0 ≤ middlePivots m := by
  decide +kernel

/-- The fields `middleFields` realize the block `block middleGram 3 1`. -/
theorem model_cross31 (k l : Fin 5) :
    ⟪middleFields 3 k, middleFields 1 l⟫_ℝ = block middleGram 3 1 k l := by
  rw [middleFields, middleFields, inner_field model_pivots, model_factor]
  rfl

/-- `bridge_read_sq_le_center` for the fields and read of `Max.FanConstantOneModel`. -/
theorem model_bridge_read_sq_le_center (w : List (Fin 4))
    (members : ∀ k ∈ w, k = 0 ∨ k = 1 ∨ k = 3) (x : Space 14)
    (hx : x ∈ Submodule.span ℝ (Set.range (middleFields 0)))
    (hWx : wordMap (w.map (mesh middleCommon middleFields)) x ∈
      Submodule.span ℝ (Set.range (middleFields 0))) :
    ⟪middleRead, wordMap (w.map (mesh middleCommon middleFields)) x - x⟫_ℝ ^ 2 ≤
      23 / 3 * (187 / 4788) * (2 * loss (w.map (mesh middleCommon middleFields)) x) :=
  bridge_read_sq_le_center middleCommon middle_realized model_cross31
    (fun _ _ => field_mem_orthogonal _ _ _) w members x hx hWx

/-- `bridge_constant_one_fails` for the fields and read of `Max.FanConstantOneModel`. -/
theorem model_bridge_constant_one_fails :
    let x := ∑ k, (bridgeWitness k : ℝ) • middleFields 0 k
    let w := bridgePath.map (mesh middleCommon middleFields)
    mesh middleCommon middleFields 0 x = x ∧
      ‖(middleCommon ⊔ Submodule.span ℝ (Set.range (middleFields 0))).starProjection middleRead -
          middleCommon.starProjection middleRead‖ * Real.sqrt (2 * loss w x) <
        |⟪middleRead, wordMap w x - x⟫_ℝ| :=
  bridge_constant_one_fails middleCommon middle_realized fun _ _ => field_mem_orthogonal _ _ _

end Model

end Max.FanBridgeGain

/-- info: 'Max.FanBridgeGain.direct_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FanBridgeGain.direct_bound

/-- info: 'Max.FanBridgeGain.centre_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FanBridgeGain.centre_bound

/-- info: 'Max.FanBridgeGain.bridge_contraction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FanBridgeGain.bridge_contraction

/-- info: 'Max.FanBridgeGain.bridge_read_sq_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FanBridgeGain.bridge_read_sq_le

/-- info: 'Max.FanBridgeGain.bridge_read_sq_le_center' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FanBridgeGain.bridge_read_sq_le_center

/-- info: 'Max.FanBridgeGain.bridge_constant_one_fails' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FanBridgeGain.bridge_constant_one_fails

/-- info: 'Max.FanBridgeGain.model_bridge_read_sq_le_center' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FanBridgeGain.model_bridge_read_sq_le_center

/-- info: 'Max.FanBridgeGain.model_bridge_constant_one_fails' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FanBridgeGain.model_bridge_constant_one_fails
