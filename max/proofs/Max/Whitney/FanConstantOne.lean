import Max.Remeshing.RemeshingProjectionCycle
import Max.Whitney.FanConstantOneData

/-! # Constant one fails for the square fan tables

`Tables G f b g` says that fields `b i k` (center `i : Fin 4`, field `k : Fin 5`) of a real inner
product space and a read `g` realize the diagonal blocks `block G i i` of a `20 × 20` rational
table `G`, its blocks `block G (i + 1) i` for every `i` modulo four, and the load `f` of `g`
against the fields of center `0`. For a finite-dimensional subspace `X`, `mesh X b i` is the
orthogonal projector onto `X ⊔ span (b i)`.

`constant_one_fails`: let `b`, `g` realize the tables `middleGram`, `middleLoad` of
`Max.FanConstantOneData` and let every `b i k` be orthogonal to `X`. For the word with targets
`mesh X b` at the centers `1, 2, 3, 2, 3, 0` and the input `x = ∑ k, middleWitness k • b 0 k`,
which `mesh X b 0` fixes, the absolute read `|⟪g, wordMap w x - x⟫_ℝ|` exceeds
`‖P g - Q g‖ * √(2 * loss w x)`, where `P` and `Q` are the orthogonal projections onto
`X ⊔ span (b 0)` and onto `X`.

`constant_one_fails_corner`: let `b`, `g` realize `cornerGram`, `cornerLoad` and let every `b i k`
be orthogonal to `X`. For the word with targets `mesh X b` at the centers `1, 2, 3, 0, 3, 0, 3, 0`
and the input `x = P g - Q g`, which `mesh X b 0` fixes, the absolute read exceeds
`‖x‖ * √(2 * loss w x)`. The proof is `negative_return_refutes`: for every subspace `K` with an
orthogonal projection, every read `g` and every word `w` such that `wordMap w` sends the
projection `x` of `g` onto `K` into `K` with `⟪x, wordMap w x⟫_ℝ < 0`, the absolute read of the
change of `x` exceeds `‖x‖ * √(2 * loss w x)`.

`starProjection_sup` gives `P g - Q g` as the projection of `g` onto `span (b 0)` when the fields
are orthogonal to `X`. The literal arithmetic is checked by the kernel over `ℚ`: the normal
equations of every step through the orbit tables, the symmetry of each table, and the final
rational inequality. `proofs/fan-constant-one-tables.py` computes the tables from the Whitney
geometry of the square fan. `Max.FanConstantOneModel` constructs fields that realize both tables.
`Max.WhitneyFanGeometry.tables` realizes the middle tables with the assembled Whitney fields.
The corner fixture has a separate geometry obligation.

Remark, computed outside Lean with rational arithmetic and not checked by Lean: the ratio of the
squared read to `‖P g - Q g‖ ^ 2 * 2 * loss w x` is about `1.00758` for the middle word at its
witness and about `1.03686` for the corner word at its input; over all inputs in the span of
`b 0` its largest values are about `1.01005` and `1.04157`.
-/

namespace Max.FanConstantOne

open Matrix RemeshingProjectionCycle FanConstantOneData
open scoped InnerProductSpace

set_option autoImplicit false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section General

/-- The span of five fields has an orthogonal projection. -/
instance spanHasOrthogonalProjection (v : Fin 5 → H) :
    (Submodule.span ℝ (Set.range v)).HasOrthogonalProjection := by
  haveI := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  infer_instance

/-- A finite-dimensional subspace plus the span of five fields has an orthogonal projection. -/
instance supHasOrthogonalProjection (X : Submodule ℝ H) [FiniteDimensional ℝ X] (v : Fin 5 → H) :
    (X ⊔ Submodule.span ℝ (Set.range v)).HasOrthogonalProjection := by
  haveI := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  infer_instance

/-- Let `x` be the orthogonal projection of `g` onto `K`. If `wordMap w x ∈ K` and
`⟪x, wordMap w x⟫_ℝ < 0`, then `‖x‖ * √(2 * loss w x) < |⟪g, wordMap w x - x⟫_ℝ|`. -/
theorem negative_return_refutes (K : Submodule ℝ H) [K.HasOrthogonalProjection] (g : H)
    (w : List (Projection H)) (mem : wordMap w (K.starProjection g) ∈ K)
    (negative : ⟪K.starProjection g, wordMap w (K.starProjection g)⟫_ℝ < 0) :
    ‖K.starProjection g‖ * Real.sqrt (2 * loss w (K.starProjection g)) <
      |⟪g, wordMap w (K.starProjection g) - K.starProjection g⟫_ℝ| := by
  set x := K.starProjection g
  have orthogonal : ⟪g - x, wordMap w x - x⟫_ℝ = 0 :=
    K.starProjection_inner_eq_zero g _ (K.sub_mem mem (K.starProjection_apply_mem g))
  have read : ⟪g, wordMap w x - x⟫_ℝ = ⟪x, wordMap w x⟫_ℝ - ‖x‖ ^ 2 := by
    rw [inner_sub_left, sub_eq_zero] at orthogonal
    rw [orthogonal, inner_sub_right, real_inner_self_eq_norm_sq]
  have root : Real.sqrt (2 * loss w x) ≤ ‖x‖ := by
    rw [word_loss w x]
    calc Real.sqrt (‖x‖ ^ 2 - ‖wordMap w x‖ ^ 2) ≤ Real.sqrt (‖x‖ ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖wordMap w x‖])
      _ = ‖x‖ := Real.sqrt_sq (norm_nonneg x)
  have bound := mul_le_mul_of_nonneg_left root (norm_nonneg x)
  rw [← sq] at bound
  rw [read, abs_of_neg (by linarith [sq_nonneg ‖x‖])]
  linarith

/-- If every `v k` is orthogonal to `X`, the projection onto `X ⊔ span v` is the sum of the
projections onto `X` and onto `span v`. -/
theorem starProjection_sup (X : Submodule ℝ H) [FiniteDimensional ℝ X] {v : Fin 5 → H}
    (orth : ∀ k, v k ∈ Xᗮ) (y : H) :
    (X ⊔ Submodule.span ℝ (Set.range v)).starProjection y =
      X.starProjection y + (Submodule.span ℝ (Set.range v)).starProjection y := by
  set S := Submodule.span ℝ (Set.range v)
  have hS : S ≤ Xᗮ := Submodule.span_le.mpr (Set.range_subset_iff.mpr orth)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.add_mem _ (Submodule.mem_sup_left (X.starProjection_apply_mem y))
      (Submodule.mem_sup_right (S.starProjection_apply_mem y))) fun z hz => ?_
  obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hz
  have h1 := X.starProjection_inner_eq_zero y a ha
  have h2 := S.starProjection_inner_eq_zero y c hc
  have h3 : ⟪S.starProjection y, a⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal ha (hS (S.starProjection_apply_mem y))
  have h4 : ⟪X.starProjection y, c⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (X.starProjection_apply_mem y) (hS hc)
  rw [inner_sub_left] at h1 h2
  simp only [inner_add_right, inner_sub_left, inner_add_left]
  linarith

/-- If `⟪u k, v l⟫_ℝ = M k l`, the combinations of `u` and `v` with rational coefficients `p`, `q`
have inner product `p ⬝ᵥ (M *ᵥ q)`. -/
theorem inner_sums {u v : Fin 5 → H} {M : Matrix (Fin 5) (Fin 5) ℚ}
    (h : ∀ k l, ⟪u k, v l⟫_ℝ = M k l) (p q : Fin 5 → ℚ) :
    ⟪∑ k, (p k : ℝ) • u k, ∑ l, (q l : ℝ) • v l⟫_ℝ = ((p ⬝ᵥ (M *ᵥ q) : ℚ) : ℝ) := by
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, h, dotProduct,
    mulVec, Rat.cast_sum, Rat.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- For `0 ≤ E`, `0 ≤ L` and `E * L < r ^ 2`, `√E * √L < |r|`. -/
theorem sqrt_mul_lt {E L r : ℝ} (hE : 0 ≤ E) (hL : 0 ≤ L) (h : E * L < r ^ 2) :
    Real.sqrt E * Real.sqrt L < |r| := by
  rw [← Real.sqrt_mul hE, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (mul_nonneg hE hL) h

end General

section Tables

/-- Block `(i, j)` of a table indexed by `Fin 20`: rows `5 i + k` and columns `5 j + l`. -/
def block (G : Matrix (Fin 20) (Fin 20) ℚ) (i j : Fin 4) : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.of fun k l => G ⟨5 * i.val + k.val, by omega⟩ ⟨5 * j.val + l.val, by omega⟩

/-- The fields `b i k` and the read `g` realize the diagonal blocks of `G`, its blocks
`(i + 1, i)` for every `i` modulo four, and the load `f` of `g` against the fields of center
`0`. -/
structure Tables (G : Matrix (Fin 20) (Fin 20) ℚ) (f : Fin 5 → ℚ) (b : Fin 4 → Fin 5 → H)
    (g : H) : Prop where
  gram : ∀ i k l, ⟪b i k, b i l⟫_ℝ = block G i i k l
  cross : ∀ i k l, ⟪b (i + 1) k, b i l⟫_ℝ = block G (i + 1) i k l
  read : ∀ k, ⟪g, b 0 k⟫_ℝ = f k

/-- The orthogonal projector onto `X ⊔ span (b i)`. -/
noncomputable def mesh (X : Submodule ℝ H) [FiniteDimensional ℝ X] (b : Fin 4 → Fin 5 → H)
    (i : Fin 4) : Projection H :=
  Projection.ofSubmodule (X ⊔ Submodule.span ℝ (Set.range (b i)))

variable {G : Matrix (Fin 20) (Fin 20) ℚ} {f : Fin 5 → ℚ} {b : Fin 4 → Fin 5 → H} {g : H}

/-- For a symmetric `G` and centers `s`, `t` adjacent modulo four, `⟪b t k, b s l⟫_ℝ` is
`block G t s k l`. -/
theorem inner_adjacent (tables : Tables G f b g) (symm : Gᵀ = G) {s t : Fin 4}
    (adj : t = s + 1 ∨ s = t + 1) (k l : Fin 5) : ⟪b t k, b s l⟫_ℝ = block G t s k l := by
  rcases adj with rfl | rfl
  · exact tables.cross s k l
  · rw [real_inner_comm, tables.cross t l k]
    simp only [block, Matrix.of_apply]
    exact congrArg (fun r : ℚ => (r : ℝ)) (congrFun (congrFun symm _) _)

/-- If `A *ᵥ q = B *ᵥ p` for the Gram table `A` of `b t` and the cross table `B` of `b t, b s`,
`mesh X b t` sends `∑ l, p l • b s l` to `∑ l, q l • b t l`. -/
theorem mesh_sum (X : Submodule ℝ H) [FiniteDimensional ℝ X] (orth : ∀ i k, b i k ∈ Xᗮ)
    {s t : Fin 4} {A B : Matrix (Fin 5) (Fin 5) ℚ} (hA : ∀ k l, ⟪b t k, b t l⟫_ℝ = A k l)
    (hB : ∀ k l, ⟪b t k, b s l⟫_ℝ = B k l) {p q : Fin 5 → ℚ} (normal : A *ᵥ q = B *ᵥ p) :
    mesh X b t (∑ l, (p l : ℝ) • b s l) = ∑ l, (q l : ℝ) • b t l := by
  have comb : ∀ (i : Fin 4) (c : Fin 5 → ℝ), ∑ l, c l • b i l ∈ Xᗮ := fun i c =>
    Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (orth i l)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.mem_sup_right (Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))) fun z hz => ?_
  obtain ⟨y, hy, β, hβ, rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hβ
  rw [inner_add_right, Submodule.inner_left_of_mem_orthogonal hy
    (Submodule.sub_mem _ (comb s _) (comb t _)), zero_add, inner_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  have e := congrArg (fun v : Fin 5 → ℚ => (v m : ℝ)) normal
  simp only [mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul] at e
  have hA' : ∀ l, ⟪b t l, b t m⟫_ℝ = A m l := fun l => by rw [real_inner_comm, hA]
  have hB' : ∀ l, ⟪b s l, b t m⟫_ℝ = B m l := fun l => by rw [real_inner_comm, hB]
  have key : ⟪∑ l, (p l : ℝ) • b s l - ∑ l, (q l : ℝ) • b t l, b t m⟫_ℝ = 0 := by
    simp only [inner_sub_left, sum_inner, real_inner_smul_left, hA', hB']
    rw [sub_eq_zero]
    calc ∑ l, (p l : ℝ) * (B m l : ℝ) = ∑ l, (B m l : ℝ) * (p l : ℝ) :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = ∑ l, (A m l : ℝ) * (q l : ℝ) := e.symm
      _ = ∑ l, (q l : ℝ) * (A m l : ℝ) := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [real_inner_smul_right, key, mul_zero]

/-- `true` when, starting from the stop `s` and the row `j` of `orbit`, every stop of `path` is
adjacent modulo four to the stop before it and the next row of `orbit` solves the normal
equations of that step. -/
def stepsHold (G : Matrix (Fin 20) (Fin 20) ℚ) (orbit : ℕ → Fin 5 → ℚ) :
    ℕ → Fin 4 → List (Fin 4) → Bool
  | _, _, [] => true
  | j, s, t :: rest => decide (t = s + 1 ∨ s = t + 1) &&
      decide (block G t t *ᵥ orbit (j + 1) = block G t s *ᵥ orbit j) &&
      stepsHold G orbit (j + 1) t rest

/-- The last stop of `path` after the stop `s`. -/
def lastStop : Fin 4 → List (Fin 4) → Fin 4
  | s, [] => s
  | _, t :: rest => lastStop t rest

/-- If `stepsHold G orbit j s path`, the word with targets `mesh X b` at the stops of `path` sends
the combination of `b s` by row `j` of `orbit` to the combination of the fields of the last stop
by row `j + path.length`. -/
theorem wordMap_path (X : Submodule ℝ H) [FiniteDimensional ℝ X] (tables : Tables G f b g)
    (symm : Gᵀ = G) (orth : ∀ i k, b i k ∈ Xᗮ) (orbit : ℕ → Fin 5 → ℚ) :
    ∀ (path : List (Fin 4)) (j : ℕ) (s : Fin 4), stepsHold G orbit j s path = true →
      wordMap (path.map (mesh X b)) (∑ l, (orbit j l : ℝ) • b s l) =
        ∑ l, (orbit (j + path.length) l : ℝ) • b (lastStop s path) l
  | [], j, s, _ => by simp [lastStop]
  | t :: rest, j, s, h => by
    simp only [stepsHold, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨adj, normal⟩, h⟩ := h
    rw [List.map_cons, wordMap_cons,
      mesh_sum X orth (tables.gram t) (inner_adjacent tables symm adj) normal,
      wordMap_path X tables symm orth orbit rest (j + 1) t h, List.length_cons, lastStop,
      show j + 1 + rest.length = j + (rest.length + 1) by omega]

/-- If `block G 0 0 *ᵥ p = f`, the projection of `g` onto `span (b 0)` is `∑ k, p k • b 0 k`. -/
theorem projection_eq (tables : Tables G f b g) {p : Fin 5 → ℚ} (hp : block G 0 0 *ᵥ p = f) :
    (Submodule.span ℝ (Set.range (b 0))).starProjection g = ∑ k, (p k : ℝ) • b 0 k := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))
    fun z hz => ?_
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz
  rw [inner_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  have e := congrArg (fun v : Fin 5 → ℚ => (v m : ℝ)) hp
  simp only [mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul] at e
  have hG : ∀ l, ⟪b 0 l, b 0 m⟫_ℝ = block G 0 0 m l := fun l => by
    rw [real_inner_comm, tables.gram]
  have key : ⟪g - ∑ l, (p l : ℝ) • b 0 l, b 0 m⟫_ℝ = 0 := by
    simp only [inner_sub_left, tables.read, sum_inner, real_inner_smul_left, hG]
    rw [sub_eq_zero]
    calc (f m : ℝ) = ∑ l, (block G 0 0 m l : ℝ) * (p l : ℝ) := e.symm
      _ = ∑ l, (p l : ℝ) * (block G 0 0 m l : ℝ) := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [real_inner_smul_right, key, mul_zero]

/-- A combination of the fields of center `0` is fixed by `mesh X b 0`. -/
theorem mesh_fixes (X : Submodule ℝ H) [FiniteDimensional ℝ X] (c : Fin 5 → ℝ) :
    mesh X b 0 (∑ k, c k • b 0 k) = ∑ k, c k • b 0 k :=
  Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_sup_right
    (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)))

end Tables

section Middle

/-- The witness `(1, 1/2, -1/16, 0, 7/16)`. -/
def middleWitness : Fin 5 → ℚ := ![1, 1 / 2, -1 / 16, 0, 7 / 16]

/-- The targets of the middle word: the centers `1, 2, 3, 2, 3, 0`. -/
def middlePath : List (Fin 4) := [1, 2, 3, 2, 3, 0]

/-- `middleGram` is symmetric. -/
theorem middle_symm : middleGramᵀ = middleGram := by
  decide +kernel

private theorem middle_start : middleOrbit 0 = middleWitness := by
  decide +kernel

/-- `middleProjection` solves `block middleGram 0 0 *ᵥ p = middleLoad`. -/
theorem middle_projection : block middleGram 0 0 *ᵥ middleProjection = middleLoad := by
  decide +kernel

private theorem middle_steps : stepsHold middleGram middleOrbit 0 0 middlePath = true := by
  decide +kernel

private theorem middle_value :
    middleProjection ⬝ᵥ (block middleGram 0 0 *ᵥ middleProjection) *
        (middleWitness ⬝ᵥ (block middleGram 0 0 *ᵥ middleWitness) -
          middleOrbit 6 ⬝ᵥ (block middleGram 0 0 *ᵥ middleOrbit 6)) <
      (middleLoad ⬝ᵥ (middleOrbit 6 - middleWitness)) ^ 2 := by
  decide +kernel

variable {b : Fin 4 → Fin 5 → H} {g : H}

/-- Let `b`, `g` realize `middleGram`, `middleLoad`, and let every `b i k` be orthogonal to the
finite-dimensional subspace `X`. For the word with targets `mesh X b` at the centers
`1, 2, 3, 2, 3, 0` and the input `x = ∑ k, middleWitness k • b 0 k`, `mesh X b 0` fixes `x` and
the absolute read of `g` exceeds `‖P g - Q g‖ * √(2 * loss w x)`, where `P` and `Q` are the
orthogonal projections onto `X ⊔ span (b 0)` and onto `X`. -/
theorem constant_one_fails (X : Submodule ℝ H) [FiniteDimensional ℝ X]
    (tables : Tables middleGram middleLoad b g) (orth : ∀ i k, b i k ∈ Xᗮ) :
    let x := ∑ k, (middleWitness k : ℝ) • b 0 k
    let w := middlePath.map (mesh X b)
    mesh X b 0 x = x ∧
      ‖(X ⊔ Submodule.span ℝ (Set.range (b 0))).starProjection g - X.starProjection g‖ *
          Real.sqrt (2 * loss w x) < |⟪g, wordMap w x - x⟫_ℝ| := by
  intro x w
  refine ⟨mesh_fixes X _, ?_⟩
  have hx : x = ∑ k, (middleWitness k : ℝ) • b 0 k := rfl
  have word : wordMap w x = ∑ k, (middleOrbit 6 k : ℝ) • b 0 k := by
    rw [hx, ← middle_start]
    exact wordMap_path X tables middle_symm orth middleOrbit middlePath 0 0 middle_steps
  have proj : (X ⊔ Submodule.span ℝ (Set.range (b 0))).starProjection g - X.starProjection g =
      ∑ k, (middleProjection k : ℝ) • b 0 k := by
    rw [starProjection_sup X (orth 0), add_sub_cancel_left, projection_eq tables middle_projection]
  have eta : ‖∑ k, (middleProjection k : ℝ) • b 0 k‖ ^ 2 =
      ((middleProjection ⬝ᵥ (block middleGram 0 0 *ᵥ middleProjection) : ℚ) : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, inner_sums (tables.gram 0)]
  have twice : 2 * loss w x = ((middleWitness ⬝ᵥ (block middleGram 0 0 *ᵥ middleWitness) -
      middleOrbit 6 ⬝ᵥ (block middleGram 0 0 *ᵥ middleOrbit 6) : ℚ) : ℝ) := by
    rw [word_loss, word, hx, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_sums (tables.gram 0), inner_sums (tables.gram 0), Rat.cast_sub]
  have read : ⟪g, wordMap w x - x⟫_ℝ =
      ((middleLoad ⬝ᵥ (middleOrbit 6 - middleWitness) : ℚ) : ℝ) := by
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
  · exact_mod_cast middle_value

end Middle

section Corner

/-- The targets of the corner word: the centers `1, 2, 3, 0, 3, 0, 3, 0`. -/
def cornerPath : List (Fin 4) := [1, 2, 3, 0, 3, 0, 3, 0]

/-- `cornerGram` is symmetric. -/
theorem corner_symm : cornerGramᵀ = cornerGram := by
  decide +kernel

/-- Row `0` of `cornerOrbit` solves `block cornerGram 0 0 *ᵥ p = cornerLoad`. -/
theorem corner_projection : block cornerGram 0 0 *ᵥ cornerOrbit 0 = cornerLoad := by
  decide +kernel

private theorem corner_steps : stepsHold cornerGram cornerOrbit 0 0 cornerPath = true := by
  decide +kernel

private theorem corner_value : cornerOrbit 0 ⬝ᵥ (block cornerGram 0 0 *ᵥ cornerOrbit 8) < 0 := by
  decide +kernel

variable {b : Fin 4 → Fin 5 → H} {g : H}

/-- Let `b`, `g` realize `cornerGram`, `cornerLoad`, and let every `b i k` be orthogonal to the
finite-dimensional subspace `X`. For the word with targets `mesh X b` at the centers
`1, 2, 3, 0, 3, 0, 3, 0` and the input `x = P g - Q g`, where `P` and `Q` are the orthogonal
projections onto `X ⊔ span (b 0)` and onto `X`, `mesh X b 0` fixes `x` and the absolute read of
`g` exceeds `‖x‖ * √(2 * loss w x)`. -/
theorem constant_one_fails_corner (X : Submodule ℝ H) [FiniteDimensional ℝ X]
    (tables : Tables cornerGram cornerLoad b g) (orth : ∀ i k, b i k ∈ Xᗮ) :
    let x := (X ⊔ Submodule.span ℝ (Set.range (b 0))).starProjection g - X.starProjection g
    let w := cornerPath.map (mesh X b)
    mesh X b 0 x = x ∧ ‖x‖ * Real.sqrt (2 * loss w x) < |⟪g, wordMap w x - x⟫_ℝ| := by
  intro x w
  have hx : x = (Submodule.span ℝ (Set.range (b 0))).starProjection g := by
    change _ - _ = _
    rw [starProjection_sup X (orth 0), add_sub_cancel_left]
  have start : (Submodule.span ℝ (Set.range (b 0))).starProjection g =
      ∑ k, (cornerOrbit 0 k : ℝ) • b 0 k :=
    projection_eq tables corner_projection
  have word : wordMap w ((Submodule.span ℝ (Set.range (b 0))).starProjection g) =
      ∑ k, (cornerOrbit 8 k : ℝ) • b 0 k := by
    rw [start]
    exact wordMap_path X tables corner_symm orth cornerOrbit cornerPath 0 0 corner_steps
  refine ⟨by rw [hx, start]; exact mesh_fixes X _, ?_⟩
  rw [hx]
  refine negative_return_refutes _ g w ?_ ?_
  · rw [word]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · rw [word, start, inner_sums (tables.gram 0)]
    exact_mod_cast corner_value

end Corner

end Max.FanConstantOne

/-- info: 'Max.FanConstantOne.constant_one_fails' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FanConstantOne.constant_one_fails

/-- info: 'Max.FanConstantOne.constant_one_fails_corner' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FanConstantOne.constant_one_fails_corner

/-- info: 'Max.FanConstantOne.negative_return_refutes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FanConstantOne.negative_return_refutes
