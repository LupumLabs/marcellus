import Max.Remeshing.RemeshingProjectionNested
import Max.Whitney.FanConstantOneModel

/-! # The centre instance of the square fan: exact gain

Throughout, the fields `b i k` of a real inner product space and the read `g` realize the middle
tables of `Max.FanConstantOneData` (`Tables middleGram middleLoad b g`). Write `V` for the span of
the fields `b 0 k` of center `0`, `ĝ` for the orthogonal projection of `g` onto `V`, and
`comb b i c = ∑ k, c k • b i k` for rational coefficients `c`. The vectors
`aV b = comb b 0 (-4, -1, 2, 1, 0)`, `a2V b = comb b 0 (0, -1, 0, 1, 0)`,
`bV b = comb b 0 (-4, -2, 1, 0, -1)` and `b2V b = comb b 0 (0, 0, -1, 0, 1)` have the Gram values
of `facts`: `aV b` is orthogonal to `a2V b` and `bV b` to `b2V b`, with squared norms `22 / 7` and
`76 / 99`, so each pair spans a plane. The letters are `centerV b`, `centerY b` and
`centerY' b`, the orthogonal projections onto `V`, onto the span of `aV b` and `a2V b`, and onto
the span of `bV b` and `b2V b`. By `centerY_span` and
`centerY'_span` these planes are also spanned by `comb b 0 (-2, 0, 1, 0, 0)` and
`comb b 0 (0, -1, 0, 1, 0)`, and by `comb b 0 (2, 1, 0, 0, 0)` and `comb b 0 (0, 0, -1, 0, 1)`.
By `centerY_le` the first plane lies in `V` and in the span of the fields of center `3`; by
`centerY'_le` the second lies in `V` and in the span of the fields of center `1`. Lean checks
these containments and nothing more about the planes: that zigzag words of the square fan converge
to the projections onto them is not checked here.

`center_eta_sq`: `‖ĝ‖ ^ 2 = 187 / 4788`. `center_read_sq_le`: for every word `w` whose letters are
`centerV b`, `centerY b` or `centerY' b` and every `x ∈ V`,
`⟪g, W x - x⟫_ℝ ^ 2 ≤ 12033 / 10285 * ‖ĝ‖ ^ 2 * (2 * loss w x)`, where `W` is the word map. The
proof removes the letters `centerV b`, which fix `V`, reduces the word to an alternation by
`alternation_normal_form`, and applies `StorageCertificate.read_sq_le` to `centerCertificate`. That
certificate has a start node, a node after each first letter, two more nodes after the first
letter `centerY' b`, and a two-node cycle whose states are multiples of `aV b` and of `bV b`. Its
storages are rational quadratic forms in the multiplier and the coordinate along `aV b` or
`bV b`, or constant multiples of the squared multiplier. Through the Gram data of the tables,
every step inequality reduces to the nonnegativity of a sum of nonnegative rational multiples of
squares of reals, or, for the two edges from the start node, of the square of a norm.
`supply_line_a` and `supply_line_b` give the supplies of the steps between the two lines.

`center_sharp`: for `x = comb b 0 (1832, 1503, 1119, 587, 2035)` and the word
`[centerY b, centerY' b]`, and for `x = comb b 0 (4872, 2491, -173, 55, 2263)` and the word
`[centerY' b, centerY b]`, the read is `573`, `2 * loss w x = 7185420`, and the bound of
`center_read_sq_le` is an equality. `center_even_refutes`: for every `k ≥ 1`, both alternations of
`2 k` letters violate the bound with constant one at the input `ĝ`, through
`negative_return_refutes`. `center_odd_one`: every alternation of odd length satisfies
`|⟪g, W x - x⟫_ℝ| ≤ ‖ĝ‖ * √(2 * loss w x)` for `x ∈ V`. `model_center_read_sq_le` and
`model_center_sharp` state `center_read_sq_le` and `center_sharp` for the fields `middleFields`
and the read `middleRead` of `Max.FanConstantOneModel`, with no hypothesis left.
-/

namespace Max.FanCenterGain

open Matrix RemeshingProjectionCycle RemeshingProjectionNested FanConstantOneData FanConstantOne
open scoped InnerProductSpace

set_option autoImplicit false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section Pair

/-- The span of two vectors has an orthogonal projection. -/
scoped instance pairHasOrthogonalProjection (u v : H) :
    (Submodule.span ℝ {u, v}).HasOrthogonalProjection := by
  haveI := FiniteDimensional.span_of_finite ℝ (Set.toFinite ({u, v} : Set H))
  infer_instance

/-- The projection onto the span of two orthogonal vectors with nonzero squared norms. -/
theorem pair_starProjection (u v w : H) (huv : ⟪u, v⟫_ℝ = 0) (hu : ⟪u, u⟫_ℝ ≠ 0)
    (hv : ⟪v, v⟫_ℝ ≠ 0) : (Submodule.span ℝ {u, v}).starProjection w =
      (⟪w, u⟫_ℝ / ⟪u, u⟫_ℝ) • u + (⟪w, v⟫_ℝ / ⟪v, v⟫_ℝ) • v := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))) fun z hz => ?_
  obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.mp hz
  have hvu : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm, huv]
  simp only [inner_add_right, inner_sub_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_right, huv, hvu]
  field_simp
  ring

/-- A projection of the form `Projection.ofSubmodule K` applies `K.starProjection`. -/
theorem ofSubmodule_apply (K : Submodule ℝ H) [K.HasOrthogonalProjection] (v : H) :
    Projection.ofSubmodule K v = K.starProjection v := rfl

end Pair

section Data

/-- `∑ k, c k • b i k`. -/
noncomputable def comb (b : Fin 4 → Fin 5 → H) (i : Fin 4) (c : Fin 5 → ℚ) : H :=
  ∑ k, (c k : ℝ) • b i k

/-- Coordinates of `aV`. -/
def aC : Fin 5 → ℚ := ![-4, -1, 2, 1, 0]
/-- Coordinates of `a2V`. -/
def a2C : Fin 5 → ℚ := ![0, -1, 0, 1, 0]
/-- Coordinates of `bV`. -/
def bC : Fin 5 → ℚ := ![-4, -2, 1, 0, -1]
/-- Coordinates of `b2V`. -/
def b2C : Fin 5 → ℚ := ![0, 0, -1, 0, 1]

/-- `comb b 0 aC`. -/
noncomputable def aV (b : Fin 4 → Fin 5 → H) : H := comb b 0 aC
/-- `comb b 0 a2C`. -/
noncomputable def a2V (b : Fin 4 → Fin 5 → H) : H := comb b 0 a2C
/-- `comb b 0 bC`. -/
noncomputable def bV (b : Fin 4 → Fin 5 → H) : H := comb b 0 bC
/-- `comb b 0 b2C`. -/
noncomputable def b2V (b : Fin 4 → Fin 5 → H) : H := comb b 0 b2C

/-- The projection onto `V`, the span of the fields of center `0`. -/
noncomputable def centerV (b : Fin 4 → Fin 5 → H) : Projection H :=
  Projection.ofSubmodule (Submodule.span ℝ (Set.range (b 0)))

/-- The projection onto the span of `aV b` and `a2V b`. -/
noncomputable def centerY (b : Fin 4 → Fin 5 → H) : Projection H :=
  Projection.ofSubmodule (Submodule.span ℝ {aV b, a2V b})

/-- The projection onto the span of `bV b` and `b2V b`. -/
noncomputable def centerY' (b : Fin 4 → Fin 5 → H) : Projection H :=
  Projection.ofSubmodule (Submodule.span ℝ {bV b, b2V b})

theorem comb_mem (b : Fin 4 → Fin 5 → H) (c : Fin 5 → ℚ) :
    comb b 0 c ∈ Submodule.span ℝ (Set.range (b 0)) :=
  Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

private theorem gram_aa : aC ⬝ᵥ (block middleGram 0 0 *ᵥ aC) = 22 / 7 := by decide +kernel
private theorem gram_aa2 : aC ⬝ᵥ (block middleGram 0 0 *ᵥ a2C) = 0 := by decide +kernel
private theorem gram_ab : aC ⬝ᵥ (block middleGram 0 0 *ᵥ bC) = 8 / 7 := by decide +kernel
private theorem gram_ab2 : aC ⬝ᵥ (block middleGram 0 0 *ᵥ b2C) = 0 := by decide +kernel
private theorem gram_a2a2 : a2C ⬝ᵥ (block middleGram 0 0 *ᵥ a2C) = 76 / 99 := by decide +kernel
private theorem gram_a2b : a2C ⬝ᵥ (block middleGram 0 0 *ᵥ bC) = 0 := by decide +kernel
private theorem gram_a2b2 : a2C ⬝ᵥ (block middleGram 0 0 *ᵥ b2C) = 0 := by decide +kernel
private theorem gram_bb : bC ⬝ᵥ (block middleGram 0 0 *ᵥ bC) = 22 / 7 := by decide +kernel
private theorem gram_bb2 : bC ⬝ᵥ (block middleGram 0 0 *ᵥ b2C) = 0 := by decide +kernel
private theorem gram_b2b2 : b2C ⬝ᵥ (block middleGram 0 0 *ᵥ b2C) = 76 / 99 := by decide +kernel
private theorem gram_a2a : a2C ⬝ᵥ (block middleGram 0 0 *ᵥ aC) = 0 := by decide +kernel
private theorem gram_ba : bC ⬝ᵥ (block middleGram 0 0 *ᵥ aC) = 8 / 7 := by decide +kernel
private theorem gram_b2a : b2C ⬝ᵥ (block middleGram 0 0 *ᵥ aC) = 0 := by decide +kernel
private theorem gram_ba2 : bC ⬝ᵥ (block middleGram 0 0 *ᵥ a2C) = 0 := by decide +kernel
private theorem gram_b2a2 : b2C ⬝ᵥ (block middleGram 0 0 *ᵥ a2C) = 0 := by decide +kernel
private theorem gram_b2b : b2C ⬝ᵥ (block middleGram 0 0 *ᵥ bC) = 0 := by decide +kernel
private theorem gram_ap : aC ⬝ᵥ (block middleGram 0 0 *ᵥ middleProjection) = -1 / 42 := by
  decide +kernel
private theorem gram_bp : bC ⬝ᵥ (block middleGram 0 0 *ᵥ middleProjection) = 13 / 42 := by
  decide +kernel
private theorem load_a : middleLoad ⬝ᵥ aC = -1 / 42 := by decide +kernel
private theorem load_a2 : middleLoad ⬝ᵥ a2C = 0 := by decide +kernel
private theorem load_b : middleLoad ⬝ᵥ bC = 13 / 42 := by decide +kernel
private theorem load_b2 : middleLoad ⬝ᵥ b2C = 0 := by decide +kernel
private theorem gram_pp :
    middleProjection ⬝ᵥ (block middleGram 0 0 *ᵥ middleProjection) = 187 / 4788 := by
  decide +kernel
private theorem gram_pa : middleProjection ⬝ᵥ (block middleGram 0 0 *ᵥ aC) = -1 / 42 := by
  decide +kernel
private theorem gram_pa2 : middleProjection ⬝ᵥ (block middleGram 0 0 *ᵥ a2C) = 0 := by
  decide +kernel
private theorem gram_pb : middleProjection ⬝ᵥ (block middleGram 0 0 *ᵥ bC) = 13 / 42 := by
  decide +kernel
private theorem gram_pb2 : middleProjection ⬝ᵥ (block middleGram 0 0 *ᵥ b2C) = 0 := by
  decide +kernel

variable {b : Fin 4 → Fin 5 → H} {g : H}

theorem inner_comb (tables : Tables middleGram middleLoad b g) (c d : Fin 5 → ℚ) :
    ⟪comb b 0 c, comb b 0 d⟫_ℝ = ((c ⬝ᵥ (block middleGram 0 0 *ᵥ d) : ℚ) : ℝ) :=
  inner_sums (tables.gram 0) c d

theorem read_comb (tables : Tables middleGram middleLoad b g) (c : Fin 5 → ℚ) :
    ⟪g, comb b 0 c⟫_ℝ = ((middleLoad ⬝ᵥ c : ℚ) : ℝ) := by
  simp only [comb, inner_sum, real_inner_smul_right, tables.read, dotProduct, Rat.cast_sum,
    Rat.cast_mul]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- The Gram values among `aV`, `a2V`, `bV`, `b2V`, the read, and `ĝ`. -/
structure Facts (b : Fin 4 → Fin 5 → H) (g : H) : Prop where
  aa : ⟪aV b, aV b⟫_ℝ = 22 / 7
  aa2 : ⟪aV b, a2V b⟫_ℝ = 0
  a2a : ⟪a2V b, aV b⟫_ℝ = 0
  ab : ⟪aV b, bV b⟫_ℝ = 8 / 7
  ba : ⟪bV b, aV b⟫_ℝ = 8 / 7
  ab2 : ⟪aV b, b2V b⟫_ℝ = 0
  b2a : ⟪b2V b, aV b⟫_ℝ = 0
  a2a2 : ⟪a2V b, a2V b⟫_ℝ = 76 / 99
  a2b : ⟪a2V b, bV b⟫_ℝ = 0
  ba2 : ⟪bV b, a2V b⟫_ℝ = 0
  a2b2 : ⟪a2V b, b2V b⟫_ℝ = 0
  b2a2 : ⟪b2V b, a2V b⟫_ℝ = 0
  bb : ⟪bV b, bV b⟫_ℝ = 22 / 7
  bb2 : ⟪bV b, b2V b⟫_ℝ = 0
  b2b : ⟪b2V b, bV b⟫_ℝ = 0
  b2b2 : ⟪b2V b, b2V b⟫_ℝ = 76 / 99
  ga : ⟪g, aV b⟫_ℝ = -1 / 42
  ga2 : ⟪g, a2V b⟫_ℝ = 0
  gb : ⟪g, bV b⟫_ℝ = 13 / 42
  gb2 : ⟪g, b2V b⟫_ℝ = 0
  pp : ⟪comb b 0 middleProjection, comb b 0 middleProjection⟫_ℝ = 187 / 4788
  pa : ⟪comb b 0 middleProjection, aV b⟫_ℝ = -1 / 42
  pa2 : ⟪comb b 0 middleProjection, a2V b⟫_ℝ = 0
  pb : ⟪comb b 0 middleProjection, bV b⟫_ℝ = 13 / 42
  pb2 : ⟪comb b 0 middleProjection, b2V b⟫_ℝ = 0
  ap : ⟪aV b, comb b 0 middleProjection⟫_ℝ = -1 / 42
  bp : ⟪bV b, comb b 0 middleProjection⟫_ℝ = 13 / 42

theorem facts (tables : Tables middleGram middleLoad b g) : Facts b g := by
  have i := inner_comb tables
  have r := read_comb tables
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [aV, a2V, bV, b2V, i, r, gram_aa, gram_aa2, gram_ab, gram_ab2, gram_a2a2, gram_a2b,
      gram_a2b2, gram_bb, gram_bb2, gram_b2b2, gram_a2a, gram_ba, gram_b2a, gram_ba2, gram_b2a2,
      gram_b2b, gram_ap, gram_bp, load_a, load_a2, load_b, load_b2, gram_pp, gram_pa, gram_pa2,
      gram_pb, gram_pb2] <;>
    norm_num

/-- `ĝ`, the projection of the read onto `V`, is `comb b 0 middleProjection`. -/
theorem read_projection (tables : Tables middleGram middleLoad b g) :
    (Submodule.span ℝ (Set.range (b 0))).starProjection g = comb b 0 middleProjection :=
  projection_eq tables middle_projection

/-- `‖ĝ‖ ^ 2 = 187 / 4788`. -/
theorem center_eta_sq (tables : Tables middleGram middleLoad b g) :
    ‖(Submodule.span ℝ (Set.range (b 0))).starProjection g‖ ^ 2 = 187 / 4788 := by
  rw [read_projection tables, ← real_inner_self_eq_norm_sq, (facts tables).pp]

/-- On `V` the read may be replaced by `ĝ`. -/
theorem read_eq_on_V (tables : Tables middleGram middleLoad b g) {v : H}
    (hv : v ∈ Submodule.span ℝ (Set.range (b 0))) :
    ⟪g, v⟫_ℝ = ⟪comb b 0 middleProjection, v⟫_ℝ := by
  have h := (Submodule.span ℝ (Set.range (b 0))).starProjection_inner_eq_zero g v hv
  rw [inner_sub_left, sub_eq_zero, read_projection tables] at h
  exact h

end Data

section Letters

variable {b : Fin 4 → Fin 5 → H} {g : H}

theorem centerY_apply (F : Facts b g) (v : H) :
    centerY b v = (⟪v, aV b⟫_ℝ / (22 / 7)) • aV b + (⟪v, a2V b⟫_ℝ / (76 / 99)) • a2V b := by
  rw [centerY, ofSubmodule_apply, pair_starProjection _ _ _ F.aa2 (by rw [F.aa]; norm_num)
    (by rw [F.a2a2]; norm_num), F.aa, F.a2a2]

theorem centerY'_apply (F : Facts b g) (v : H) :
    centerY' b v = (⟪v, bV b⟫_ℝ / (22 / 7)) • bV b + (⟪v, b2V b⟫_ℝ / (76 / 99)) • b2V b := by
  rw [centerY', ofSubmodule_apply, pair_starProjection _ _ _ F.bb2 (by rw [F.bb]; norm_num)
    (by rw [F.b2b2]; norm_num), F.bb, F.b2b2]

theorem centerY'_pair (F : Facts b g) (α β : ℝ) :
    centerY' b (α • aV b + β • a2V b) = (4 / 11 * α) • bV b := by
  rw [centerY'_apply F]
  simp only [inner_add_left, real_inner_smul_left, F.ab, F.a2b, F.ab2, F.a2b2]
  rw [show α * 0 + β * 0 = (0 : ℝ) by ring, zero_div, zero_smul, add_zero]
  congr 1
  ring

theorem centerY_pair (F : Facts b g) (α β : ℝ) :
    centerY b (α • bV b + β • b2V b) = (4 / 11 * α) • aV b := by
  rw [centerY_apply F]
  simp only [inner_add_left, real_inner_smul_left, F.ba, F.b2a, F.ba2, F.b2a2]
  rw [show α * 0 + β * 0 = (0 : ℝ) by ring, zero_div, zero_smul, add_zero]
  congr 1
  ring

theorem centerY'_line (F : Facts b g) (ζ : ℝ) : centerY' b (ζ • aV b) = (4 / 11 * ζ) • bV b := by
  simpa using centerY'_pair F ζ 0

theorem centerY_line (F : Facts b g) (ξ : ℝ) : centerY b (ξ • bV b) = (4 / 11 * ξ) • aV b := by
  simpa using centerY_pair F ξ 0

theorem centerY_mem (b : Fin 4 → Fin 5 → H) (v : H) :
    centerY b v ∈ Submodule.span ℝ (Set.range (b 0)) := by
  have h : Submodule.span ℝ {aV b, a2V b} ≤ Submodule.span ℝ (Set.range (b 0)) :=
    Submodule.span_le.mpr (by
      rintro _ (rfl | rfl)
      · exact comb_mem b aC
      · exact comb_mem b a2C)
  exact h (Submodule.starProjection_apply_mem _ v)

theorem centerY'_mem (b : Fin 4 → Fin 5 → H) (v : H) :
    centerY' b v ∈ Submodule.span ℝ (Set.range (b 0)) := by
  have h : Submodule.span ℝ {bV b, b2V b} ≤ Submodule.span ℝ (Set.range (b 0)) :=
    Submodule.span_le.mpr (by
      rintro _ (rfl | rfl)
      · exact comb_mem b bC
      · exact comb_mem b b2C)
  exact h (Submodule.starProjection_apply_mem _ v)

theorem centerY_read (F : Facts b g) :
    centerY b (comb b 0 middleProjection) = (-1 / 132 : ℝ) • aV b := by
  rw [centerY_apply F, F.pa, F.pa2, zero_div, zero_smul, add_zero]
  norm_num

theorem centerY'_read (F : Facts b g) :
    centerY' b (comb b 0 middleProjection) = (13 / 132 : ℝ) • bV b := by
  rw [centerY'_apply F, F.pb, F.pb2, zero_div, zero_smul, add_zero]
  norm_num

end Letters

section Certificate

variable {b : Fin 4 → Fin 5 → H} {g : H}

/-- `m11 z ^ 2 + 2 m12 z l + m22 l ^ 2`. -/
def quad (m11 m12 m22 z l : ℝ) : ℝ := m11 * z ^ 2 + 2 * m12 * z * l + m22 * l ^ 2

theorem quad_nonneg {m11 m12 m22 : ℝ} (h1 : 0 < m11) (h2 : m12 ^ 2 ≤ m11 * m22) (z l : ℝ) :
    0 ≤ quad m11 m12 m22 z l := by
  have key : 0 ≤ m11 * quad m11 m12 m22 z l := by
    unfold quad
    nlinarith [sq_nonneg (m11 * z + m12 * l), sq_nonneg l]
  by_contra hneg
  have := mul_neg_of_pos_of_neg h1 (not_le.mp hneg)
  linarith

/-- The nodes of the certificate. -/
inductive Node
  | start
  | y1
  | z1
  | z2
  | z3
  | lineA
  | lineB

/-- The letters: `true` is `centerY b`, `false` is `centerY' b`. -/
noncomputable def letter (b : Fin 4 → Fin 5 → H) : Bool → Projection H
  | true => centerY b
  | false => centerY' b

/-- The edges of the certificate. -/
def edge : Node → Bool → Node → Prop
  | .start, true, .y1 => True
  | .start, false, .z1 => True
  | .y1, false, .lineB => True
  | .z1, true, .z2 => True
  | .z2, false, .z3 => True
  | .z3, true, .lineA => True
  | .lineA, false, .lineB => True
  | .lineB, true, .lineA => True
  | _, _, _ => False

/-- The reachable states of each node. -/
def reach (b : Fin 4 → Fin 5 → H) : Node → H → Prop
  | .start, x => x ∈ Submodule.span ℝ (Set.range (b 0))
  | .y1, x => ∃ α β : ℝ, x = α • aV b + β • a2V b
  | .z1, x => ∃ α β : ℝ, x = α • bV b + β • b2V b
  | .z2, x => ∃ ζ : ℝ, x = ζ • aV b
  | .z3, x => ∃ ξ : ℝ, x = ξ • bV b
  | .lineA, x => ∃ ζ : ℝ, x = ζ • aV b
  | .lineB, x => ∃ ξ : ℝ, x = ξ • bV b

/-- The coordinate along `aV b`. -/
noncomputable def coordA (b : Fin 4 → Fin 5 → H) (x : H) : ℝ := 7 / 22 * ⟪x, aV b⟫_ℝ
/-- The coordinate along `bV b`. -/
noncomputable def coordB (b : Fin 4 → Fin 5 → H) (x : H) : ℝ := 7 / 22 * ⟪x, bV b⟫_ℝ

/-- The storages of the certificate. -/
noncomputable def storage (b : Fin 4 → Fin 5 → H) : Node → H → ℝ → ℝ
  | .start, _, l => 191 / 4180 * l ^ 2
  | .y1, _, l => 3 / 440 * l ^ 2
  | .z1, _, l => 49 / 1320 * l ^ 2
  | .z2, x, l => quad (165 / 8) (-7 / 8) (49 / 1320) (coordA b x) l
  | .z3, x, l => quad (22605 / 128) (-65 / 32) (49 / 1320) (coordB b x) l
  | .lineA, x, l => quad (22 / 7) (-1 / 42) (13 / 2310) (coordA b x) l
  | .lineB, x, l => quad (715 / 42) (13 / 42) (13 / 2310) (coordB b x) l

theorem coordA_smul (F : Facts b g) (ζ : ℝ) : coordA b (ζ • aV b) = ζ := by
  rw [coordA, real_inner_smul_left, F.aa]
  ring

theorem coordB_smul (F : Facts b g) (ξ : ℝ) : coordB b (ξ • bV b) = ξ := by
  rw [coordB, real_inner_smul_left, F.bb]
  ring

private theorem norm_sq_three (u v w : H) (α β γ : ℝ) :
    ‖α • u + β • v - γ • w‖ ^ 2 = α ^ 2 * ⟪u, u⟫_ℝ + β ^ 2 * ⟪v, v⟫_ℝ + γ ^ 2 * ⟪w, w⟫_ℝ +
      2 * α * β * ⟪u, v⟫_ℝ - 2 * α * γ * ⟪u, w⟫_ℝ - 2 * β * γ * ⟪v, w⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm v u, real_inner_comm w u, real_inner_comm w v]
  ring

private theorem norm_sq_two (u w : H) (α γ : ℝ) :
    ‖α • u - γ • w‖ ^ 2 = α ^ 2 * ⟪u, u⟫_ℝ + γ ^ 2 * ⟪w, w⟫_ℝ - 2 * α * γ * ⟪u, w⟫_ℝ := by
  simpa using norm_sq_three u u w α 0 γ

/-- For every projection `P`, `0 ≤ ‖x - P x‖ ^ 2 - 2 l ⟪e, x - P x⟫ + l ^ 2 ‖e - P e‖ ^ 2`. -/
private theorem start_aux (P : Projection H) (x e : H) (l : ℝ) :
    0 ≤ ‖x - P x‖ ^ 2 - 2 * l * ⟪e, x - P x⟫_ℝ + l ^ 2 * ‖e - P e‖ ^ 2 := by
  have orth : ⟪x - P x, P e⟫_ℝ = 0 := by
    rw [inner_sub_left, P.symmetric x (P e), P.idempotent, sub_self]
  have expand : ‖(x - P x) - l • (e - P e)‖ ^ 2 =
      ‖x - P x‖ ^ 2 - 2 * l * ⟪e, x - P x⟫_ℝ + l ^ 2 * ‖e - P e‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      inner_sub_right, orth, sub_zero, real_inner_comm]
    ring
  rw [← expand]
  exact sq_nonneg _

private theorem step_start_y1 (tables : Tables middleGram middleLoad b g) (x : H)
    (hx : x ∈ Submodule.span ℝ (Set.range (b 0))) (l : ℝ) :
    storage b .y1 (centerY b x) l - storage b .start x l ≤
      ‖x - centerY b x‖ ^ 2 - 2 * l * ⟪g, x - centerY b x⟫_ℝ := by
  have F := facts tables
  have aux := start_aux (centerY b) x (comb b 0 middleProjection) l
  have e1 : ⟪g, x - centerY b x⟫_ℝ = ⟪comb b 0 middleProjection, x - centerY b x⟫_ℝ :=
    read_eq_on_V tables (Submodule.sub_mem _ hx (centerY_mem b x))
  have hp := centerY_read F
  have e2 : ‖comb b 0 middleProjection - centerY b (comb b 0 middleProjection)‖ ^ 2 =
      65 / 1672 := by
    rw [hp, sub_eq_add_neg, ← neg_smul, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, F.pp,
      F.pa, F.aa, F.ap]
    norm_num
  simp only [storage]
  rw [e1]
  rw [e2] at aux
  linarith

private theorem step_start_z1 (tables : Tables middleGram middleLoad b g) (x : H)
    (hx : x ∈ Submodule.span ℝ (Set.range (b 0))) (l : ℝ) :
    storage b .z1 (centerY' b x) l - storage b .start x l ≤
      ‖x - centerY' b x‖ ^ 2 - 2 * l * ⟪g, x - centerY' b x⟫_ℝ := by
  have F := facts tables
  have aux := start_aux (centerY' b) x (comb b 0 middleProjection) l
  have e1 : ⟪g, x - centerY' b x⟫_ℝ = ⟪comb b 0 middleProjection, x - centerY' b x⟫_ℝ :=
    read_eq_on_V tables (Submodule.sub_mem _ hx (centerY'_mem b x))
  have hp := centerY'_read F
  have e2 : ‖comb b 0 middleProjection - centerY' b (comb b 0 middleProjection)‖ ^ 2 =
      43 / 5016 := by
    rw [hp, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, F.pp,
      F.pb, F.bb, F.bp]
    norm_num
  simp only [storage]
  rw [e1]
  rw [e2] at aux
  linarith

private theorem step_y1 (F : Facts b g) (α β l : ℝ) :
    storage b .lineB (centerY' b (α • aV b + β • a2V b)) l -
        storage b .y1 (α • aV b + β • a2V b) l ≤
      ‖α • aV b + β • a2V b - centerY' b (α • aV b + β • a2V b)‖ ^ 2 -
        2 * l * ⟪g, α • aV b + β • a2V b - centerY' b (α • aV b + β • a2V b)⟫_ℝ := by
  rw [centerY'_pair F]
  simp only [storage, coordB_smul F, quad]
  rw [norm_sq_three]
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right, F.aa, F.a2a2, F.bb, F.aa2,
    F.ab, F.a2b, F.ga, F.ga2, F.gb]
  nlinarith [sq_nonneg (20 * α + l), sq_nonneg β]

private theorem step_z1 (F : Facts b g) (α β l : ℝ) :
    storage b .z2 (centerY b (α • bV b + β • b2V b)) l -
        storage b .z1 (α • bV b + β • b2V b) l ≤
      ‖α • bV b + β • b2V b - centerY b (α • bV b + β • b2V b)‖ ^ 2 -
        2 * l * ⟪g, α • bV b + β • b2V b - centerY b (α • bV b + β • b2V b)⟫_ℝ := by
  rw [centerY_pair F]
  simp only [storage, coordA_smul F, quad]
  rw [norm_sq_three]
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right, F.aa, F.b2b2, F.bb, F.bb2,
    F.ba, F.b2a, F.ga, F.gb2, F.gb]
  nlinarith [sq_nonneg β]

/-- The supply of the step from `ζ • aV b` under `centerY' b`. -/
theorem supply_line_a (F : Facts b g) (ζ l : ℝ) :
    ‖ζ • aV b - centerY' b (ζ • aV b)‖ ^ 2 - 2 * l * ⟪g, ζ • aV b - centerY' b (ζ • aV b)⟫_ℝ =
      30 / 11 * ζ ^ 2 + 2 * (3 / 22) * ζ * l := by
  rw [centerY'_line F, norm_sq_two]
  simp only [inner_sub_right, real_inner_smul_right, F.aa, F.bb, F.ab, F.ga, F.gb]
  ring

/-- The supply of the step from `ξ • bV b` under `centerY b`. -/
theorem supply_line_b (F : Facts b g) (ξ l : ℝ) :
    ‖ξ • bV b - centerY b (ξ • bV b)‖ ^ 2 - 2 * l * ⟪g, ξ • bV b - centerY b (ξ • bV b)⟫_ℝ =
      30 / 11 * ξ ^ 2 - 2 * (7 / 22) * ξ * l := by
  rw [centerY_line F, norm_sq_two]
  simp only [inner_sub_right, real_inner_smul_right, F.aa, F.bb, F.ba, F.ga, F.gb]
  ring

private theorem step_line_a (F : Facts b g) (m11 m12 m22 n11 n12 n22 ζ l : ℝ)
    (slack : ∀ z l : ℝ, quad n11 n12 n22 (4 / 11 * z) l - quad m11 m12 m22 z l ≤
      30 / 11 * z ^ 2 + 2 * (3 / 22) * z * l) :
    quad n11 n12 n22 (coordB b (centerY' b (ζ • aV b))) l -
        quad m11 m12 m22 (coordA b (ζ • aV b)) l ≤
      ‖ζ • aV b - centerY' b (ζ • aV b)‖ ^ 2 - 2 * l * ⟪g, ζ • aV b - centerY' b (ζ • aV b)⟫_ℝ := by
  rw [supply_line_a F, centerY'_line F, coordB_smul F, coordA_smul F]
  exact slack ζ l

private theorem step_line_b (F : Facts b g) (m11 m12 m22 n11 n12 n22 ξ l : ℝ)
    (slack : ∀ z l : ℝ, quad n11 n12 n22 (4 / 11 * z) l - quad m11 m12 m22 z l ≤
      30 / 11 * z ^ 2 - 2 * (7 / 22) * z * l) :
    quad n11 n12 n22 (coordA b (centerY b (ξ • bV b))) l -
        quad m11 m12 m22 (coordB b (ξ • bV b)) l ≤
      ‖ξ • bV b - centerY b (ξ • bV b)‖ ^ 2 - 2 * l * ⟪g, ξ • bV b - centerY b (ξ • bV b)⟫_ℝ := by
  rw [supply_line_b F, centerY_line F, coordA_smul F, coordB_smul F]
  exact slack ξ l

private theorem slack_z2 (z l : ℝ) :
    quad (22605 / 128) (-65 / 32) (49 / 1320) (4 / 11 * z) l -
        quad (165 / 8) (-7 / 8) (49 / 1320) z l ≤ 30 / 11 * z ^ 2 + 2 * (3 / 22) * z * l := by
  unfold quad
  nlinarith

private theorem slack_z3 (z l : ℝ) :
    quad (22 / 7) (-1 / 42) (13 / 2310) (4 / 11 * z) l -
        quad (22605 / 128) (-65 / 32) (49 / 1320) z l ≤ 30 / 11 * z ^ 2 - 2 * (7 / 22) * z * l := by
  unfold quad
  nlinarith [sq_nonneg (1763369 / 9856 * z - 1573 / 672 * l), sq_nonneg l]

private theorem slack_a (z l : ℝ) :
    quad (715 / 42) (13 / 42) (13 / 2310) (4 / 11 * z) l -
        quad (22 / 7) (-1 / 42) (13 / 2310) z l ≤ 30 / 11 * z ^ 2 + 2 * (3 / 22) * z * l := by
  unfold quad
  nlinarith [sq_nonneg z]

private theorem slack_b (z l : ℝ) :
    quad (22 / 7) (-1 / 42) (13 / 2310) (4 / 11 * z) l -
        quad (715 / 42) (13 / 42) (13 / 2310) z l ≤ 30 / 11 * z ^ 2 - 2 * (7 / 22) * z * l := by
  unfold quad
  nlinarith [sq_nonneg z]

theorem reach_step (F : Facts b g) (n : Node) (l : Bool) (n' : Node) (x : H)
    (he : edge n l n') (hx : reach b n x) : reach b n' (letter b l x) := by
  cases n <;> cases l <;> cases n' <;> first | exact False.elim he | skip
  all_goals simp only [reach, letter] at hx ⊢
  · exact ⟨_, _, centerY'_apply F x⟩
  · exact ⟨_, _, centerY_apply F x⟩
  · obtain ⟨α, β, rfl⟩ := hx
    exact ⟨_, centerY'_pair F α β⟩
  · obtain ⟨α, β, rfl⟩ := hx
    exact ⟨_, centerY_pair F α β⟩
  · obtain ⟨ζ, rfl⟩ := hx
    exact ⟨_, centerY'_line F ζ⟩
  · obtain ⟨ξ, rfl⟩ := hx
    exact ⟨_, centerY_line F ξ⟩
  · obtain ⟨ζ, rfl⟩ := hx
    exact ⟨_, centerY'_line F ζ⟩
  · obtain ⟨ξ, rfl⟩ := hx
    exact ⟨_, centerY_line F ξ⟩

theorem step_all (tables : Tables middleGram middleLoad b g) (n : Node) (l : Bool) (n' : Node)
    (x : H) (lam : ℝ) (he : edge n l n') (hx : reach b n x) :
    storage b n' (letter b l x) lam - storage b n x lam ≤
      ‖x - letter b l x‖ ^ 2 - 2 * lam * ⟪g, x - letter b l x⟫_ℝ := by
  have F := facts tables
  cases n <;> cases l <;> cases n' <;> first | exact False.elim he | skip
  · exact step_start_z1 tables x hx lam
  · exact step_start_y1 tables x hx lam
  · obtain ⟨α, β, rfl⟩ := hx
    exact step_y1 F α β lam
  · obtain ⟨α, β, rfl⟩ := hx
    exact step_z1 F α β lam
  · obtain ⟨ζ, rfl⟩ := hx
    exact step_line_a F (165 / 8) (-7 / 8) (49 / 1320) (22605 / 128) (-65 / 32) (49 / 1320) ζ
      lam slack_z2
  · obtain ⟨ξ, rfl⟩ := hx
    exact step_line_b F (22605 / 128) (-65 / 32) (49 / 1320) (22 / 7) (-1 / 42) (13 / 2310) ξ
      lam slack_z3
  · obtain ⟨ζ, rfl⟩ := hx
    exact step_line_a F (22 / 7) (-1 / 42) (13 / 2310) (715 / 42) (13 / 42) (13 / 2310) ζ lam
      slack_a
  · obtain ⟨ξ, rfl⟩ := hx
    exact step_line_b F (715 / 42) (13 / 42) (13 / 2310) (22 / 7) (-1 / 42) (13 / 2310) ξ lam
      slack_b

theorem storage_nonneg (n : Node) (x : H) (lam : ℝ) : 0 ≤ storage b n x lam := by
  cases n <;> simp only [storage]
  · positivity
  · positivity
  · positivity
  · exact quad_nonneg (by norm_num) (by norm_num) _ _
  · exact quad_nonneg (by norm_num) (by norm_num) _ _
  · exact quad_nonneg (by norm_num) (by norm_num) _ _
  · exact quad_nonneg (by norm_num) (by norm_num) _ _

/-- The storage certificate for the letters `centerY b`, `centerY' b`, the read `g` and the
constant `191 / 4180 = 12033 / 10285 * 187 / 4788`. -/
noncomputable def centerCertificate (tables : Tables middleGram middleLoad b g) :
    StorageCertificate Node Bool (letter b) g (191 / 4180) where
  edge := edge
  start := .start
  accept := fun _ => True
  reach := reach b
  storage := storage b
  reach_edge := fun n l n' x he hx => reach_step (facts tables) n l n' x he hx
  step := fun n l n' x lam he hx => step_all tables n l n' x lam he hx
  start_le := fun _ _ _ => le_rfl
  accept_nonneg := fun n x lam _ _ => storage_nonneg n x lam

/-- The alternation of `n` Boolean letters starting with `c`. -/
def boolAlt : Bool → ℕ → List Bool
  | _, 0 => []
  | c, n + 1 => c :: boolAlt (!c) n

theorem alternation_letter (c : Bool) (n : ℕ) :
    alternation (letter b c) (letter b (!c)) n = (boolAlt c n).map (letter b) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [alternation_succ, boolAlt, List.map_cons, ← ih (!c), Bool.not_not]

private theorem cycle_accepts : ∀ n : ℕ,
    Accepts edge (fun _ => True) Node.lineA (boolAlt false n) ∧
      Accepts edge (fun _ => True) Node.lineB (boolAlt true n)
  | 0 => ⟨trivial, trivial⟩
  | n + 1 =>
    ⟨⟨Node.lineB, trivial, (cycle_accepts n).2⟩, ⟨Node.lineA, trivial, (cycle_accepts n).1⟩⟩

private theorem z3_accepts : ∀ n : ℕ, Accepts edge (fun _ => True) Node.z3 (boolAlt true n)
  | 0 => trivial
  | n + 1 => ⟨Node.lineA, trivial, (cycle_accepts n).1⟩

private theorem z2_accepts : ∀ n : ℕ, Accepts edge (fun _ => True) Node.z2 (boolAlt false n)
  | 0 => trivial
  | n + 1 => ⟨Node.z3, trivial, z3_accepts n⟩

private theorem z1_accepts : ∀ n : ℕ, Accepts edge (fun _ => True) Node.z1 (boolAlt true n)
  | 0 => trivial
  | n + 1 => ⟨Node.z2, trivial, z2_accepts n⟩

private theorem y1_accepts : ∀ n : ℕ, Accepts edge (fun _ => True) Node.y1 (boolAlt false n)
  | 0 => trivial
  | n + 1 => ⟨Node.lineB, trivial, (cycle_accepts n).2⟩

theorem start_accepts : ∀ (c : Bool) (n : ℕ), Accepts edge (fun _ => True) Node.start (boolAlt c n)
  | _, 0 => trivial
  | true, n + 1 => ⟨Node.y1, trivial, y1_accepts n⟩
  | false, n + 1 => ⟨Node.z1, trivial, z1_accepts n⟩

end Certificate

section Gain

variable {b : Fin 4 → Fin 5 → H} {g : H}

theorem centerV_fix {x : H} (hx : x ∈ Submodule.span ℝ (Set.range (b 0))) : centerV b x = x :=
  Submodule.starProjection_eq_self_iff.mpr hx

/-- Removing the letters `centerV b` does not change the word map on `V`. -/
theorem reduce_letters (w : List (Projection H))
    (members : ∀ r ∈ w, r = centerV b ∨ r = centerY b ∨ r = centerY' b) :
    ∃ w' : List (Projection H), (∀ r ∈ w', r = centerY b ∨ r = centerY' b) ∧
      ∀ x ∈ Submodule.span ℝ (Set.range (b 0)), wordMap w' x = wordMap w x := by
  induction w with
  | nil => exact ⟨[], fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl⟩
  | cons r w ih =>
    obtain ⟨w', hw', h⟩ := ih fun s hs => members s (List.mem_cons_of_mem _ hs)
    rcases members r (List.mem_cons_self ..) with hV | hY | hY'
    · refine ⟨w', hw', fun x hx => ?_⟩
      rw [wordMap_cons, hV, centerV_fix hx, h x hx]
    · refine ⟨centerY b :: w', fun s hs => ?_, fun x hx => ?_⟩
      · rcases List.mem_cons.mp hs with rfl | hs
        · exact Or.inl rfl
        · exact hw' s hs
      · rw [wordMap_cons, wordMap_cons, hY, h _ (centerY_mem b x)]
    · refine ⟨centerY' b :: w', fun s hs => ?_, fun x hx => ?_⟩
      · rcases List.mem_cons.mp hs with rfl | hs
        · exact Or.inr rfl
        · exact hw' s hs
      · rw [wordMap_cons, wordMap_cons, hY', h _ (centerY'_mem b x)]

/-- Every word over `centerV b`, `centerY b` and `centerY' b` and every input in `V` satisfy
`⟪g, W x - x⟫_ℝ ^ 2 ≤ 12033 / 10285 * ‖ĝ‖ ^ 2 * (2 * loss w x)`. -/
theorem center_read_sq_le (tables : Tables middleGram middleLoad b g) (w : List (Projection H))
    (members : ∀ r ∈ w, r = centerV b ∨ r = centerY b ∨ r = centerY' b) (x : H)
    (hx : x ∈ Submodule.span ℝ (Set.range (b 0))) :
    ⟪g, wordMap w x - x⟫_ℝ ^ 2 ≤
      12033 / 10285 * ‖(Submodule.span ℝ (Set.range (b 0))).starProjection g‖ ^ 2 *
        (2 * loss w x) := by
  obtain ⟨w', hw', hmap⟩ := reduce_letters w members
  have e1 : wordMap w x = wordMap w' x := (hmap x hx).symm
  have e2 : loss w x = loss w' x := by
    have h1 := word_loss w x
    have h2 := word_loss w' x
    rw [e1] at h1
    linarith
  obtain ⟨n, u, hu, hnf⟩ := alternation_normal_form (centerY b) (centerY' b) w' fun r hr => by
    rcases hw' r hr with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  rw [e1, e2, (hnf x).1, (hnf x).2, center_eta_sq tables]
  have key : ∀ c : Bool, ⟪g, wordMap ((boolAlt c n).map (letter b)) x - x⟫_ℝ ^ 2 ≤
      191 / 4180 * (2 * loss ((boolAlt c n).map (letter b)) x) := fun c =>
    (centerCertificate tables).read_sq_le (boolAlt c n) x hx (start_accepts c n)
  have hc : (12033 / 10285 * (187 / 4788) : ℝ) = 191 / 4180 := by norm_num
  rw [hc]
  rcases hu with rfl | rfl
  · rw [show alternation (centerY b) (centerY' b) n = (boolAlt true n).map (letter b) from
      alternation_letter true n]
    exact key true
  · rw [show alternation (centerY' b) (centerY b) n = (boolAlt false n).map (letter b) from
      alternation_letter false n]
    exact key false

end Gain

section Sharp

/-- The input of the first sharp witness. -/
def sharpY : Fin 5 → ℚ := ![1832, 1503, 1119, 587, 2035]
/-- The input of the second sharp witness. -/
def sharpZ : Fin 5 → ℚ := ![4872, 2491, -173, 55, 2263]

private theorem sharpY_a : sharpY ⬝ᵥ (block middleGram 0 0 *ᵥ aC) = 13794 / 7 := by
  decide +kernel
private theorem sharpY_a2 : sharpY ⬝ᵥ (block middleGram 0 0 *ᵥ a2C) = 0 := by decide +kernel
private theorem sharpY_self : sharpY ⬝ᵥ (block middleGram 0 0 *ᵥ sharpY) = 51441588 / 7 := by
  decide +kernel
private theorem sharpY_load : middleLoad ⬝ᵥ sharpY = -3517 / 7 := by decide +kernel
private theorem sharpZ_b : sharpZ ⬝ᵥ (block middleGram 0 0 *ᵥ bC) = -4598 := by decide +kernel
private theorem sharpZ_b2 : sharpZ ⬝ᵥ (block middleGram 0 0 *ᵥ b2C) = 0 := by decide +kernel
private theorem sharpZ_self : sharpZ ⬝ᵥ (block middleGram 0 0 *ᵥ sharpZ) = 8074924 := by
  decide +kernel
private theorem sharpZ_load : middleLoad ⬝ᵥ sharpZ = -1681 / 3 := by decide +kernel

variable {b : Fin 4 → Fin 5 → H} {g : H}

/-- The two-letter words attain the bound of `center_read_sq_le`: for
`x = comb b 0 sharpY` and the word `[centerY b, centerY' b]`, and for `x = comb b 0 sharpZ` and the
word `[centerY' b, centerY b]`, the read is `573` and `2 * loss w x = 7185420`, and
`573 ^ 2 = 12033 / 10285 * ‖ĝ‖ ^ 2 * 7185420`. -/
theorem center_sharp (tables : Tables middleGram middleLoad b g) :
    ⟪g, wordMap [centerY b, centerY' b] (comb b 0 sharpY) - comb b 0 sharpY⟫_ℝ = 573 ∧
      2 * loss [centerY b, centerY' b] (comb b 0 sharpY) = 7185420 ∧
      ⟪g, wordMap [centerY' b, centerY b] (comb b 0 sharpZ) - comb b 0 sharpZ⟫_ℝ = 573 ∧
      2 * loss [centerY' b, centerY b] (comb b 0 sharpZ) = 7185420 ∧
      (573 : ℝ) ^ 2 = 12033 / 10285 *
        ‖(Submodule.span ℝ (Set.range (b 0))).starProjection g‖ ^ 2 * 7185420 := by
  have F := facts tables
  have xa : ⟪comb b 0 sharpY, aV b⟫_ℝ = 13794 / 7 := by
    rw [aV, inner_comb tables, sharpY_a]
    norm_num
  have xa2 : ⟪comb b 0 sharpY, a2V b⟫_ℝ = 0 := by
    rw [a2V, inner_comb tables, sharpY_a2]
    norm_num
  have zb : ⟪comb b 0 sharpZ, bV b⟫_ℝ = -4598 := by
    rw [bV, inner_comb tables, sharpZ_b]
    norm_num
  have zb2 : ⟪comb b 0 sharpZ, b2V b⟫_ℝ = 0 := by
    rw [b2V, inner_comb tables, sharpZ_b2]
    norm_num
  have hW1 : wordMap [centerY b, centerY' b] (comb b 0 sharpY) = (228 : ℝ) • bV b := by
    simp only [wordMap_cons, wordMap_nil]
    rw [centerY_apply F, xa, xa2, centerY'_pair F]
    norm_num
  have hW2 : wordMap [centerY' b, centerY b] (comb b 0 sharpZ) = (-532 : ℝ) • aV b := by
    simp only [wordMap_cons, wordMap_nil]
    rw [centerY'_apply F, zb, zb2, centerY_pair F]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hW1, inner_sub_right, real_inner_smul_right, F.gb, read_comb tables, sharpY_load]
    norm_num
  · rw [word_loss, hW1, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      real_inner_smul_left, real_inner_smul_right, F.bb, inner_comb tables, sharpY_self]
    norm_num
  · rw [hW2, inner_sub_right, real_inner_smul_right, F.ga, read_comb tables, sharpZ_load]
    norm_num
  · rw [word_loss, hW2, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      real_inner_smul_left, real_inner_smul_right, F.aa, inner_comb tables, sharpZ_self]
    norm_num
  · rw [center_eta_sq tables]
    norm_num

end Sharp

section Powers

variable {b : Fin 4 → Fin 5 → H} {g : H}

theorem iterate_YY' (F : Facts b g) (j : ℕ) :
    (fun z => centerY' b (centerY b z))^[j + 1] (comb b 0 middleProjection) =
      ((16 / 121) ^ j * (-1 / 363) : ℝ) • bV b := by
  induction j with
  | zero =>
    simp only [zero_add, Function.iterate_one]
    rw [centerY_read F, centerY'_line F]
    norm_num
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, centerY_line F, centerY'_line F]
    congr 1
    ring

theorem iterate_Y'Y (F : Facts b g) (j : ℕ) :
    (fun z => centerY b (centerY' b z))^[j + 1] (comb b 0 middleProjection) =
      ((16 / 121) ^ j * (13 / 363) : ℝ) • aV b := by
  induction j with
  | zero =>
    simp only [zero_add, Function.iterate_one]
    rw [centerY'_read F, centerY_line F]
    norm_num
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, centerY'_line F, centerY_line F]
    congr 1
    ring

/-- For every `k ≥ 1`, both alternations of `2 k` letters violate the bound with constant one at
the input `ĝ`. -/
theorem center_even_refutes (tables : Tables middleGram middleLoad b g) (k : ℕ) (hk : 0 < k) :
    let gh := (Submodule.span ℝ (Set.range (b 0))).starProjection g
    (‖gh‖ * Real.sqrt (2 * loss (alternation (centerY b) (centerY' b) (2 * k)) gh) <
        |⟪g, wordMap (alternation (centerY b) (centerY' b) (2 * k)) gh - gh⟫_ℝ|) ∧
      ‖gh‖ * Real.sqrt (2 * loss (alternation (centerY' b) (centerY b) (2 * k)) gh) <
        |⟪g, wordMap (alternation (centerY' b) (centerY b) (2 * k)) gh - gh⟫_ℝ| := by
  intro gh
  have F := facts tables
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have pos : (0 : ℝ) < (16 / 121) ^ j := by positivity
  refine ⟨negative_return_refutes _ g _ ?_ ?_, negative_return_refutes _ g _ ?_ ?_⟩
  · rw [read_projection tables, alternation_even, iterate_YY' F j]
    exact Submodule.smul_mem _ _ (comb_mem b bC)
  · rw [read_projection tables, alternation_even, iterate_YY' F j, real_inner_smul_right, F.pb]
    nlinarith
  · rw [read_projection tables, alternation_even, iterate_Y'Y F j]
    exact Submodule.smul_mem _ _ (comb_mem b aC)
  · rw [read_projection tables, alternation_even, iterate_Y'Y F j, real_inner_smul_right, F.pa]
    nlinarith

private theorem odd_mem (m : ℕ) (x : H) :
    wordMap (alternation (centerY b) (centerY' b) (2 * m + 1)) x ∈
        Submodule.span ℝ (Set.range (b 0)) ∧
      wordMap (alternation (centerY' b) (centerY b) (2 * m + 1)) x ∈
        Submodule.span ℝ (Set.range (b 0)) := by
  rw [alternation_odd, alternation_odd]
  cases m with
  | zero => exact ⟨centerY_mem b x, centerY'_mem b x⟩
  | succ m =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨centerY_mem b _, centerY'_mem b _⟩

/-- Every alternation of odd length satisfies the bound with constant one on `V`. -/
theorem center_odd_one (tables : Tables middleGram middleLoad b g) (m : ℕ) (x : H)
    (hx : x ∈ Submodule.span ℝ (Set.range (b 0))) :
    let gh := (Submodule.span ℝ (Set.range (b 0))).starProjection g
    (|⟪g, wordMap (alternation (centerY b) (centerY' b) (2 * m + 1)) x - x⟫_ℝ| ≤
        ‖gh‖ * Real.sqrt (2 * loss (alternation (centerY b) (centerY' b) (2 * m + 1)) x)) ∧
      |⟪g, wordMap (alternation (centerY' b) (centerY b) (2 * m + 1)) x - x⟫_ℝ| ≤
        ‖gh‖ * Real.sqrt (2 * loss (alternation (centerY' b) (centerY b) (2 * m + 1)) x) := by
  intro gh
  obtain ⟨m1, m2⟩ := odd_mem (b := b) m x
  have e1 := read_eq_on_V tables (Submodule.sub_mem _ m1 hx)
  have e2 := read_eq_on_V tables (Submodule.sub_mem _ m2 hx)
  rw [← read_projection tables] at e1 e2
  rw [e1, e2]
  exact ⟨alternation_odd_read _ _ m gh x, alternation_odd_read _ _ m gh x⟩

end Powers

section Planes

/-- The generators of the first plane in the data. -/
def yC1 : Fin 5 → ℚ := ![-2, 0, 1, 0, 0]
/-- The generators of the first plane in the data. -/
def yC2 : Fin 5 → ℚ := ![0, -1, 0, 1, 0]
/-- The generators of the second plane in the data. -/
def zC1 : Fin 5 → ℚ := ![2, 1, 0, 0, 0]
/-- The generators of the second plane in the data. -/
def zC2 : Fin 5 → ℚ := ![0, 0, -1, 0, 1]
/-- Coordinates of `comb b 0 yC1` in the fields of center `3`. -/
def yM1 : Fin 5 → ℚ := ![-2, 0, 1 / 2, 0, 0]
/-- Coordinates of `comb b 0 yC2` in the fields of center `3`. -/
def yM2 : Fin 5 → ℚ := ![0, -3 / 2, 0, 1 / 2, 0]
/-- Coordinates of `comb b 0 zC1` in the fields of center `1`. -/
def zM1 : Fin 5 → ℚ := ![2, 1 / 2, 0, 0, 0]
/-- Coordinates of `comb b 0 zC2` in the fields of center `1`. -/
def zM2 : Fin 5 → ℚ := ![0, 0, -3 / 2, 0, 1 / 2]

private theorem resY1 : yC1 ⬝ᵥ (block middleGram 0 0 *ᵥ yC1) -
    2 * (yC1 ⬝ᵥ (block middleGram 0 3 *ᵥ yM1)) + yM1 ⬝ᵥ (block middleGram 3 3 *ᵥ yM1) = 0 := by
  decide +kernel
private theorem resY2 : yC2 ⬝ᵥ (block middleGram 0 0 *ᵥ yC2) -
    2 * (yC2 ⬝ᵥ (block middleGram 0 3 *ᵥ yM2)) + yM2 ⬝ᵥ (block middleGram 3 3 *ᵥ yM2) = 0 := by
  decide +kernel
private theorem resZ1 : zC1 ⬝ᵥ (block middleGram 0 0 *ᵥ zC1) -
    2 * (zM1 ⬝ᵥ (block middleGram 1 0 *ᵥ zC1)) + zM1 ⬝ᵥ (block middleGram 1 1 *ᵥ zM1) = 0 := by
  decide +kernel
private theorem resZ2 : zC2 ⬝ᵥ (block middleGram 0 0 *ᵥ zC2) -
    2 * (zM2 ⬝ᵥ (block middleGram 1 0 *ᵥ zC2)) + zM2 ⬝ᵥ (block middleGram 1 1 *ᵥ zM2) = 0 := by
  decide +kernel
private theorem aC_eq : aC = fun k => 2 * yC1 k + 1 * yC2 k := by decide +kernel
private theorem bC_eq : bC = fun k => -2 * zC1 k + -1 * zC2 k := by decide +kernel

variable {b : Fin 4 → Fin 5 → H} {g : H}

theorem comb_mem_center (b : Fin 4 → Fin 5 → H) (i : Fin 4) (c : Fin 5 → ℚ) :
    comb b i c ∈ Submodule.span ℝ (Set.range (b i)) :=
  Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

private theorem comb_lin (b : Fin 4 → Fin 5 → H) (r s : ℚ) (c d : Fin 5 → ℚ) :
    comb b 0 (fun k => r * c k + s * d k) = (r : ℝ) • comb b 0 c + (s : ℝ) • comb b 0 d := by
  simp only [comb, Finset.smul_sum, ← Finset.sum_add_distrib, Rat.cast_add, Rat.cast_mul,
    add_smul, smul_smul]

private theorem eq_of_gram {u v : H} (h : ⟪u, u⟫_ℝ - 2 * ⟪u, v⟫_ℝ + ⟪v, v⟫_ℝ = 0) : u = v := by
  have h2 : ‖u - v‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h2))

/-- The generators of the first plane lie in the span of the fields of center `3`. -/
theorem center_Y_fields (tables : Tables middleGram middleLoad b g) :
    comb b 0 yC1 = comb b 3 yM1 ∧ comb b 0 yC2 = comb b 3 yM2 := by
  have h03 : ∀ k l, ⟪b 0 k, b 3 l⟫_ℝ = block middleGram 0 3 k l := fun k l => by
    simpa using tables.cross 3 k l
  have i00 := inner_comb tables
  have i03 : ∀ c m : Fin 5 → ℚ, ⟪comb b 0 c, comb b 3 m⟫_ℝ =
      ((c ⬝ᵥ (block middleGram 0 3 *ᵥ m) : ℚ) : ℝ) := fun c m => inner_sums h03 c m
  have i33 : ∀ m m' : Fin 5 → ℚ, ⟪comb b 3 m, comb b 3 m'⟫_ℝ =
      ((m ⬝ᵥ (block middleGram 3 3 *ᵥ m') : ℚ) : ℝ) := fun m m' => inner_sums (tables.gram 3) m m'
  refine ⟨eq_of_gram ?_, eq_of_gram ?_⟩
  · rw [i00, i03, i33]
    exact_mod_cast resY1
  · rw [i00, i03, i33]
    exact_mod_cast resY2

/-- The generators of the second plane lie in the span of the fields of center `1`. -/
theorem center_Y'_fields (tables : Tables middleGram middleLoad b g) :
    comb b 0 zC1 = comb b 1 zM1 ∧ comb b 0 zC2 = comb b 1 zM2 := by
  have h10 : ∀ k l, ⟪b 1 k, b 0 l⟫_ℝ = block middleGram 1 0 k l := fun k l => by
    simpa using tables.cross 0 k l
  have i00 := inner_comb tables
  have i10 : ∀ m c : Fin 5 → ℚ, ⟪comb b 1 m, comb b 0 c⟫_ℝ =
      ((m ⬝ᵥ (block middleGram 1 0 *ᵥ c) : ℚ) : ℝ) := fun m c => inner_sums h10 m c
  have i11 : ∀ m m' : Fin 5 → ℚ, ⟪comb b 1 m, comb b 1 m'⟫_ℝ =
      ((m ⬝ᵥ (block middleGram 1 1 *ᵥ m') : ℚ) : ℝ) := fun m m' => inner_sums (tables.gram 1) m m'
  refine ⟨eq_of_gram ?_, eq_of_gram ?_⟩
  · rw [i00, real_inner_comm, i10, i11]
    exact_mod_cast resZ1
  · rw [i00, real_inner_comm, i10, i11]
    exact_mod_cast resZ2

/-- The first plane is spanned by `comb b 0 yC1` and `comb b 0 yC2`. -/
theorem centerY_span (b : Fin 4 → Fin 5 → H) :
    Submodule.span ℝ {aV b, a2V b} = Submodule.span ℝ {comb b 0 yC1, comb b 0 yC2} := by
  have ha : aV b = (2 : ℝ) • comb b 0 yC1 + (1 : ℝ) • comb b 0 yC2 := by
    rw [aV, aC_eq, comb_lin]
    push_cast
    rfl
  have ha2 : a2V b = comb b 0 yC2 := rfl
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ (rfl | rfl)
    · rw [ha]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · rw [ha2]
      exact Submodule.subset_span (by simp)
  · refine Submodule.span_le.mpr ?_
    rintro _ (rfl | rfl)
    · have e : comb b 0 yC1 = (1 / 2 : ℝ) • aV b - (1 / 2 : ℝ) • a2V b := by
        rw [ha, ha2]
        module
      rw [e]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · rw [← ha2]
      exact Submodule.subset_span (by simp)

/-- The second plane is spanned by `comb b 0 zC1` and `comb b 0 zC2`. -/
theorem centerY'_span (b : Fin 4 → Fin 5 → H) :
    Submodule.span ℝ {bV b, b2V b} = Submodule.span ℝ {comb b 0 zC1, comb b 0 zC2} := by
  have hb : bV b = (-2 : ℝ) • comb b 0 zC1 + (-1 : ℝ) • comb b 0 zC2 := by
    rw [bV, bC_eq, comb_lin]
    push_cast
    rfl
  have hb2 : b2V b = comb b 0 zC2 := rfl
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ (rfl | rfl)
    · rw [hb]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · rw [hb2]
      exact Submodule.subset_span (by simp)
  · refine Submodule.span_le.mpr ?_
    rintro _ (rfl | rfl)
    · have e : comb b 0 zC1 = (-1 / 2 : ℝ) • bV b - (1 / 2 : ℝ) • b2V b := by
        rw [hb, hb2]
        module
      rw [e]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · rw [← hb2]
      exact Submodule.subset_span (by simp)

/-- The first plane lies in `V` and in the span of the fields of center `3`. -/
theorem centerY_le (tables : Tables middleGram middleLoad b g) :
    Submodule.span ℝ {aV b, a2V b} ≤
      Submodule.span ℝ (Set.range (b 0)) ⊓ Submodule.span ℝ (Set.range (b 3)) := by
  rw [centerY_span]
  refine Submodule.span_le.mpr ?_
  rintro _ (rfl | rfl)
  · exact ⟨comb_mem b yC1, (center_Y_fields tables).1 ▸ comb_mem_center b 3 yM1⟩
  · exact ⟨comb_mem b yC2, (center_Y_fields tables).2 ▸ comb_mem_center b 3 yM2⟩

/-- The second plane lies in `V` and in the span of the fields of center `1`. -/
theorem centerY'_le (tables : Tables middleGram middleLoad b g) :
    Submodule.span ℝ {bV b, b2V b} ≤
      Submodule.span ℝ (Set.range (b 0)) ⊓ Submodule.span ℝ (Set.range (b 1)) := by
  rw [centerY'_span]
  refine Submodule.span_le.mpr ?_
  rintro _ (rfl | rfl)
  · exact ⟨comb_mem b zC1, (center_Y'_fields tables).1 ▸ comb_mem_center b 1 zM1⟩
  · exact ⟨comb_mem b zC2, (center_Y'_fields tables).2 ▸ comb_mem_center b 1 zM2⟩

end Planes

section Model

open FanConstantOneModel

/-- `center_read_sq_le` for the fields `middleFields` and the read `middleRead`. -/
theorem model_center_read_sq_le (w : List (Projection (Space 14)))
    (members : ∀ r ∈ w, r = centerV middleFields ∨ r = centerY middleFields ∨
      r = centerY' middleFields) (x : Space 14)
    (hx : x ∈ Submodule.span ℝ (Set.range (middleFields 0))) :
    ⟪middleRead, wordMap w x - x⟫_ℝ ^ 2 ≤
      12033 / 10285 *
        ‖(Submodule.span ℝ (Set.range (middleFields 0))).starProjection middleRead‖ ^ 2 *
          (2 * loss w x) :=
  center_read_sq_le middle_realized w members x hx

/-- `center_sharp` for the fields `middleFields` and the read `middleRead`. -/
theorem model_center_sharp :
    ⟪middleRead, wordMap [centerY middleFields, centerY' middleFields]
        (comb middleFields 0 sharpY) - comb middleFields 0 sharpY⟫_ℝ = 573 ∧
      2 * loss [centerY middleFields, centerY' middleFields] (comb middleFields 0 sharpY) =
        7185420 ∧
      ⟪middleRead, wordMap [centerY' middleFields, centerY middleFields]
          (comb middleFields 0 sharpZ) - comb middleFields 0 sharpZ⟫_ℝ = 573 ∧
      2 * loss [centerY' middleFields, centerY middleFields] (comb middleFields 0 sharpZ) =
        7185420 ∧
      (573 : ℝ) ^ 2 = 12033 / 10285 *
        ‖(Submodule.span ℝ (Set.range (middleFields 0))).starProjection middleRead‖ ^ 2 *
          7185420 :=
  center_sharp middle_realized

end Model

end Max.FanCenterGain

/-- info: 'Max.FanCenterGain.center_read_sq_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FanCenterGain.center_read_sq_le

/-- info: 'Max.FanCenterGain.center_sharp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FanCenterGain.center_sharp

/-- info: 'Max.FanCenterGain.center_even_refutes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FanCenterGain.center_even_refutes

/-- info: 'Max.FanCenterGain.centerY_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FanCenterGain.centerY_le

/-- info: 'Max.FanCenterGain.model_center_read_sq_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FanCenterGain.model_center_read_sq_le
