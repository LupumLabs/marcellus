import Navier.HangingFaceFlux.RepairContract.FiniteComparison.LocalGlobal.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Exact controls for the local-to-global lemmas in `EuclideanSpace ℝ (Fin n)`, on explicit
lines.

* Two lines in the plane at the angle with cosine `3/5`: the least stable decomposition constant
  for the plane and the least Schwarz constant are both `5/2`, attained at `(2/5, -4/5)`.
* Three lines spanned by `(1,-1,0)`, `(0,1,-1)`, `(-1,0,1)` in `ℝ³`, pairwise non-orthogonal:
  the diagonal `(1,1,1)` has every local projection zero, so no stable decomposition constant
  exists for `ℝ³`, and the zero field is optimal along every line for the target `(1,1,1)` but
  not optimal in `ℝ³`.
* Four lines in the plane in two orthogonal pairs: the colouring bound `∑ ‖P_i w‖² ≤ 2 ‖w‖²` is
  an equality for every `w`, and the bound with one colour fails. One line at two indices
  violates the index condition and gives `∑ ‖P_i w‖² = 2 ‖w‖²` at `w = (1, 0)`.
* Dropping `V i ≤ W` breaks the dual estimate, and dropping the minimizer breaks the affine
  form. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.LocalGlobal

open Finset WithLp

/-! ## Coordinates -/

theorem norm_sq_starProjection_span {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {v : F} (hv : v ≠ 0) (w : F) :
    ‖(ℝ ∙ v).starProjection w‖ ^ 2 = inner ℝ v w ^ 2 / ‖v‖ ^ 2 := by
  have : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  rw [Submodule.starProjection_singleton, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [RCLike.ofReal_real_eq_id, id]
  field_simp

theorem inner_vec2 (a b : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (!₂[a, b]) w = a * w 0 + b * w 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring

theorem inner_vec3 (a b c : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (!₂[a, b, c]) w = a * w 0 + b * w 1 + c * w 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; ring

theorem norm_sq_eq2 (w : EuclideanSpace ℝ (Fin 2)) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem norm_sq_eq3 (w : EuclideanSpace ℝ (Fin 3)) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

theorem eta2 (w : EuclideanSpace ℝ (Fin 2)) : w = !₂[w 0, w 1] := by
  ext i; fin_cases i <;> simp

theorem smul_vec2 (c a b : ℝ) : c • (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) = !₂[c * a, c * b] := by
  ext i; fin_cases i <;> simp

theorem add_vec2 (a b c d : ℝ) :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) + !₂[c, d] = !₂[a + c, b + d] := by
  ext i; fin_cases i <;> simp

theorem vec2_ne_zero {a b : ℝ} (h : a ^ 2 + b ^ 2 ≠ 0) :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) ≠ 0 :=
  fun h0 => h (by
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖ ^ 2) h0
    simp only [norm_sq_eq2] at h1
    simpa using h1)

/-- The squared projection onto the line through `(a, b)`. -/
theorem norm_sq_proj_vec2 {a b : ℝ} (h : a ^ 2 + b ^ 2 ≠ 0) (w : EuclideanSpace ℝ (Fin 2)) :
    ‖(ℝ ∙ !₂[a, b]).starProjection w‖ ^ 2 = (a * w 0 + b * w 1) ^ 2 / (a ^ 2 + b ^ 2) := by
  rw [norm_sq_starProjection_span (vec2_ne_zero h), inner_vec2, norm_sq_eq2]
  simp

/-! ## Two lines: a sharp constant -/

/-- The lines through `(1, 0)` and `(3/5, 4/5)`. -/
noncomputable def twoLines : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ![ℝ ∙ !₂[1, 0], ℝ ∙ !₂[3 / 5, 4 / 5]]

/-- `(1, 0) - (3/5, 4/5)`. -/
noncomputable def twoLinesWitness : EuclideanSpace ℝ (Fin 2) := !₂[2 / 5, -4 / 5]

theorem twoLines_proj (w : EuclideanSpace ℝ (Fin 2)) :
    ∑ i, ‖(twoLines i).starProjection w‖ ^ 2 = w 0 ^ 2 + (3 / 5 * w 0 + 4 / 5 * w 1) ^ 2 := by
  rw [Fin.sum_univ_two]
  simp only [twoLines, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [norm_sq_proj_vec2 (by norm_num), norm_sq_proj_vec2 (by norm_num)]
  ring

/-- `5/2` is a stable decomposition constant of the two lines for the plane. -/
theorem twoLines_stable : StableDecomposition twoLines univ ⊤ (5 / 2) := by
  intro w _
  refine ⟨![!₂[w 0 - 3 / 4 * w 1, 0], !₂[3 / 4 * w 1, w 1]], ?_, ?_, ?_⟩
  · intro i _
    fin_cases i
    · exact Submodule.mem_span_singleton.2 ⟨w 0 - 3 / 4 * w 1, by simp [smul_vec2]⟩
    · refine Submodule.mem_span_singleton.2 ⟨5 / 4 * w 1, ?_⟩
      show _ = !₂[3 / 4 * w 1, w 1]
      rw [smul_vec2]; ext i; fin_cases i <;> simp <;> ring
  · rw [Fin.sum_univ_two]; simp [add_vec2]; exact (eta2 w).symm
  · rw [Fin.sum_univ_two, norm_sq_eq2 w]
    simp [norm_sq_eq2]
    nlinarith [sq_nonneg (w 0 + w 1 / 2)]

/-- The decomposition of the witness is unique: `(1, 0)` and `-(3/5, 4/5)`. -/
theorem twoLines_witness_parts {part : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    (hmem : ∀ i ∈ univ, part i ∈ twoLines i) (hsum : ∑ i ∈ univ, part i = twoLinesWitness) :
    part 0 = !₂[1, 0] ∧ part 1 = !₂[-3 / 5, -4 / 5] := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hmem 0 (mem_univ _))
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (hmem 1 (mem_univ _))
  rw [Fin.sum_univ_two, ← ha, ← hb, smul_vec2, smul_vec2, add_vec2, twoLinesWitness] at hsum
  have h0 := congrArg (· 0) hsum
  have h1 := congrArg (· 1) hsum
  simp at h0 h1
  have hb' : b = -1 := by linarith
  have ha' : a = 1 := by subst hb'; linarith
  rw [← ha, ← hb, ha', hb', smul_vec2, smul_vec2]
  constructor <;> congr 2 <;> norm_num

/-- Equality at the witness: the squared norms of its two parts sum to `5/2 ‖w‖²`,
`‖w‖² = 4/5`, `∑ ‖P_i w‖² = 8/25`, and `‖w‖² = 5/2 ∑ ‖P_i w‖²`. -/
theorem twoLines_attained :
    ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 +
        ‖(!₂[-3 / 5, -4 / 5] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 5 / 2 * ‖twoLinesWitness‖ ^ 2 ∧
      ‖twoLinesWitness‖ ^ 2 = 4 / 5 ∧
      ∑ i, ‖(twoLines i).starProjection twoLinesWitness‖ ^ 2 = 8 / 25 ∧
      ‖twoLinesWitness‖ ^ 2 = 5 / 2 * ∑ i, ‖(twoLines i).starProjection twoLinesWitness‖ ^ 2 := by
  have hn : ‖twoLinesWitness‖ ^ 2 = 4 / 5 := by rw [norm_sq_eq2]; simp [twoLinesWitness]; norm_num
  have hp : ∑ i, ‖(twoLines i).starProjection twoLinesWitness‖ ^ 2 = 8 / 25 := by
    rw [twoLines_proj]; simp [twoLinesWitness]; norm_num
  refine ⟨?_, hn, hp, by rw [hn, hp]; norm_num⟩
  rw [hn, norm_sq_eq2, norm_sq_eq2]; simp; norm_num

/-- `5/2` is the least stable decomposition constant of the two lines for the plane. -/
theorem twoLines_best_constant :
    IsLeast {K : ℝ | StableDecomposition twoLines univ ⊤ K} (5 / 2) := by
  refine ⟨twoLines_stable, fun K hK => ?_⟩
  obtain ⟨part, hmem, hsum, hle⟩ := hK twoLinesWitness Submodule.mem_top
  obtain ⟨h0, h1⟩ := twoLines_witness_parts hmem hsum
  obtain ⟨ha, hn, -, -⟩ := twoLines_attained
  rw [Fin.sum_univ_two, h0, h1, ha, hn] at hle
  linarith

/-- `5/2` is the least constant in `‖w‖² ≤ K ∑ ‖P_i w‖²` on the plane. -/
theorem twoLines_best_schwarz :
    IsLeast {K : ℝ | ∀ w : EuclideanSpace ℝ (Fin 2),
      ‖w‖ ^ 2 ≤ K * ∑ i, ‖(twoLines i).starProjection w‖ ^ 2} (5 / 2) := by
  refine ⟨fun w => ?_, fun K hK => ?_⟩
  · obtain ⟨part, hmem, hsum, hle⟩ := twoLines_stable w Submodule.mem_top
    exact norm_sq_le_of_stable_decomposition twoLines univ hmem hsum hle
  · have h := hK twoLinesWitness
    obtain ⟨-, hn, hp, -⟩ := twoLines_attained
    rw [hn, hp] at h
    linarith

/-! ## Three lines and the diagonal: invisibility -/

/-- The lines through `(1,-1,0)`, `(0,1,-1)` and `(-1,0,1)`. -/
noncomputable def triangleLines : Fin 3 → Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  ![ℝ ∙ !₂[1, -1, 0], ℝ ∙ !₂[0, 1, -1], ℝ ∙ !₂[-1, 0, 1]]

noncomputable def diagonal : EuclideanSpace ℝ (Fin 3) := !₂[1, 1, 1]

/-- The three direction vectors pairwise have inner product `-1`. -/
theorem triangleLines_not_orthogonal :
    inner ℝ (!₂[1, -1, 0] : EuclideanSpace ℝ (Fin 3)) !₂[0, 1, -1] = -1 ∧
      inner ℝ (!₂[0, 1, -1] : EuclideanSpace ℝ (Fin 3)) !₂[-1, 0, 1] = -1 ∧
      inner ℝ (!₂[-1, 0, 1] : EuclideanSpace ℝ (Fin 3)) !₂[1, -1, 0] = -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [inner_vec3] <;> simp

/-- The diagonal is nonzero and every local projection of it is zero. -/
theorem diagonal_invisible :
    diagonal ≠ 0 ∧ ∀ i ∈ univ, (triangleLines i).starProjection diagonal = 0 := by
  refine ⟨fun h => by simpa [diagonal] using congrArg (· 0) h, fun i _ => ?_⟩
  rw [Submodule.starProjection_apply_eq_zero_iff]
  fin_cases i <;>
    · simp only [triangleLines, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_vec3]
      simp [diagonal]

/-- The obstruction on actual objects: the diagonal is not in the sum of the three lines, no
constant is a stable decomposition constant for `ℝ³`, and for the target `(1,1,1)` the zero
field is optimal along every line, has squared mismatch `3`, and is beaten strictly in `ℝ³`. -/
theorem triangleLines_obstruction :
    diagonal ∉ ⨆ i ∈ univ, triangleLines i ∧
      (∀ K : ℝ, ¬ StableDecomposition triangleLines univ ⊤ K) ∧
      (∀ i ∈ univ, ∀ v ∈ triangleLines i, ‖0 - diagonal‖ ≤ ‖0 + v - diagonal‖) ∧
      (∃ w ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))), ‖0 + w - diagonal‖ < ‖0 - diagonal‖) ∧
      ‖0 - diagonal‖ ^ 2 = 3 := by
  obtain ⟨hne, hzero⟩ := diagonal_invisible
  have hz : ∀ i ∈ univ, (triangleLines i).starProjection (diagonal - 0) = 0 := by
    simpa using hzero
  obtain ⟨hloc, hglob⟩ :=
    locally_optimal_not_global triangleLines univ Submodule.mem_top (sub_ne_zero.1 (by simpa)) hz
  refine ⟨not_mem_iSup_of_projections_zero triangleLines univ hne hzero,
    not_stableDecomposition triangleLines univ Submodule.mem_top hne hzero, hloc, hglob, ?_⟩
  rw [zero_sub, norm_neg, norm_sq_eq3]; simp [diagonal]; norm_num

/-! ## Four lines in two colours: the overlap bound attained -/

/-- Two orthogonal pairs of lines: `(1,0)`, `(0,1)` and `(1,1)`, `(1,-1)`. -/
noncomputable def fourLines : Fin 4 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ![ℝ ∙ !₂[1, 0], ℝ ∙ !₂[0, 1], ℝ ∙ !₂[1, 1], ℝ ∙ !₂[1, -1]]

def fourColour : Fin 4 → Fin 2 := ![0, 0, 1, 1]

theorem inner_eq_zero_of_mem_span {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {v v' x y : F} (h : inner ℝ v v' = 0) (hx : x ∈ ℝ ∙ v) (hy : y ∈ ℝ ∙ v') :
    inner ℝ x y = 0 := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy
  rw [real_inner_smul_left, real_inner_smul_right, h, mul_zero, mul_zero]

theorem fourLines_orthogonal :
    ∀ i ∈ univ, ∀ j ∈ univ, i ≠ j → fourColour i = fourColour j →
      ∀ x ∈ fourLines i, ∀ y ∈ fourLines j, inner ℝ x y = 0 := by
  intro i _ j _ hij hc x hx y hy
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | exact absurd hc (by decide)
    | exact inner_eq_zero_of_mem_span (by rw [inner_vec2]; simp) hx hy

theorem fourLines_sum (w : EuclideanSpace ℝ (Fin 2)) :
    ∑ i, ‖(fourLines i).starProjection w‖ ^ 2 = 2 * ‖w‖ ^ 2 := by
  rw [Fin.sum_univ_four]
  simp only [fourLines, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
  rw [norm_sq_proj_vec2 (by norm_num), norm_sq_proj_vec2 (by norm_num),
    norm_sq_proj_vec2 (by norm_num), norm_sq_proj_vec2 (by norm_num), norm_sq_eq2]
  ring

/-- The colouring bound with two colours holds and is an equality for every `w`. -/
theorem fourLines_colouring_attained :
    (∀ w : EuclideanSpace ℝ (Fin 2), ∑ i, ‖(fourLines i).starProjection w‖ ^ 2 ≤
      #(univ : Finset (Fin 2)) * ‖w‖ ^ 2) ∧
    ∀ w : EuclideanSpace ℝ (Fin 2), ∑ i, ‖(fourLines i).starProjection w‖ ^ 2 =
      #(univ : Finset (Fin 2)) * ‖w‖ ^ 2 := by
  refine ⟨fun w => sum_projection_sq_le_card_colours fourLines univ fourColour univ
    (fun i _ => mem_univ _) fourLines_orthogonal w, fun w => ?_⟩
  rw [fourLines_sum, card_univ, Fintype.card_fin]; norm_num

/-- Control: the orthogonality within a colour cannot be dropped. With one colour the bound
would read `∑ ‖P_i w‖² ≤ ‖w‖²`, which fails at `(1, 0)`. -/
theorem fourLines_one_colour_fails :
    ¬ ∀ w : EuclideanSpace ℝ (Fin 2), ∑ i, ‖(fourLines i).starProjection w‖ ^ 2 ≤ 1 * ‖w‖ ^ 2 := by
  intro h
  have := h !₂[1, 0]
  rw [fourLines_sum, norm_sq_eq2] at this
  norm_num at this

/-- One line `ℝ (1, 0)` at both indices. -/
noncomputable def repeatedLine : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ![ℝ ∙ !₂[1, 0], ℝ ∙ !₂[1, 0]]

/-- Control: the colour condition is on index pairs. The two indices of `repeatedLine` carry the
same line, which is not orthogonal to itself, and at `w = (1, 0)` the sum `∑ ‖P_i w‖² = 2 ‖w‖²`
exceeds the one-colour bound `1 * ‖w‖²`. -/
theorem repeatedLine_one_colour :
    repeatedLine 0 = repeatedLine 1 ∧
      (¬ ∀ x ∈ repeatedLine 0, ∀ y ∈ repeatedLine 1, inner ℝ x y = 0) ∧
      ∑ i, ‖(repeatedLine i).starProjection !₂[1, 0]‖ ^ 2 =
        2 * ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ∧
      ¬ ∑ i, ‖(repeatedLine i).starProjection !₂[1, 0]‖ ^ 2 ≤
        1 * ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
  have hsum : ∑ i, ‖(repeatedLine i).starProjection !₂[1, 0]‖ ^ 2 = 2 := by
    rw [Fin.sum_univ_two]
    simp only [repeatedLine, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [norm_sq_proj_vec2 (by norm_num)]
    norm_num
  have hn : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by rw [norm_sq_eq2]; simp
  refine ⟨rfl, fun h => ?_, by rw [hsum, hn]; norm_num, by rw [hsum, hn]; norm_num⟩
  have := h _ (Submodule.mem_span_singleton_self (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) _
    (Submodule.mem_span_singleton_self (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)))
  rw [inner_vec2] at this
  simp at this

/-! ## Hypothesis controls for the affine form and the dual estimate -/

/-- The line through `(0, 1)`, alone. -/
noncomputable def verticalLine : Fin 1 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ![ℝ ∙ !₂[0, 1]]

/-- The whole plane, alone. -/
noncomputable def wholePlane : Fin 1 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ![⊤]

/-- Control: `V i ≤ W` cannot be dropped from `sum_localGain_le_card_colours`. For
`W = ℝ (1, 0)`, the single line `V 0 = ℝ (0, 1)` in one colour, target `(0, 1)` and
`u = ustar = 0`, zero minimizes over `W`, `u - ustar = 0 ∈ W` and the index condition holds
vacuously, yet the local gain is `1` and exceeds one times the excess `0`. -/
theorem dual_needs_le :
    let q : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    ¬ verticalLine 0 ≤ ℝ ∙ !₂[1, 0] ∧
      (∀ w ∈ ℝ ∙ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)), ‖0 - q‖ ≤ ‖0 + w - q‖) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) - 0 ∈ ℝ ∙ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∧
      (∀ i ∈ (univ : Finset (Fin 1)), ∀ j ∈ univ, i ≠ j →
        ∀ x ∈ verticalLine i, ∀ y ∈ verticalLine j, inner ℝ x y = 0) ∧
      localGain verticalLine 0 q 0 = 1 ∧
      ¬ ∑ i ∈ univ, localGain verticalLine i q 0 ≤
        #(univ : Finset (Fin 1)) * (‖0 - q‖ ^ 2 - ‖0 - q‖ ^ 2) := by
  intro q
  have hg : localGain verticalLine 0 q 0 = 1 := by
    rw [localGain, sub_zero]
    simp only [verticalLine, Matrix.cons_val_zero]
    rw [norm_sq_proj_vec2 (by norm_num)]
    simp [q]
  refine ⟨fun h => ?_, fun w hw => ?_, by rw [sub_zero]; exact zero_mem _,
    fun i _ j _ hij => absurd (Subsingleton.elim i j) hij, hg, ?_⟩
  · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
      (h (Submodule.mem_span_singleton_self (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))))
    have := congrArg (· 1) ha
    simp at this
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [zero_add, zero_sub, norm_neg, smul_vec2, norm_sq_eq2, norm_sq_eq2]
    simp [q]
    positivity
  · rw [sub_self, mul_zero, Fin.sum_univ_one, hg]
    norm_num

/-- Control: the minimizer cannot be dropped from `excess_le_of_stable_decomposition`. For the
single space `V 0 = W = ℝ²`, `q = u = 0` and `ustar = (1, 0)`, `ustar` does not minimize over
`ustar + W`, `V 0 ≤ W`, and the error is its own decomposition with `K = 1`. Both conclusions
fail: the excess is `-1`, not the squared error `1`, and the squared error `1` exceeds one times
the local gain `0`. -/
theorem affine_needs_min :
    let e : EuclideanSpace ℝ (Fin 2) := (0 : EuclideanSpace ℝ (Fin 2)) - !₂[1, 0]
    ¬ (∀ w ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
        ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) - 0‖ ≤ ‖!₂[1, 0] + w - 0‖) ∧
      (∀ i ∈ (univ : Finset (Fin 1)), wholePlane i ≤ ⊤) ∧
      (∀ i ∈ (univ : Finset (Fin 1)), e ∈ wholePlane i) ∧
      ∑ _i ∈ (univ : Finset (Fin 1)), e = e ∧
      ∑ _i ∈ (univ : Finset (Fin 1)), ‖e‖ ^ 2 ≤ 1 * ‖e‖ ^ 2 ∧
      ‖(0 : EuclideanSpace ℝ (Fin 2)) - 0‖ ^ 2 - ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) - 0‖ ^ 2 =
        -1 ∧
      ‖e‖ ^ 2 = 1 ∧ localGain wholePlane 0 0 0 = 0 ∧
      ¬ ‖e‖ ^ 2 ≤ 1 * ∑ i ∈ univ, localGain wholePlane i 0 0 := by
  intro e
  have hn : ‖e‖ ^ 2 = 1 := by simp only [e]; rw [zero_sub, norm_neg, norm_sq_eq2]; simp
  refine ⟨fun h => ?_, fun _ _ => le_top, fun i _ => ?_, by simp, by simp, ?_, hn,
    by simp [localGain], ?_⟩
  · have := h (-!₂[1, 0]) Submodule.mem_top
    rw [add_neg_cancel, sub_zero, sub_zero, norm_zero] at this
    have := congrArg (· 0) (norm_le_zero_iff.1 this)
    simp at this
  · fin_cases i; exact Submodule.mem_top
  · rw [sub_zero, sub_zero, norm_zero, norm_sq_eq2]; simp
  · rw [hn]; simp [localGain]

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.LocalGlobal
