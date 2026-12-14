import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic.Eval

/-! The analytic patch Green identity in segment form, for every order `k` and every globally
`C¹` scalar `φ`, and the inclusion of the native kernel in the weak kernel.

The fifteen native segments (`Fin 15`, data `segVert, segLine, segLo, segLen, segSign, segRow`)
are the two hanging halves of `x = 1`, the halves of `x = 3/2`, the halves of `y = 1/2` right of
`x = 1`, and the nine exterior segments. On segment `s` the polynomial `segPoly k ξ s` has the row
values `rowValue five k (segRow s m) ξ`, `m ≤ k+1`, as coefficients in the segment coordinate `t`
on `[0,1]`: the normal jump for an interior segment, tied on the two hanging halves of `x = 1`,
and the normal trace for an exterior one. `weak_pairing_segments`: for every padded `ξ` the
pairing of `evalRTk k ξ` with the gradient field of `φ` is `segTotal φ k ξ`, the signed sum of the
segment works `∫ φ · segPoly`, minus the cell integrals of `divPoly · φ`. No trace theorem and no
closure argument enter; the proof is `cell_green_C1` on each cell and the trace identities of the
rows.

`nativeKernel_le_weakKernel`: for every `k`, the evaluation of a field of `nativeKernel five k`
lies in the weak kernel. -/

open MeasureTheory Set Finset

namespace Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic

open RectangularSweep (Cell Broken)
open RectangularSweep.Reflection (V square)
open FrozenTrace (Square gradient dot verticalIntegral horizontalIntegral)

noncomputable section

/-! ### Segment data -/

/-- Vertical segments. -/
def segVert : Fin 15 → Bool :=
  ![true, true, true, true, false, false, true, true, true, false, false, false, false, false,
    false]

/-- The abscissa of a vertical segment, the ordinate of a horizontal one. -/
def segLine : Fin 15 → ℚ := ![1, 1, 3/2, 3/2, 1/2, 1/2, 0, 2, 2, 0, 0, 0, 1, 1, 1]

/-- The lower end of a segment. -/
def segLo : Fin 15 → ℚ := ![0, 1/2, 0, 1/2, 1, 3/2, 0, 0, 1/2, 0, 1, 3/2, 0, 1, 3/2]

/-- The length of a segment. -/
def segLen : Fin 15 → ℚ := ![1/2, 1/2, 1/2, 1/2, 1/2, 1/2, 1, 1/2, 1/2, 1, 1/2, 1/2, 1, 1/2, 1/2]

/-- `+1` on interior, east and north segments, `-1` on west and south ones. -/
def segSign : Fin 15 → ℚ := ![1, 1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, 1]

/-- The native row family of a segment. -/
def segRow : Fin 15 → ℕ → Row :=
  ![fun m => .vtrace 0 1 (some 0) 0 m, fun m => .vtrace 0 2 (some 1) 0 m,
    fun m => .vtrace 1 3 none 0 m, fun m => .vtrace 2 4 none 0 m,
    fun m => .htrace 1 2 1 m, fun m => .htrace 3 4 1 m,
    fun m => .normal 0 .west m, fun m => .normal 3 .east m, fun m => .normal 4 .east m,
    fun m => .normal 0 .south m, fun m => .normal 1 .south m, fun m => .normal 3 .south m,
    fun m => .normal 0 .north m, fun m => .normal 2 .north m, fun m => .normal 4 .north m]

/-- The row values of segment `s` as a polynomial in the segment coordinate. -/
def segPoly (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) (s : Fin 15) (t : ℝ) : ℝ :=
  ∑ m ∈ range (k + 2), (rowValue five k (segRow s m) ξ : ℝ) * t ^ m

/-- The point at parameter `τ` of segment `s`. -/
def segPt (s : Fin 15) (τ : ℝ) : ℂ := if segVert s then ⟨segLine s, τ⟩ else ⟨τ, segLine s⟩

/-- The signed work of `φ` against the segment polynomial. -/
def segTerm (φ : ℂ → ℝ) (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) (s : Fin 15) : ℝ :=
  (segSign s : ℝ) * ∫ τ in (segLo s : ℝ)..(segLo s : ℝ) + segLen s,
    φ (segPt s τ) * segPoly k ξ s ((τ - segLo s) / segLen s)

/-- The fifteen segment works. -/
def segTotal (φ : ℂ → ℝ) (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) : ℝ :=
  segTerm φ k ξ 0 + segTerm φ k ξ 1 + segTerm φ k ξ 2 + segTerm φ k ξ 3 + segTerm φ k ξ 4 +
    segTerm φ k ξ 5 + segTerm φ k ξ 6 + segTerm φ k ξ 7 + segTerm φ k ξ 8 + segTerm φ k ξ 9 +
    segTerm φ k ξ 10 + segTerm φ k ξ 11 + segTerm φ k ξ 12 + segTerm φ k ξ 13 + segTerm φ k ξ 14

/-! ### Row polynomials -/

variable (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ)

/-- The restriction `((j+t)/2)ᵇ` in tie coefficients, for every `b < n`. -/
theorem tie_sum (j b n : ℕ) (hb : b < n) (t : ℝ) :
    ∑ m ∈ range n, (tieCoeff (some j) b m : ℝ) * t ^ m = (((j : ℝ) + t) / 2) ^ b := by
  have hsub : range (b + 1) ⊆ range n := Finset.range_subset_range.mpr (by omega)
  rw [← Finset.sum_subset hsub]
  · rw [div_pow, add_comm (j : ℝ) t, add_pow, Finset.sum_div]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmb : m ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    simp only [tieCoeff, if_pos hmb]
    push_cast
    ring
  · intro m _ hm
    have : ¬ m ≤ b := fun h => hm (Finset.mem_range.mpr (by omega))
    simp [tieCoeff, this]

private theorem vtrace_sum (L R : ℕ) (half : Option ℕ) (hL : L < 5) (hR : R < 5) (hLR : L ≠ R)
    (t : ℝ) :
    ∑ m ∈ range (k + 2), (rowValue five k (.vtrace L R half 0 m) ξ : ℝ) * t ^ m =
      ∑ b ∈ range (k + 2), (∑ a ∈ range (k + 2), (fc ξ L 0 a b : ℝ)) *
          ∑ m ∈ range (k + 2), (tieCoeff half b m : ℝ) * t ^ m -
        ∑ m ∈ range (k + 2), (fc ξ R 0 0 m : ℝ) * t ^ m := by
  have h : ∀ m ∈ range (k + 2), (rowValue five k (.vtrace L R half 0 m) ξ : ℝ) * t ^ m =
      (∑ b ∈ range (k + 2), (∑ a ∈ range (k + 2), (fc ξ L 0 a b : ℝ)) * (tieCoeff half b m : ℝ)) *
        t ^ m - (fc ξ R 0 0 m : ℝ) * t ^ m := by
    intro m hm
    rw [rowValue_vtrace k L R half m hL hR hLR (Finset.mem_range.mp hm)]
    push_cast
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib]
  congr 1
  set E : ℕ → ℝ := fun b => ∑ a ∈ range (k + 2), (fc ξ L 0 a b : ℝ) with hE
  set T : ℕ → ℕ → ℝ := fun b m => (tieCoeff half b m : ℝ) with hT
  calc ∑ m ∈ range (k + 2), (∑ b ∈ range (k + 2), E b * T b m) * t ^ m
      = ∑ m ∈ range (k + 2), ∑ b ∈ range (k + 2), E b * (T b m * t ^ m) :=
        Finset.sum_congr rfl fun m _ => by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ b ∈ range (k + 2), ∑ m ∈ range (k + 2), E b * (T b m * t ^ m) := Finset.sum_comm
    _ = ∑ b ∈ range (k + 2), E b * ∑ m ∈ range (k + 2), T b m * t ^ m :=
        Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm

/-- The conforming restriction in tie coefficients, for every `b < n`. -/
theorem tie_none_sum (b n : ℕ) (hb : b < n) (t : ℝ) :
    ∑ m ∈ range n, (tieCoeff none b m : ℝ) * t ^ m = t ^ b := by
  rw [Finset.sum_eq_single b]
  · simp [tieCoeff]
  · intro m _ hm
    simp [tieCoeff, Ne.symm hm]
  · intro h
    exact absurd (Finset.mem_range.mpr hb) h

/-- Conforming vertical face: the row polynomial is the east trace of `L` minus the west trace
of `R`. -/
theorem vface_none (L R : ℕ) (hL : L < 5) (hR : R < 5) (hLR : L ≠ R) (t : ℝ) :
    ∑ m ∈ range (k + 2), (rowValue five k (.vtrace L R none 0 m) ξ : ℝ) * t ^ m =
      fieldPoly k ξ L 0 1 t - fieldPoly k ξ R 0 0 t := by
  rw [vtrace_sum k ξ L R none hL hR hLR, fieldPoly_one_X, fieldPoly_zero_X]
  congr 1
  exact Finset.sum_congr rfl fun b hb => by
    rw [tie_none_sum b (k + 2) (Finset.mem_range.mp hb)]

/-- Tied half `j` of the coarse east face: the row polynomial is the coarse east trace at
`(j+t)/2` minus the fine west trace at `t`. -/
theorem vface_tie (j R : ℕ) (hR : R < 5) (hR0 : R ≠ 0) (t : ℝ) :
    ∑ m ∈ range (k + 2), (rowValue five k (.vtrace 0 R (some j) 0 m) ξ : ℝ) * t ^ m =
      fieldPoly k ξ 0 0 1 (((j : ℝ) + t) / 2) - fieldPoly k ξ R 0 0 t := by
  rw [vtrace_sum k ξ 0 R (some j) (by norm_num) hR (Ne.symm hR0), fieldPoly_one_X,
    fieldPoly_zero_X]
  congr 1
  exact Finset.sum_congr rfl fun b hb => by rw [tie_sum j b (k + 2) (Finset.mem_range.mp hb)]

/-- Horizontal face: the row polynomial is the north trace of `B` minus the south trace of `A`. -/
theorem hface (B A : ℕ) (hB : B < 5) (hA : A < 5) (hBA : B ≠ A) (t : ℝ) :
    ∑ m ∈ range (k + 2), (rowValue five k (.htrace B A 1 m) ξ : ℝ) * t ^ m =
      fieldPoly k ξ B 1 t 1 - fieldPoly k ξ A 1 t 0 := by
  rw [fieldPoly_one_Y, fieldPoly_zero_Y, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [rowValue_htrace k B A m hB hA hBA (Finset.mem_range.mp hm)]
  push_cast
  ring

theorem west_face (r : ℕ) (hr : r < 5) (t : ℝ) :
    ∑ m ∈ range (k + 2), (rowValue five k (.normal r .west m) ξ : ℝ) * t ^ m =
      fieldPoly k ξ r 0 0 t := by
  rw [fieldPoly_zero_X]
  exact Finset.sum_congr rfl fun m hm => by
    rw [rowValue_normal k r m .west hr (Finset.mem_range.mp hm)]

theorem east_face (r : ℕ) (hr : r < 5) (t : ℝ) :
    ∑ m ∈ range (k + 2), (rowValue five k (.normal r .east m) ξ : ℝ) * t ^ m =
      fieldPoly k ξ r 0 1 t := by
  rw [fieldPoly_one_X]
  exact Finset.sum_congr rfl fun m hm => by
    rw [rowValue_normal k r m .east hr (Finset.mem_range.mp hm)]
    push_cast; rfl

theorem south_face (r : ℕ) (hr : r < 5) (t : ℝ) :
    ∑ m ∈ range (k + 2), (rowValue five k (.normal r .south m) ξ : ℝ) * t ^ m =
      fieldPoly k ξ r 1 t 0 := by
  rw [fieldPoly_zero_Y]
  exact Finset.sum_congr rfl fun m hm => by
    rw [rowValue_normal k r m .south hr (Finset.mem_range.mp hm)]

theorem north_face (r : ℕ) (hr : r < 5) (t : ℝ) :
    ∑ m ∈ range (k + 2), (rowValue five k (.normal r .north m) ξ : ℝ) * t ^ m =
      fieldPoly k ξ r 1 t 1 := by
  rw [fieldPoly_one_Y]
  exact Finset.sum_congr rfl fun m hm => by
    rw [rowValue_normal k r m .north hr (Finset.mem_range.mp hm)]
    push_cast; rfl

/-! ### Segment works as boundary works -/

theorem continuous_vline (x : ℝ) : Continuous fun τ : ℝ => (⟨x, τ⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)

theorem continuous_hline (y : ℝ) : Continuous fun τ : ℝ => (⟨τ, y⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)

variable {k ξ}

private theorem vert_sub (φ : ℂ → ℝ) (hφ : Continuous φ) {G H : ℂ → ℂ} (hG : Continuous G)
    (hH : Continuous H) (x lo hi : ℝ) (P : ℝ → ℝ)
    (hP : ∀ τ, P τ = (G ⟨x, τ⟩).re - (H ⟨x, τ⟩).re) :
    ∫ τ in lo..hi, φ ⟨x, τ⟩ * P τ =
      verticalIntegral φ G x lo hi - verticalIntegral φ H x lo hi := by
  have cv := continuous_vline x
  have i1 : IntervalIntegrable (fun τ : ℝ => φ ⟨x, τ⟩ * (G ⟨x, τ⟩).re) volume lo hi :=
    ((hφ.comp cv).mul (Complex.continuous_re.comp (hG.comp cv))).intervalIntegrable lo hi
  have i2 : IntervalIntegrable (fun τ : ℝ => φ ⟨x, τ⟩ * (H ⟨x, τ⟩).re) volume lo hi :=
    ((hφ.comp cv).mul (Complex.continuous_re.comp (hH.comp cv))).intervalIntegrable lo hi
  unfold verticalIntegral
  rw [← intervalIntegral.integral_sub i1 i2]
  congr 1
  funext τ
  rw [hP]
  ring

private theorem horiz_sub (φ : ℂ → ℝ) (hφ : Continuous φ) {G H : ℂ → ℂ} (hG : Continuous G)
    (hH : Continuous H) (y lo hi : ℝ) (P : ℝ → ℝ)
    (hP : ∀ τ, P τ = (G ⟨τ, y⟩).im - (H ⟨τ, y⟩).im) :
    ∫ τ in lo..hi, φ ⟨τ, y⟩ * P τ =
      horizontalIntegral φ G y lo hi - horizontalIntegral φ H y lo hi := by
  have ch := continuous_hline y
  have i1 : IntervalIntegrable (fun τ : ℝ => φ ⟨τ, y⟩ * (G ⟨τ, y⟩).im) volume lo hi :=
    ((hφ.comp ch).mul (Complex.continuous_im.comp (hG.comp ch))).intervalIntegrable lo hi
  have i2 : IntervalIntegrable (fun τ : ℝ => φ ⟨τ, y⟩ * (H ⟨τ, y⟩).im) volume lo hi :=
    ((hφ.comp ch).mul (Complex.continuous_im.comp (hH.comp ch))).intervalIntegrable lo hi
  unfold horizontalIntegral
  rw [← intervalIntegral.integral_sub i1 i2]
  congr 1
  funext τ
  rw [hP]
  ring

private theorem vert_one (φ : ℂ → ℝ) {G : ℂ → ℂ} (x lo hi : ℝ) (P : ℝ → ℝ)
    (hP : ∀ τ, P τ = (G ⟨x, τ⟩).re) :
    ∫ τ in lo..hi, φ ⟨x, τ⟩ * P τ = verticalIntegral φ G x lo hi := by
  unfold verticalIntegral
  congr 1
  funext τ
  rw [hP]

private theorem horiz_one (φ : ℂ → ℝ) {G : ℂ → ℂ} (y lo hi : ℝ) (P : ℝ → ℝ)
    (hP : ∀ τ, P τ = (G ⟨τ, y⟩).im) :
    ∫ τ in lo..hi, φ ⟨τ, y⟩ * P τ = horizontalIntegral φ G y lo hi := by
  unfold horizontalIntegral
  congr 1
  funext τ
  rw [hP]

private theorem segTerm_vert (φ : ℂ → ℝ) (s : Fin 15) (hv : segVert s = true) :
    segTerm φ k ξ s = (segSign s : ℝ) * ∫ τ in (segLo s : ℝ)..(segLo s : ℝ) + segLen s,
      φ ⟨segLine s, τ⟩ * segPoly k ξ s ((τ - segLo s) / segLen s) := by
  simp [segTerm, segPt, hv]

private theorem segTerm_horiz (φ : ℂ → ℝ) (s : Fin 15) (hv : segVert s = false) :
    segTerm φ k ξ s = (segSign s : ℝ) * ∫ τ in (segLo s : ℝ)..(segLo s : ℝ) + segLen s,
      φ ⟨τ, segLine s⟩ * segPoly k ξ s ((τ - segLo s) / segLen s) := by
  simp [segTerm, segPt, hv]

/-! ### The fifteen segments -/

private theorem cf (i : Cell) : Continuous (cellField k ξ i) := continuous_cellField k ξ i

section Segments

variable (φ : ℂ → ℝ) (hφ : Continuous φ)
include hφ

local notation "F" => cellField k ξ

theorem segTerm_0 : segTerm φ k ξ 0 =
    verticalIntegral φ (F 0) 1 0 (1 / 2) - verticalIntegral φ (F 1) 1 0 (1 / 2) := by
  rw [segTerm_vert φ 0 rfl]
  have h := vert_sub φ hφ (cf (k := k) (ξ := ξ) 0) (cf (k := k) (ξ := ξ) 1) 1 0 (1 / 2)
    (fun τ => segPoly k ξ 0 ((τ - 0) / (1 / 2))) fun τ => by
      show segPoly k ξ 0 ((τ - 0) / (1 / 2)) = _
      simp only [segPoly, segRow, Matrix.cons_val_zero]
      rw [vface_tie k ξ 0 1 (by norm_num) (by norm_num)]
      simp only [cellField, locX, locY, square, rk, Matrix.cons_val]
      norm_num
      congr 1; ring
  simp only [segSign, segLine, segLo, segLen, Matrix.cons_val]
  norm_num at h ⊢
  exact h

theorem segTerm_1 : segTerm φ k ξ 1 =
    verticalIntegral φ (F 0) 1 (1 / 2) 1 - verticalIntegral φ (F 4) 1 (1 / 2) 1 := by
  rw [segTerm_vert φ 1 rfl]
  have h := vert_sub φ hφ (cf (k := k) (ξ := ξ) 0) (cf (k := k) (ξ := ξ) 4) 1 (1 / 2) 1
    (fun τ => segPoly k ξ 1 ((τ - (1 / 2)) / (1 / 2))) fun τ => by
      show segPoly k ξ 1 ((τ - (1 / 2)) / (1 / 2)) = _
      simp only [segPoly, segRow, Matrix.cons_val]
      rw [vface_tie k ξ 1 2 (by norm_num) (by norm_num)]
      simp only [cellField, locX, locY, square, rk, Matrix.cons_val]
      norm_num
      congr 1; ring
  simp only [segSign, segLine, segLo, segLen, Matrix.cons_val]
  norm_num at h ⊢
  exact h

theorem segTerm_2 : segTerm φ k ξ 2 =
    verticalIntegral φ (F 1) (3 / 2) 0 (1 / 2) - verticalIntegral φ (F 2) (3 / 2) 0 (1 / 2) := by
  rw [segTerm_vert φ 2 rfl]
  have h := vert_sub φ hφ (cf (k := k) (ξ := ξ) 1) (cf (k := k) (ξ := ξ) 2) (3 / 2) 0 (1 / 2)
    (fun τ => segPoly k ξ 2 ((τ - (0)) / (1 / 2))) fun τ => by
      show segPoly k ξ 2 ((τ - (0)) / (1 / 2)) = _
      simp only [segPoly, segRow, Matrix.cons_val]
      rw [vface_none k ξ 1 3 (by norm_num) (by norm_num) (by norm_num)]
      simp only [cellField, locX, locY, square, rk, Matrix.cons_val]
      norm_num
  simp only [segSign, segLine, segLo, segLen, Matrix.cons_val]
  norm_num at h ⊢
  exact h

theorem segTerm_3 : segTerm φ k ξ 3 =
    verticalIntegral φ (F 4) (3 / 2) (1 / 2) 1 - verticalIntegral φ (F 3) (3 / 2) (1 / 2) 1 := by
  rw [segTerm_vert φ 3 rfl]
  have h := vert_sub φ hφ (cf (k := k) (ξ := ξ) 4) (cf (k := k) (ξ := ξ) 3) (3 / 2) (1 / 2) 1
    (fun τ => segPoly k ξ 3 ((τ - (1 / 2)) / (1 / 2))) fun τ => by
      show segPoly k ξ 3 ((τ - (1 / 2)) / (1 / 2)) = _
      simp only [segPoly, segRow, Matrix.cons_val]
      rw [vface_none k ξ 2 4 (by norm_num) (by norm_num) (by norm_num)]
      simp only [cellField, locX, locY, square, rk, Matrix.cons_val]
      norm_num
  simp only [segSign, segLine, segLo, segLen, Matrix.cons_val]
  norm_num at h ⊢
  exact h

theorem segTerm_4 : segTerm φ k ξ 4 =
    horizontalIntegral φ (F 1) (1 / 2) 1 (3 / 2) -
      horizontalIntegral φ (F 4) (1 / 2) 1 (3 / 2) := by
  rw [segTerm_horiz φ 4 rfl]
  have h := horiz_sub φ hφ (cf (k := k) (ξ := ξ) 1) (cf (k := k) (ξ := ξ) 4) (1 / 2) 1 (3 / 2)
    (fun τ => segPoly k ξ 4 ((τ - (1)) / (1 / 2))) fun τ => by
      show segPoly k ξ 4 ((τ - (1)) / (1 / 2)) = _
      simp only [segPoly, segRow, Matrix.cons_val]
      rw [hface k ξ 1 2 (by norm_num) (by norm_num) (by norm_num)]
      simp only [cellField, locX, locY, square, rk, Matrix.cons_val]
      norm_num
  simp only [segSign, segLine, segLo, segLen, Matrix.cons_val]
  norm_num at h ⊢
  exact h

theorem segTerm_5 : segTerm φ k ξ 5 =
    horizontalIntegral φ (F 2) (1 / 2) (3 / 2) 2 -
      horizontalIntegral φ (F 3) (1 / 2) (3 / 2) 2 := by
  rw [segTerm_horiz φ 5 rfl]
  have h := horiz_sub φ hφ (cf (k := k) (ξ := ξ) 2) (cf (k := k) (ξ := ξ) 3) (1 / 2) (3 / 2) 2
    (fun τ => segPoly k ξ 5 ((τ - (3 / 2)) / (1 / 2))) fun τ => by
      show segPoly k ξ 5 ((τ - (3 / 2)) / (1 / 2)) = _
      simp only [segPoly, segRow, Matrix.cons_val]
      rw [hface k ξ 3 4 (by norm_num) (by norm_num) (by norm_num)]
      simp only [cellField, locX, locY, square, rk, Matrix.cons_val]
      norm_num
  simp only [segSign, segLine, segLo, segLen, Matrix.cons_val]
  norm_num at h ⊢
  exact h

end Segments

section Exterior

variable (φ : ℂ → ℝ)

local notation "F" => cellField k ξ

theorem segTerm_6 : segTerm φ k ξ 6 = -verticalIntegral φ (F 0) 0 0 1 := by
  rw [segTerm_vert φ 6 rfl]
  have h := vert_one φ (G := F 0) 0 0 1
    (fun τ => segPoly k ξ 6 ((τ - (0)) / (1))) fun τ => by
      show segPoly k ξ 6 ((τ - (0)) / (1)) = _
      simp only [segPoly, segRow, Matrix.cons_val]
      rw [west_face k ξ 0 (by norm_num)]
      simp only [cellField, locX, locY, square, rk, Matrix.cons_val]
      norm_num
  simp only [segSign, segLine, segLo, segLen, Matrix.cons_val]
  norm_num at h ⊢
  linarith

theorem segTerm_7 : segTerm φ k ξ 7 = verticalIntegral φ (F 2) 2 0 (1 / 2) := by
  rw [segTerm_vert φ 7 rfl]
  have h := vert_one φ (G := F 2) 2 0 (1 / 2)
    (fun τ => segPoly k ξ 7 ((τ - (0)) / (1 / 2))) fun τ => by
      show segPoly k ξ 7 ((τ - (0)) / (1 / 2)) = _
      simp only [segPoly, segRow, Matrix.cons_val]
      rw [east_face k ξ 3 (by norm_num)]
      simp only [cellField, locX, locY, square, rk, Matrix.cons_val]
      norm_num
  simp only [segSign, segLine, segLo, segLen, Matrix.cons_val]
  norm_num at h ⊢
  linarith

theorem segTerm_8 : segTerm φ k ξ 8 = verticalIntegral φ (F 3) 2 (1 / 2) 1 := by
  rw [segTerm_vert φ 8 rfl]
  have h := vert_one φ (G := F 3) 2 (1 / 2) 1
    (fun τ => segPoly k ξ 8 ((τ - (1 / 2)) / (1 / 2))) fun τ => by
      show segPoly k ξ 8 ((τ - (1 / 2)) / (1 / 2)) = _
      simp only [segPoly, segRow, Matrix.cons_val]
      rw [east_face k ξ 4 (by norm_num)]
      simp only [cellField, locX, locY, square, rk, Matrix.cons_val]
      norm_num
  simp only [segSign, segLine, segLo, segLen, Matrix.cons_val]
  norm_num at h ⊢
  linarith

theorem segTerm_9 : segTerm φ k ξ 9 = -horizontalIntegral φ (F 0) 0 0 1 := by
  rw [segTerm_horiz φ 9 rfl]
  have h := horiz_one φ (G := F 0) 0 0 1
    (fun τ => segPoly k ξ 9 ((τ - (0)) / (1))) fun τ => by
      show segPoly k ξ 9 ((τ - (0)) / (1)) = _
      simp only [segPoly, segRow, Matrix.cons_val]
      rw [south_face k ξ 0 (by norm_num)]
      simp only [cellField, locX, locY, square, rk, Matrix.cons_val]
      norm_num
  simp only [segSign, segLine, segLo, segLen, Matrix.cons_val]
  norm_num at h ⊢
  linarith

theorem segTerm_10 : segTerm φ k ξ 10 = -horizontalIntegral φ (F 1) 0 1 (3 / 2) := by
  rw [segTerm_horiz φ 10 rfl]
  have h := horiz_one φ (G := F 1) 0 1 (3 / 2)
    (fun τ => segPoly k ξ 10 ((τ - (1)) / (1 / 2))) fun τ => by
      show segPoly k ξ 10 ((τ - (1)) / (1 / 2)) = _
      simp only [segPoly, segRow, Matrix.cons_val]
      rw [south_face k ξ 1 (by norm_num)]
      simp only [cellField, locX, locY, square, rk, Matrix.cons_val]
      norm_num
  simp only [segSign, segLine, segLo, segLen, Matrix.cons_val]
  norm_num at h ⊢
  linarith

theorem segTerm_11 : segTerm φ k ξ 11 = -horizontalIntegral φ (F 2) 0 (3 / 2) 2 := by
  rw [segTerm_horiz φ 11 rfl]
  have h := horiz_one φ (G := F 2) 0 (3 / 2) 2
    (fun τ => segPoly k ξ 11 ((τ - (3 / 2)) / (1 / 2))) fun τ => by
      show segPoly k ξ 11 ((τ - (3 / 2)) / (1 / 2)) = _
      simp only [segPoly, segRow, Matrix.cons_val]
      rw [south_face k ξ 3 (by norm_num)]
      simp only [cellField, locX, locY, square, rk, Matrix.cons_val]
      norm_num
  simp only [segSign, segLine, segLo, segLen, Matrix.cons_val]
  norm_num at h ⊢
  linarith

theorem segTerm_12 : segTerm φ k ξ 12 = horizontalIntegral φ (F 0) 1 0 1 := by
  rw [segTerm_horiz φ 12 rfl]
  have h := horiz_one φ (G := F 0) 1 0 1
    (fun τ => segPoly k ξ 12 ((τ - (0)) / (1))) fun τ => by
      show segPoly k ξ 12 ((τ - (0)) / (1)) = _
      simp only [segPoly, segRow, Matrix.cons_val]
      rw [north_face k ξ 0 (by norm_num)]
      simp only [cellField, locX, locY, square, rk, Matrix.cons_val]
      norm_num
  simp only [segSign, segLine, segLo, segLen, Matrix.cons_val]
  norm_num at h ⊢
  linarith

theorem segTerm_13 : segTerm φ k ξ 13 = horizontalIntegral φ (F 4) 1 1 (3 / 2) := by
  rw [segTerm_horiz φ 13 rfl]
  have h := horiz_one φ (G := F 4) 1 1 (3 / 2)
    (fun τ => segPoly k ξ 13 ((τ - (1)) / (1 / 2))) fun τ => by
      show segPoly k ξ 13 ((τ - (1)) / (1 / 2)) = _
      simp only [segPoly, segRow, Matrix.cons_val]
      rw [north_face k ξ 2 (by norm_num)]
      simp only [cellField, locX, locY, square, rk, Matrix.cons_val]
      norm_num
  simp only [segSign, segLine, segLo, segLen, Matrix.cons_val]
  norm_num at h ⊢
  linarith

theorem segTerm_14 : segTerm φ k ξ 14 = horizontalIntegral φ (F 3) 1 (3 / 2) 2 := by
  rw [segTerm_horiz φ 14 rfl]
  have h := horiz_one φ (G := F 3) 1 (3 / 2) 2
    (fun τ => segPoly k ξ 14 ((τ - (3 / 2)) / (1 / 2))) fun τ => by
      show segPoly k ξ 14 ((τ - (3 / 2)) / (1 / 2)) = _
      simp only [segPoly, segRow, Matrix.cons_val]
      rw [north_face k ξ 4 (by norm_num)]
      simp only [cellField, locX, locY, square, rk, Matrix.cons_val]
      norm_num
  simp only [segSign, segLine, segLo, segLen, Matrix.cons_val]
  norm_num at h ⊢
  linarith

end Exterior

/-! ### The analytic patch Green identity -/

variable (k ξ) in
/-- Analytic patch Green identity, segment form: for every `k`, every padded `ξ` and every
globally `C¹` scalar `φ`, the pairing of `evalRTk k ξ` with the gradient field of `φ` is the signed
segment work `segTotal φ k ξ` minus the cell integrals of the divergence polynomial against `φ`. -/
theorem weak_pairing_segments (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ) :
    inner ℝ (RectangularSweep.RT0Weak.gradientField φ hφ) (evalRTk k ξ) =
      segTotal φ k ξ -
        ∑ i, ∫ z in (square i).cell, divPoly k ξ (rk i) (locX i z) (locY i z) * φ z := by
  rw [inner_gradientField_evalRTk]
  have hc : ∀ i, ∫ z in (square i).cell, dot (gradient φ z) (cellField k ξ i z) =
      ((verticalIntegral φ (cellField k ξ i) (square i).right (square i).bottom (square i).top -
          verticalIntegral φ (cellField k ξ i) (square i).left (square i).bottom (square i).top) +
        (horizontalIntegral φ (cellField k ξ i) (square i).top (square i).left (square i).right -
          horizontalIntegral φ (cellField k ξ i) (square i).bottom (square i).left
            (square i).right)) -
      ∫ z in (square i).cell, divPoly k ξ (rk i) (locX i z) (locY i z) * φ z := by
    intro i
    rw [cell_green_C1 (square i) (contDiff_cellField k ξ i) hφ]
    simp only [planarDivergence_cellField]
  simp only [hc, Finset.sum_sub_distrib]
  congr 1
  have hφc := hφ.continuous
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun y : ℝ => φ ⟨1, y⟩ * (cellField k ξ 0 ⟨1, y⟩).re)
      volume a b := fun a b =>
    ((hφc.comp (continuous_vline 1)).mul
      (Complex.continuous_re.comp ((continuous_cellField k ξ 0).comp (continuous_vline 1)))
      ).intervalIntegrable a b
  have hsplit : verticalIntegral φ (cellField k ξ 0) 1 0 1 =
      verticalIntegral φ (cellField k ξ 0) 1 0 (1 / 2) +
        verticalIntegral φ (cellField k ξ 0) 1 (1 / 2) 1 := by
    unfold verticalIntegral
    rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
  rw [Fin.sum_univ_five, segTotal, segTerm_0 φ hφc, segTerm_1 φ hφc, segTerm_2 φ hφc,
    segTerm_3 φ hφc, segTerm_4 φ hφc, segTerm_5 φ hφc, segTerm_6 φ, segTerm_7 φ, segTerm_8 φ,
    segTerm_9 φ, segTerm_10 φ, segTerm_11 φ, segTerm_12 φ, segTerm_13 φ, segTerm_14 φ]
  simp only [square, Square.right, Square.top, Matrix.cons_val]
  norm_num
  linarith [hsplit]

/-! ### Native rows -/

variable (k ξ) in
theorem rowValue_eq_zero_of_native (hξ : ξ ∈ nativeKernel five k) (row : Row)
    (hrow : row ∈ padRows five.rects.length k ++ nativeRows five k) :
    rowValue five k row ξ = 0 := by
  have h : ξ ∈ LinearMap.ker (padded five k (nativeRows five k)).mulVecLin := hξ
  rw [ker_padded] at h
  exact (mem_ker_listMatrix_iff _ _ _ _).mp h row hrow

theorem div_mem_nativeRows (r a b : ℕ) (hr : r < 5) (ha : a < k + 1) (hb : b < k + 1) :
    Row.div r a b ∈ nativeRows five k := by
  simp only [nativeRows, divRows, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_range]
  exact Or.inl (Or.inl (Or.inl ⟨r, by simpa [five] using hr, a, ha, b, hb, rfl⟩))

theorem segRow_mem_nativeRows (s : Fin 15) (m : ℕ) (hm : m < k + 1) :
    segRow s m ∈ nativeRows five k := by
  have hm' : m ≤ k := by omega
  fin_cases s <;>
    simp [segRow, nativeRows, vtraceRows, htraceRows, normalRows, five, hm']

variable (k ξ) in
theorem fc_padA' (hξ : ξ ∈ rtSpace five k) (r a : ℕ) : fc ξ r 0 a (k + 1) = 0 := by
  by_cases h : r < 5 ∧ a < k + 2
  · exact fc_padA k ξ hξ r a h.1 h.2
  · exact fc_eq_zero ξ r 0 a (k + 1) fun h' => h ⟨h'.1, h'.2.2.1⟩

variable (k ξ) in
theorem fc_padB' (hξ : ξ ∈ rtSpace five k) (r b : ℕ) : fc ξ r 1 (k + 1) b = 0 := by
  by_cases h : r < 5 ∧ b < k + 2
  · exact fc_padB k ξ hξ r b h.1 h.2
  · exact fc_eq_zero ξ r 1 (k + 1) b fun h' => h ⟨h'.1, h'.2.2.2⟩

variable (k ξ) in
/-- The top-degree segment rows vanish on `rtSpace five k`. -/
theorem segRow_top (hξ : ξ ∈ rtSpace five k) (s : Fin 15) :
    rowValue five k (segRow s (k + 1)) ξ = 0 := by
  have hv : ∀ (L R : ℕ) (half : Option ℕ), L < 5 → R < 5 → L ≠ R →
      rowValue five k (.vtrace L R half 0 (k + 1)) ξ = 0 := by
    intro L R half hL hR hLR
    rw [rowValue_vtrace k L R half (k + 1) hL hR hLR (by omega), fc_padA' k ξ hξ, sub_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    rcases Nat.lt_or_ge b (k + 1) with h | h
    · have : tieCoeff half b (k + 1) = 0 := by
        cases half <;> simp [tieCoeff] <;> omega
      rw [this, mul_zero]
    · have hb' : b = k + 1 := by have := Finset.mem_range.mp hb; omega
      subst hb'
      rw [Finset.sum_eq_zero (fun a _ => fc_padA' k ξ hξ L a), zero_mul]
  have hh : ∀ (B A : ℕ), B < 5 → A < 5 → B ≠ A →
      rowValue five k (.htrace B A 1 (k + 1)) ξ = 0 := by
    intro B A hB hA hBA
    rw [rowValue_htrace k B A (k + 1) hB hA hBA (by omega), fc_padB' k ξ hξ,
      Finset.sum_eq_zero (fun b _ => fc_padB' k ξ hξ B b), sub_zero]
  have hn : ∀ (r : ℕ) (side : Side), r < 5 → rowValue five k (.normal r side (k + 1)) ξ = 0 := by
    intro r side hr
    rw [rowValue_normal k r (k + 1) side hr (by omega)]
    cases side
    · exact fc_padA' k ξ hξ r 0
    · exact Finset.sum_eq_zero fun a _ => fc_padA' k ξ hξ r a
    · exact fc_padB' k ξ hξ r 0
    · exact Finset.sum_eq_zero fun b _ => fc_padB' k ξ hξ r b
  fin_cases s <;> simp only [segRow]
  · exact hv 0 1 (some 0) (by norm_num) (by norm_num) (by norm_num)
  · exact hv 0 2 (some 1) (by norm_num) (by norm_num) (by norm_num)
  · exact hv 1 3 none (by norm_num) (by norm_num) (by norm_num)
  · exact hv 2 4 none (by norm_num) (by norm_num) (by norm_num)
  · exact hh 1 2 (by norm_num) (by norm_num) (by norm_num)
  · exact hh 3 4 (by norm_num) (by norm_num) (by norm_num)
  · exact hn 0 .west (by norm_num)
  · exact hn 3 .east (by norm_num)
  · exact hn 4 .east (by norm_num)
  · exact hn 0 .south (by norm_num)
  · exact hn 1 .south (by norm_num)
  · exact hn 3 .south (by norm_num)
  · exact hn 0 .north (by norm_num)
  · exact hn 2 .north (by norm_num)
  · exact hn 4 .north (by norm_num)

variable (k ξ) in
/-- On `nativeKernel five k` every segment polynomial vanishes. -/
theorem segPoly_eq_zero_of_native (hξ : ξ ∈ nativeKernel five k) (s : Fin 15) (t : ℝ) :
    segPoly k ξ s t = 0 := by
  have hrt : ξ ∈ rtSpace five k := padded_le_rtSpace five k _ hξ
  refine Finset.sum_eq_zero fun m hm => ?_
  rcases Nat.lt_or_ge m (k + 1) with h | h
  · rw [rowValue_eq_zero_of_native k ξ hξ _ (List.mem_append_right _
      (segRow_mem_nativeRows s m h)), Rat.cast_zero, zero_mul]
  · have hm' : m = k + 1 := by have := Finset.mem_range.mp hm; omega
    rw [hm', segRow_top k ξ hrt s, Rat.cast_zero, zero_mul]

variable (k ξ) in
/-- On `rtSpace five k`, zero divergence rows give zero divergence coefficients of degree at most
`k+1` in each variable. -/
theorem divC_eq_zero_of_rows (hrt : ξ ∈ rtSpace five k)
    (hdiv : ∀ r a b, r < 5 → a < k + 1 → b < k + 1 → rowValue five k (.div r a b) ξ = 0)
    (r : ℕ) (hr : r < 5) (a b : ℕ) (ha : a < k + 2) (hb : b < k + 2) :
    divC (five.hx r) (five.hy r) (fun a b => fc ξ r 0 a b) (fun a b => fc ξ r 1 a b) a b = 0 := by
  by_cases hab : a < k + 1 ∧ b < k + 1
  · rw [← rowValue_div k r a b hr hab.1 hab.2]
    exact hdiv r a b hr hab.1 hab.2
  · simp only [divC]
    rcases not_and_or.mp hab with h | h
    · have hak : a = k + 1 := by omega
      subst hak
      rw [fc_eq_zero ξ r 0 (k + 1 + 1) b (by omega), fc_padB' k ξ hrt]
      ring
    · have hbk : b = k + 1 := by omega
      subst hbk
      rw [fc_padA' k ξ hrt, fc_eq_zero ξ r 1 a (k + 1 + 1) (by omega)]
      ring

variable (k ξ) in
/-- On `nativeKernel five k` every divergence polynomial vanishes. -/
theorem divPoly_eq_zero_of_native (hξ : ξ ∈ nativeKernel five k) (r : ℕ) (hr : r < 5)
    (X Y : ℝ) : divPoly k ξ r X Y = 0 := by
  have hrt : ξ ∈ rtSpace five k := padded_le_rtSpace five k _ hξ
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
  rw [divC_eq_zero_of_rows k ξ hrt (fun r a b hr ha hb => rowValue_eq_zero_of_native k ξ hξ _
      (List.mem_append_right _ (div_mem_nativeRows r a b hr ha hb))) r hr a b
    (Finset.mem_range.mp ha) (Finset.mem_range.mp hb), Rat.cast_zero, zero_mul, zero_mul]

/-- Order-k flux conformity, defects to weak kernel: for every `k`, the evaluation of every field
of `nativeKernel five k` (zero padding, divergence, tied interior normal jumps and exterior
normals) has zero pairing with the gradient field of every globally `C¹` scalar. -/
theorem nativeKernel_le_weakKernel (k : ℕ) {ξ : Fin (fieldSize five.rects.length k) → ℚ}
    (hξ : ξ ∈ nativeKernel five k) : evalRTk k ξ ∈ RectangularSweep.RT0Weak.weakKernel := by
  rw [RectangularSweep.RT0Weak.weakKernel_iff]
  intro φ hφ
  rw [weak_pairing_segments k ξ φ hφ]
  have hseg : ∀ s : Fin 15, segTerm φ k ξ s = 0 := fun s => by
    simp [segTerm, segPoly_eq_zero_of_native k ξ hξ]
  have hdiv : ∀ i : Cell, (∫ z in (square i).cell,
      divPoly k ξ (rk i) (locX i z) (locY i z) * φ z) = 0 := fun i => by
    simp [divPoly_eq_zero_of_native k ξ hξ (rk i) (rk_lt i)]
  simp only [segTotal, hseg, hdiv, Finset.sum_const_zero]
  norm_num

end

end Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic
