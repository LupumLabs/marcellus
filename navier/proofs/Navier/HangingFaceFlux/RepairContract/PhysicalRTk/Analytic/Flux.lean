import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic.Faces
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic.Bubble

/-! Order-k flux conformity on the five-cell patch: the weak kernel detects every native row.

The tests are globally `C¹` tensor products of squared bubbles (`bubble_contDiff`). A cell test
(`cellTest`) is a bubble on each side of one cell times a reference monomial; a segment test
(`segTest`) is a bump of half width `1/4` across one native segment times a bubble along it.
Through `weak_pairing_segments` a cell test pairs to minus the cell side to the tenth times the
tensor bubble moment form of the divergence coefficients (`pairing_cellTest`), and, once the
divergence polynomials vanish, a segment test pairs to `segSign s * (1/256)`, with
`segSign s ∈ {1, -1}`, times the segment length to the fifth times the bubble moment form of the
segment row values (`pairing_segTest`). Both forms are injective (`bubbleMoment_injective₂`,
`bubbleMoment_injective`), and the cell sides and segment lengths are positive (`Square.side_pos`,
`segLen_pos`), so every divergence coefficient and every segment row value of degree at most
`k+1` vanishes; the padding then vanishes too.

`weakKernel_mem_nativeKernel`: for every `k` and every padded coefficient vector `ξ`, if
`evalRTk k ξ` lies in the weak kernel then `ξ ∈ nativeKernel five k`. With
`nativeKernel_le_weakKernel`, `nativeKernel_iff` identifies `nativeKernel five k` with the padded
vectors whose evaluation lies in the weak kernel, and `nativeKernel_iff_rtSpace` with the fields of
`rtSpace five k` whose evaluation lies in it.

Controls: `exterior_tests_needed` (the explicit witnesses without the exterior segment tests
detect less: the cell tests and the six interior segment tests vanish on `interiorKernel k`, which
has dimension `9` at `k = 0` against `1` for `nativeKernel five 0`);
`exterior_rows_needed` and `tie_needed` (dropping the exterior rows, or matching the coarse face
by whole-edge moments, admits fields outside the weak kernel). -/

open MeasureTheory Set Finset Polynomial

namespace Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic

open RectangularSweep (Cell Broken)
open RectangularSweep.Reflection (V square)
open FrozenTrace (Square gradient dot verticalIntegral horizontalIntegral)

noncomputable section

/-! ### Bubble moments on an interval -/

/-- `((t - l)/h)ⁱ` as a polynomial. -/
def testPoly (l h : ℝ) (i : ℕ) : ℝ[X] := (C h⁻¹ * (X - C l)) ^ i

theorem eval_testPoly (l h t : ℝ) (i : ℕ) : (testPoly l h i).eval t = ((t - l) / h) ^ i := by
  simp [testPoly, div_eq_inv_mul]

/-- The bubble moment on `[l, l+h]`, `h > 0`. -/
theorem bubble_moment {l h : ℝ} (hh : 0 < h) (i n : ℕ) :
    ∫ τ in l..l + h, bubble l (l + h) (testPoly l h i) τ * ((τ - l) / h) ^ n =
      h ^ 5 * bubbleMoment (n + i) := by
  have hle : l ≤ l + h := by linarith
  set G : ℝ → ℝ := fun t => h ^ 4 * (t ^ (n + i) * (t ^ 2 * (1 - t) ^ 2)) with hG
  have h1 : ∫ τ in l..l + h, bubble l (l + h) (testPoly l h i) τ * ((τ - l) / h) ^ n =
      ∫ τ in l..l + h, G (τ / h - l / h) := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [Set.uIcc_of_le hle] at hτ
    simp only [bubble_eq_piece _ hτ, bubblePiece, eval_testPoly, hG]
    have hh0 : h ≠ 0 := hh.ne'
    obtain ⟨t, rfl⟩ : ∃ t, τ = l + h * t := ⟨(τ - l) / h, by field_simp; ring⟩
    have e1 : (l + h * t - l) / h = t := by field_simp; ring
    have e2 : (l + h * t) / h - l / h = t := by field_simp; ring
    rw [e1, e2]
    ring
  rw [h1, intervalIntegral.integral_comp_div_sub G hh.ne' (l / h)]
  have hb0 : l / h - l / h = 0 := sub_self _
  have hb1 : (l + h) / h - l / h = 1 := by field_simp; ring
  rw [hb0, hb1, smul_eq_mul, hG, intervalIntegral.integral_const_mul]
  unfold bubbleMoment
  ring

theorem integral_bubble_mul_eq_zero {l u a w : ℝ} (q : ℝ[X]) (P : ℝ → ℝ) (hw : 0 ≤ w)
    (h : a + w ≤ l ∨ u ≤ a) : ∫ τ in a..a + w, bubble l u q τ * P τ = 0 := by
  have hz : ∀ τ ∈ uIcc a (a + w), bubble l u q τ * P τ = 0 := by
    intro τ hτ
    rw [Set.uIcc_of_le (by linarith)] at hτ
    rw [bubble_eq_zero q (h.imp (fun h' => by linarith [hτ.2]) (fun h' => by linarith [hτ.1])),
      zero_mul]
  rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]

/-! ### Tests -/

/-- The bump of half width `1/4` around `c`. -/
def bump (c : ℝ) : ℝ → ℝ := bubble (c - 1 / 4) (c + 1 / 4) 1

theorem bump_self (c : ℝ) : bump c c = 1 / 256 := by
  rw [bump, bubble_eq_piece _ ⟨by linarith, by linarith⟩, bubblePiece]
  norm_num

/-- The test of segment `s` of degree `m`: a bump across the segment times a bubble along it. -/
def segTest (s : Fin 15) (m : ℕ) : ℂ → ℝ :=
  if segVert s then
    PhysicalRT0.tensor (bump (segLine s))
      (bubble (segLo s) ((segLo s : ℝ) + segLen s) (testPoly (segLo s) (segLen s) m))
  else
    PhysicalRT0.tensor
      (bubble (segLo s) ((segLo s : ℝ) + segLen s) (testPoly (segLo s) (segLen s) m))
      (bump (segLine s))

theorem segTest_contDiff (s : Fin 15) (m : ℕ) : ContDiff ℝ 1 (segTest s m) := by
  unfold segTest bump
  split_ifs <;> exact PhysicalRT0.tensor_smooth (bubble_contDiff _ _ _) (bubble_contDiff _ _ _)

/-- The test of sweep cell `i` of degree `(a, b)`: a bubble on each side times the reference
monomial `XᵃYᵇ`. -/
def cellTest (i : Cell) (a b : ℕ) : ℂ → ℝ :=
  PhysicalRT0.tensor
    (bubble (square i).left (square i).right (testPoly (square i).left (square i).side a))
    (bubble (square i).bottom (square i).top (testPoly (square i).bottom (square i).side b))

theorem cellTest_contDiff (i : Cell) (a b : ℕ) : ContDiff ℝ 1 (cellTest i a b) :=
  PhysicalRT0.tensor_smooth (bubble_contDiff _ _ _) (bubble_contDiff _ _ _)

/-! ### Segment works of tensor tests -/

variable {k : ℕ} {ξ : Fin (fieldSize five.rects.length k) → ℚ}

theorem segTerm_tensor_vert (f g : ℝ → ℝ) (s : Fin 15) (hv : segVert s = true) :
    segTerm (PhysicalRT0.tensor f g) k ξ s = (segSign s : ℝ) * (f (segLine s) *
      ∫ τ in (segLo s : ℝ)..(segLo s : ℝ) + segLen s,
        g τ * segPoly k ξ s ((τ - segLo s) / segLen s)) := by
  simp only [segTerm, segPt, hv, if_true, PhysicalRT0.tensor]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext τ
  ring

theorem segTerm_tensor_horiz (f g : ℝ → ℝ) (s : Fin 15) (hv : segVert s = false) :
    segTerm (PhysicalRT0.tensor f g) k ξ s = (segSign s : ℝ) * (g (segLine s) *
      ∫ τ in (segLo s : ℝ)..(segLo s : ℝ) + segLen s,
        f τ * segPoly k ξ s ((τ - segLo s) / segLen s)) := by
  simp only [segTerm, segPt, hv, Bool.false_eq_true, if_false, PhysicalRT0.tensor]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext τ
  ring

/-- Every segment has positive length. -/
theorem segLen_pos (s : Fin 15) : 0 < segLen s := by
  fin_cases s <;> simp [segLen]

/-- `x` lies outside the open interval `(l, u)`. -/
def Out (x l u : ℚ) : Prop := x ≤ l ∨ u ≤ x

/-- `[a, a + w]` meets the open interval `(l, u)` in no point. -/
def Disj (a w l u : ℚ) : Prop := a + w ≤ l ∨ u ≤ a

instance (x l u : ℚ) : Decidable (Out x l u) := inferInstanceAs (Decidable (_ ∨ _))
instance (a w l u : ℚ) : Decidable (Disj a w l u) := inferInstanceAs (Decidable (_ ∨ _))

/-- The test of segment `s` vanishes on segment `s'`: the transverse factor is zero on the line of
`s'`, or the tangential factor integrates to zero over it. -/
def TestVanish (s s' : Fin 15) : Prop :=
  if segVert s = segVert s' then
    Out (segLine s') (segLine s - 1 / 4) (segLine s + 1 / 4) ∨
      Disj (segLo s') (segLen s') (segLo s) (segLo s + segLen s)
  else
    Out (segLine s') (segLo s) (segLo s + segLen s) ∨
      Disj (segLo s') (segLen s') (segLine s - 1 / 4) (segLine s + 1 / 4)

instance (s s' : Fin 15) : Decidable (TestVanish s s') := by
  unfold TestVanish; infer_instance

theorem testVanish_of_ne : ∀ s s' : Fin 15, s ≠ s' → TestVanish s s' := by
  decide +kernel

private theorem out_cast {x l u : ℚ} (h : Out x l u) : (x : ℝ) ≤ l ∨ (u : ℝ) ≤ x :=
  h.imp (fun h => by exact_mod_cast h) (fun h => by exact_mod_cast h)

private theorem disj_cast {a w l u : ℚ} (h : Disj a w l u) : (a : ℝ) + w ≤ l ∨ (u : ℝ) ≤ a :=
  h.imp (fun h => by exact_mod_cast h) (fun h => by exact_mod_cast h)

theorem segTerm_segTest_eq_zero (s s' : Fin 15) (h : TestVanish s s') (m : ℕ) :
    segTerm (segTest s m) k ξ s' = 0 := by
  have hw : (0 : ℝ) ≤ segLen s' := by exact_mod_cast (segLen_pos s').le
  unfold TestVanish at h
  unfold segTest
  cases hs : segVert s <;> cases hs' : segVert s' <;> simp only [hs, hs'] at h ⊢ <;>
    simp only [Bool.false_eq_true, if_false, if_true] at h ⊢
  · rw [segTerm_tensor_horiz _ _ s' hs']
    rcases h with h | h
    · rw [show bump (segLine s) (segLine s') = 0 from bubble_eq_zero 1 (by
        have := out_cast h; push_cast at this; exact this)]
      ring
    · unfold bump
      rw [integral_bubble_mul_eq_zero _ _ hw
        (by have := disj_cast h; push_cast at this; exact this)]
      ring
  · rw [segTerm_tensor_vert _ _ s' hs']
    rcases h with h | h
    · rw [show bubble (segLo s) ((segLo s : ℝ) + segLen s) (testPoly (segLo s) (segLen s) m)
          (segLine s') = 0 from bubble_eq_zero _ (by
        have := out_cast h; push_cast at this; exact this)]
      ring
    · unfold bump
      rw [integral_bubble_mul_eq_zero _ _ hw
        (by have := disj_cast h; push_cast at this; exact this)]
      ring
  · rw [segTerm_tensor_horiz _ _ s' hs']
    rcases h with h | h
    · rw [show bubble (segLo s) ((segLo s : ℝ) + segLen s) (testPoly (segLo s) (segLen s) m)
          (segLine s') = 0 from bubble_eq_zero _ (by
        have := out_cast h; push_cast at this; exact this)]
      ring
    · unfold bump
      rw [integral_bubble_mul_eq_zero _ _ hw
        (by have := disj_cast h; push_cast at this; exact this)]
      ring
  · rw [segTerm_tensor_vert _ _ s' hs']
    rcases h with h | h
    · rw [show bump (segLine s) (segLine s') = 0 from bubble_eq_zero 1 (by
        have := out_cast h; push_cast at this; exact this)]
      ring
    · unfold bump
      rw [integral_bubble_mul_eq_zero _ _ hw
        (by have := disj_cast h; push_cast at this; exact this)]
      ring

variable (k ξ) in
/-- Of the fifteen segment works of a segment test, all but the one on its own segment vanish. -/
theorem segTotal_segTest (s : Fin 15) (m : ℕ) :
    segTotal (segTest s m) k ξ = segTerm (segTest s m) k ξ s := by
  have z : ∀ s', s' ≠ s → segTerm (segTest s m) k ξ s' = 0 := fun s' h =>
    segTerm_segTest_eq_zero s s' (testVanish_of_ne s s' (Ne.symm h)) m
  fin_cases s <;> simp (disch := decide) only [segTotal, z, add_zero, zero_add] <;> rfl

variable (k ξ) in
theorem segTerm_segTest_self (s : Fin 15) (m : ℕ) :
    segTerm (segTest s m) k ξ s = (segSign s : ℝ) * (1 / 256 * (segLen s : ℝ) ^ 5 *
      ∑ n ∈ range (k + 2), (rowValue five k (segRow s n) ξ : ℝ) * bubbleMoment (n + m)) := by
  have hlen : (0 : ℝ) < segLen s := by exact_mod_cast segLen_pos s
  have hb : Continuous (bubble (segLo s) ((segLo s : ℝ) + segLen s)
      (testPoly (segLo s) (segLen s) m)) := (bubble_contDiff _ _ _).continuous
  have hint : (∫ τ in (segLo s : ℝ)..(segLo s : ℝ) + segLen s,
      bubble (segLo s) ((segLo s : ℝ) + segLen s) (testPoly (segLo s) (segLen s) m) τ *
        segPoly k ξ s ((τ - segLo s) / segLen s)) = (segLen s : ℝ) ^ 5 *
      ∑ n ∈ range (k + 2), (rowValue five k (segRow s n) ξ : ℝ) * bubbleMoment (n + m) := by
    unfold segPoly
    simp_rw [Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum fun n _ => ?_]
    swap
    · exact (hb.mul (continuous_const.mul
        (((continuous_id.sub continuous_const).div_const _).pow n))).intervalIntegrable _ _
    refine Finset.sum_congr rfl fun n _ => ?_
    have e : ∀ τ : ℝ, bubble (segLo s) ((segLo s : ℝ) + segLen s) (testPoly (segLo s) (segLen s) m)
        τ * ((rowValue five k (segRow s n) ξ : ℝ) * ((τ - segLo s) / segLen s) ^ n) =
        (rowValue five k (segRow s n) ξ : ℝ) * (bubble (segLo s) ((segLo s : ℝ) + segLen s)
          (testPoly (segLo s) (segLen s) m) τ * ((τ - segLo s) / segLen s) ^ n) := fun τ => by ring
    simp_rw [e, intervalIntegral.integral_const_mul, bubble_moment hlen]
    ring
  unfold segTest
  cases hv : segVert s
  · simp only [Bool.false_eq_true, if_false]
    rw [segTerm_tensor_horiz _ _ s hv, bump_self, hint]
    ring
  · simp only [if_true]
    rw [segTerm_tensor_vert _ _ s hv, bump_self, hint]
    ring

variable (k ξ) in
/-- Once the divergence polynomials vanish, a segment test of degree `m` pairs with `evalRTk k ξ`
to `segSign s * (1/256)`, with `segSign s ∈ {1, -1}`, times the segment length to the fifth times
the bubble moment form of the row values of the segment. -/
theorem pairing_segTest (s : Fin 15) (m : ℕ)
    (hdiv : ∀ (i : Cell) (X Y : ℝ), divPoly k ξ (rk i) X Y = 0) :
    inner ℝ (RectangularSweep.RT0Weak.gradientField (segTest s m) (segTest_contDiff s m))
        (evalRTk k ξ) = (segSign s : ℝ) * (1 / 256 * (segLen s : ℝ) ^ 5 *
      ∑ n ∈ range (k + 2), (rowValue five k (segRow s n) ξ : ℝ) * bubbleMoment (n + m)) := by
  rw [weak_pairing_segments, segTotal_segTest, segTerm_segTest_self]
  simp [hdiv]

/-! ### Cell tests -/

/-- Cell geometry in `ℚ`: left ends. -/
def cellLeft : Cell → ℚ := ![0, 1, 3/2, 3/2, 1]

/-- Cell geometry in `ℚ`: bottom ends. -/
def cellBottom : Cell → ℚ := ![0, 0, 0, 1/2, 1/2]

/-- Cell geometry in `ℚ`: sides. -/
def cellSide : Cell → ℚ := ![1, 1/2, 1/2, 1/2, 1/2]

theorem square_data (i : Cell) : (square i).left = cellLeft i ∧ (square i).bottom = cellBottom i ∧
    (square i).side = cellSide i := by
  fin_cases i <;> simp [square, cellLeft, cellBottom, cellSide]

/-- The test of cell `i` vanishes on segment `s`. -/
def CellVanish (i : Cell) (s : Fin 15) : Prop :=
  if segVert s then
    Out (segLine s) (cellLeft i) (cellLeft i + cellSide i) ∨
      Disj (segLo s) (segLen s) (cellBottom i) (cellBottom i + cellSide i)
  else
    Out (segLine s) (cellBottom i) (cellBottom i + cellSide i) ∨
      Disj (segLo s) (segLen s) (cellLeft i) (cellLeft i + cellSide i)

instance (i : Cell) (s : Fin 15) : Decidable (CellVanish i s) := by
  unfold CellVanish; infer_instance

theorem cellVanish_all : ∀ (i : Cell) (s : Fin 15), CellVanish i s := by
  decide +kernel

/-- Distinct cells have disjoint abscissa or ordinate ranges. -/
def CellApart (i j : Cell) : Prop :=
  Disj (cellLeft j) (cellSide j) (cellLeft i) (cellLeft i + cellSide i) ∨
    Disj (cellBottom j) (cellSide j) (cellBottom i) (cellBottom i + cellSide i)

instance (i j : Cell) : Decidable (CellApart i j) := by
  unfold CellApart; infer_instance

theorem cellApart_of_ne : ∀ i j : Cell, i ≠ j → CellApart i j := by
  decide +kernel

theorem segTerm_cellTest_eq_zero (i : Cell) (a b : ℕ) (s : Fin 15) :
    segTerm (cellTest i a b) k ξ s = 0 := by
  have hw : (0 : ℝ) ≤ segLen s := by exact_mod_cast (segLen_pos s).le
  have h := cellVanish_all i s
  obtain ⟨hl, hb, hs⟩ := square_data i
  unfold CellVanish at h
  unfold cellTest
  simp only [Square.right, Square.top, hl, hb, hs]
  cases hv : segVert s <;> simp only [hv, Bool.false_eq_true, if_false, if_true] at h
  · rw [segTerm_tensor_horiz _ _ s hv]
    rcases h with h | h
    · rw [bubble_eq_zero _ (by have := out_cast h; push_cast at this; exact this)]
      ring
    · rw [integral_bubble_mul_eq_zero _ _ hw
        (by have := disj_cast h; push_cast at this; exact this)]
      ring
  · rw [segTerm_tensor_vert _ _ s hv]
    rcases h with h | h
    · rw [bubble_eq_zero _ (by have := out_cast h; push_cast at this; exact this)]
      ring
    · rw [integral_bubble_mul_eq_zero _ _ hw
        (by have := disj_cast h; push_cast at this; exact this)]
      ring

theorem cellTest_eq_zero_off (i j : Cell) (hij : i ≠ j) (a b : ℕ) (z : ℂ)
    (hz : z ∈ (square j).cell) : cellTest i a b z = 0 := by
  have h := cellApart_of_ne i j hij
  obtain ⟨hl, hb, hs⟩ := square_data i
  obtain ⟨hl', hb', hs'⟩ := square_data j
  obtain ⟨⟨hx0, hx1⟩, hy0, hy1⟩ := hz
  simp only [Square.right, Square.top, hl', hb', hs'] at hx0 hx1 hy0 hy1
  unfold cellTest PhysicalRT0.tensor
  simp only [Square.right, Square.top, hl, hb, hs]
  rcases h with h | h
  · have := disj_cast h
    push_cast at this
    exact mul_eq_zero_of_left
      (bubble_eq_zero _ (this.imp (fun h' => by linarith) (fun h' => by linarith))) _
  · have := disj_cast h
    push_cast at this
    exact mul_eq_zero_of_right _
      (bubble_eq_zero _ (this.imp (fun h' => by linarith) (fun h' => by linarith)))

theorem integral_divPoly_cellTest (i : Cell) (a' b' : ℕ) :
    ∫ z in (square i).cell, divPoly k ξ (rk i) (locX i z) (locY i z) * cellTest i a' b' z =
      (square i).side ^ 10 * ∑ a ∈ range (k + 2), ∑ b ∈ range (k + 2),
        (divC (five.hx (rk i)) (five.hy (rk i)) (fun a b => fc ξ (rk i) 0 a b)
          (fun a b => fc ξ (rk i) 1 a b) a b : ℝ) *
            (bubbleMoment (a + a') * bubbleMoment (b + b')) := by
  set sq := square i
  set fx := bubble sq.left sq.right (testPoly sq.left sq.side a')
  set gy := bubble sq.bottom sq.top (testPoly sq.bottom sq.side b')
  have hh := sq.side_pos
  have hX : Continuous (locX i) := (Complex.continuous_re.sub continuous_const).div_const _
  have hY : Continuous (locY i) := (Complex.continuous_im.sub continuous_const).div_const _
  have hT : Continuous (cellTest i a' b') := (cellTest_contDiff i a' b').continuous
  have hint : ∀ a b : ℕ, Integrable (fun z => (divC (five.hx (rk i)) (five.hy (rk i))
      (fun a b => fc ξ (rk i) 0 a b) (fun a b => fc ξ (rk i) 1 a b) a b : ℝ) * locX i z ^ a *
        locY i z ^ b * cellTest i a' b' z) (volume.restrict sq.cell) := fun a b =>
    sq.integrable_cell (((continuous_const.mul (hX.pow a)).mul (hY.pow b)).mul hT).continuousOn
  unfold divPoly
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a b]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hint a b]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : ∀ z : ℂ, (divC (five.hx (rk i)) (five.hy (rk i)) (fun a b => fc ξ (rk i) 0 a b)
      (fun a b => fc ξ (rk i) 1 a b) a b : ℝ) * locX i z ^ a * locY i z ^ b *
        cellTest i a' b' z = (divC (five.hx (rk i)) (five.hy (rk i))
          (fun a b => fc ξ (rk i) 0 a b) (fun a b => fc ξ (rk i) 1 a b) a b : ℝ) *
        ((fun x => fx x * ((x - sq.left) / sq.side) ^ a) z.re *
          (fun y => gy y * ((y - sq.bottom) / sq.side) ^ b) z.im) := fun z => by
    simp only [locX, locY, cellTest, PhysicalRT0.tensor, fx, gy, sq]
    ring
  have hsep := Square.integral_separated sq (fun x => fx x * ((x - sq.left) / sq.side) ^ a)
    (fun y => gy y * ((y - sq.bottom) / sq.side) ^ b)
  simp_rw [e]
  rw [integral_const_mul, hsep]
  have hx := bubble_moment (l := sq.left) hh a' a
  have hy := bubble_moment (l := sq.bottom) hh b' b
  simp only [fx, gy, sq, Square.right, Square.top] at hx hy ⊢
  rw [hx, hy]
  ring

variable (k ξ) in
/-- A cell test of degree `(a', b')` pairs with `evalRTk k ξ` to minus the cell side to the tenth
times the tensor bubble moment form of the divergence coefficients of that cell. -/
theorem pairing_cellTest (i : Cell) (a' b' : ℕ) :
    inner ℝ (RectangularSweep.RT0Weak.gradientField (cellTest i a' b') (cellTest_contDiff i a' b'))
        (evalRTk k ξ) = -((square i).side ^ 10 * ∑ a ∈ range (k + 2), ∑ b ∈ range (k + 2),
        (divC (five.hx (rk i)) (five.hy (rk i)) (fun a b => fc ξ (rk i) 0 a b)
          (fun a b => fc ξ (rk i) 1 a b) a b : ℝ) *
            (bubbleMoment (a + a') * bubbleMoment (b + b'))) := by
  rw [weak_pairing_segments]
  have hseg : segTotal (cellTest i a' b') k ξ = 0 := by
    simp only [segTotal, segTerm_cellTest_eq_zero, add_zero]
  have hoff : ∀ j, j ≠ i → ∫ z in (square j).cell,
      divPoly k ξ (rk j) (locX j z) (locY j z) * cellTest i a' b' z = 0 := fun j hj =>
    setIntegral_eq_zero_of_forall_eq_zero fun z hz => by
      rw [cellTest_eq_zero_off i j (Ne.symm hj) a' b' z hz, mul_zero]
  rw [hseg, Finset.sum_eq_single i (fun j _ hj => hoff j hj)
    (fun h => absurd (Finset.mem_univ i) h), integral_divPoly_cellTest, zero_sub]

/-! ### Detection of the native rows -/

theorem rk_surj (r : ℕ) (hr : r < 5) : ∃ i : Cell, rk i = r := by
  interval_cases r
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨4, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

theorem hx_pos (r : ℕ) (hr : r < 5) : (0 : ℚ) < five.hx r := by
  interval_cases r <;> norm_num [Mesh.hx, five]

theorem hy_pos (r : ℕ) (hr : r < 5) : (0 : ℚ) < five.hy r := by
  interval_cases r <;> norm_num [Mesh.hy, five]

variable (k ξ) in
/-- The cell tests detect every divergence coefficient of degree at most `k+1`. -/
theorem divC_eq_zero_of_cell_pairing
    (hp : ∀ (i : Cell) (a' b' : ℕ), inner ℝ
      (RectangularSweep.RT0Weak.gradientField (cellTest i a' b') (cellTest_contDiff i a' b'))
      (evalRTk k ξ) = 0) (r : ℕ)
    (hr : r < 5) (a b : ℕ) (ha : a < k + 2) (hb : b < k + 2) :
    divC (five.hx r) (five.hy r) (fun a b => fc ξ r 0 a b) (fun a b => fc ξ r 1 a b) a b = 0 := by
  obtain ⟨i, rfl⟩ := rk_surj r hr
  have hside : (square i).side ^ 10 ≠ 0 := pow_ne_zero _ (square i).side_pos.ne'
  have h2 := bubbleMoment_injective₂ (k + 2) (fun a b => (divC (five.hx (rk i)) (five.hy (rk i))
      (fun a b => fc ξ (rk i) 0 a b) (fun a b => fc ξ (rk i) 1 a b) a b : ℝ)) fun a' _ b' _ => by
    have h := hp i a' b'
    rw [pairing_cellTest, neg_eq_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hside
  exact_mod_cast h2 a ha b hb

variable (k ξ) in
/-- Weak orthogonality to the cell tests forces each divergence coefficient to vanish. -/
theorem divC_eq_zero_of_weak (hw : evalRTk k ξ ∈ RectangularSweep.RT0Weak.weakKernel) (r : ℕ)
    (hr : r < 5) (a b : ℕ) (ha : a < k + 2) (hb : b < k + 2) :
    divC (five.hx r) (five.hy r) (fun a b => fc ξ r 0 a b) (fun a b => fc ξ r 1 a b) a b = 0 :=
  divC_eq_zero_of_cell_pairing k ξ
    (fun i a' b' => (RectangularSweep.RT0Weak.weakKernel_iff _).mp hw _ (cellTest_contDiff i a' b'))
    r hr a b ha hb

variable (k ξ) in
theorem divPoly_eq_zero_of_weak (hw : evalRTk k ξ ∈ RectangularSweep.RT0Weak.weakKernel)
    (i : Cell) (X Y : ℝ) : divPoly k ξ (rk i) X Y = 0 := by
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
  rw [divC_eq_zero_of_weak k ξ hw (rk i) (rk_lt i) a b (Finset.mem_range.mp ha)
    (Finset.mem_range.mp hb), Rat.cast_zero, zero_mul, zero_mul]

theorem segSign_ne (s : Fin 15) : segSign s ≠ 0 := by
  fin_cases s <;> simp [segSign]

variable (k ξ) in
/-- The segment tests detect every segment row value of degree at most `k+1`, once the
divergence polynomials vanish. -/
theorem segRow_eq_zero_of_pairing (hdiv : ∀ (i : Cell) (X Y : ℝ), divPoly k ξ (rk i) X Y = 0)
    (s : Fin 15) (hp : ∀ m, inner ℝ (RectangularSweep.RT0Weak.gradientField (segTest s m)
      (segTest_contDiff s m)) (evalRTk k ξ) = 0) (n : ℕ) (hn : n < k + 2) :
    rowValue five k (segRow s n) ξ = 0 := by
  have hc : (segSign s : ℝ) * (1 / 256 * (segLen s : ℝ) ^ 5) ≠ 0 := by
    have h1 : (segSign s : ℝ) ≠ 0 := by exact_mod_cast segSign_ne s
    have h2 : (0 : ℝ) < segLen s := by exact_mod_cast segLen_pos s
    exact mul_ne_zero h1 (by positivity)
  have h := bubbleMoment_injective (k + 2) (fun n => (rowValue five k (segRow s n) ξ : ℝ))
    fun m _ => by
      have h := hp m
      rw [pairing_segTest k ξ s m hdiv, ← mul_assoc, ← mul_assoc] at h
      have e : (segSign s : ℝ) * (1 / 256) * (segLen s : ℝ) ^ 5 =
          (segSign s : ℝ) * (1 / 256 * (segLen s : ℝ) ^ 5) := by ring
      rw [e] at h
      exact (mul_eq_zero.mp h).resolve_left hc
  exact_mod_cast h n hn

variable (k ξ) in
private theorem vtrace_top_eq (L R : ℕ) (half : Option ℕ) (hL : L < 5) (hR : R < 5)
    (hLR : L ≠ R) (hE : ∀ a < k + 2, fc ξ L 0 a (k + 1) = 0) :
    rowValue five k (.vtrace L R half 0 (k + 1)) ξ = -fc ξ R 0 0 (k + 1) := by
  rw [rowValue_vtrace k L R half (k + 1) hL hR hLR (by omega)]
  have hz : ∑ b ∈ range (k + 2), (∑ a ∈ range (k + 2), fc ξ L 0 a b) * tieCoeff half b (k + 1)
      = 0 := by
    refine Finset.sum_eq_zero fun b hb => ?_
    rcases Nat.lt_or_ge b (k + 1) with h | h
    · have : tieCoeff half b (k + 1) = 0 := by
        cases half <;> simp [tieCoeff] <;> omega
      rw [this, mul_zero]
    · have hb' : b = k + 1 := by have := Finset.mem_range.mp hb; omega
      subst hb'
      rw [Finset.sum_eq_zero (fun a ha => hE a (Finset.mem_range.mp ha)), zero_mul]
  rw [hz, zero_sub]

variable (k ξ) in
private theorem htrace_top_eq (B A : ℕ) (hB : B < 5) (hA : A < 5) (hBA : B ≠ A)
    (hE : ∀ b < k + 2, fc ξ B 1 (k + 1) b = 0) :
    rowValue five k (.htrace B A 1 (k + 1)) ξ = -fc ξ A 1 (k + 1) 0 := by
  rw [rowValue_htrace k B A (k + 1) hB hA hBA (by omega),
    Finset.sum_eq_zero (fun b hb => hE b (Finset.mem_range.mp hb)), zero_sub]

variable (k ξ) in
/-- Zero divergence coefficients of degree at most `k+1` and zero segment row values of degree at
most `k+1` put `ξ` in `rtSpace five k`. -/
theorem rtSpace_of_rows
    (hD : ∀ r < 5, ∀ a < k + 2, ∀ b < k + 2, divC (five.hx r) (five.hy r)
      (fun a b => fc ξ r 0 a b) (fun a b => fc ξ r 1 a b) a b = 0)
    (hR : ∀ (s : Fin 15), ∀ n < k + 2, rowValue five k (segRow s n) ξ = 0) :
    (∀ r < 5, ∀ a < k + 2, fc ξ r 0 a (k + 1) = 0) ∧
      ∀ r < 5, ∀ b < k + 2, fc ξ r 1 (k + 1) b = 0 := by
  have hA1 : ∀ r < 5, ∀ a, 1 ≤ a → a < k + 2 → fc ξ r 0 a (k + 1) = 0 := by
    intro r hr a ha1 ha
    have h := hD r hr (a - 1) (by omega) (k + 1) (by omega)
    simp only [divC, Nat.sub_add_cancel ha1, fc_eq_zero ξ r 1 (a - 1) (k + 1 + 1) (by omega),
      mul_zero, add_zero] at h
    have hc : ((↑(a - 1) : ℚ) + 1) / five.hx r ≠ 0 :=
      div_ne_zero (by positivity) (hx_pos r hr).ne'
    exact (mul_eq_zero.mp h).resolve_left hc
  have hB1 : ∀ r < 5, ∀ b, 1 ≤ b → b < k + 2 → fc ξ r 1 (k + 1) b = 0 := by
    intro r hr b hb1 hb
    have h := hD r hr (k + 1) (by omega) (b - 1) (by omega)
    simp only [divC, Nat.sub_add_cancel hb1, fc_eq_zero ξ r 0 (k + 1 + 1) (b - 1) (by omega),
      mul_zero, zero_add] at h
    have hc : ((↑(b - 1) : ℚ) + 1) / five.hy r ≠ 0 :=
      div_ne_zero (by positivity) (hy_pos r hr).ne'
    exact (mul_eq_zero.mp h).resolve_left hc
  have row := fun (s : Fin 15) => hR s (k + 1) (by omega)
  have EA : ∀ r, r < 5 → fc ξ r 0 0 (k + 1) = 0 → ∀ a < k + 2, fc ξ r 0 a (k + 1) = 0 :=
    fun r hr h0 a ha => if h : a = 0 then h ▸ h0 else hA1 r hr a (by omega) ha
  have EB : ∀ r, r < 5 → fc ξ r 1 (k + 1) 0 = 0 → ∀ b < k + 2, fc ξ r 1 (k + 1) b = 0 :=
    fun r hr h0 b hb => if h : b = 0 then h ▸ h0 else hB1 r hr b (by omega) hb
  have a0 : fc ξ 0 0 0 (k + 1) = 0 := by
    have h := row 6
    simp only [segRow, Matrix.cons_val] at h
    rwa [rowValue_normal k 0 (k + 1) .west (by norm_num) (by omega)] at h
  have a1 : fc ξ 1 0 0 (k + 1) = 0 := by
    have h := row 0
    simp only [segRow, Matrix.cons_val] at h
    rw [vtrace_top_eq k ξ 0 1 _ (by norm_num) (by norm_num) (by norm_num)
      (EA 0 (by norm_num) a0)] at h
    exact neg_eq_zero.mp h
  have a2 : fc ξ 2 0 0 (k + 1) = 0 := by
    have h := row 1
    simp only [segRow, Matrix.cons_val] at h
    rw [vtrace_top_eq k ξ 0 2 _ (by norm_num) (by norm_num) (by norm_num)
      (EA 0 (by norm_num) a0)] at h
    exact neg_eq_zero.mp h
  have a3 : fc ξ 3 0 0 (k + 1) = 0 := by
    have h := row 2
    simp only [segRow, Matrix.cons_val] at h
    rw [vtrace_top_eq k ξ 1 3 _ (by norm_num) (by norm_num) (by norm_num)
      (EA 1 (by norm_num) a1)] at h
    exact neg_eq_zero.mp h
  have a4 : fc ξ 4 0 0 (k + 1) = 0 := by
    have h := row 3
    simp only [segRow, Matrix.cons_val] at h
    rw [vtrace_top_eq k ξ 2 4 _ (by norm_num) (by norm_num) (by norm_num)
      (EA 2 (by norm_num) a2)] at h
    exact neg_eq_zero.mp h
  have b0 : fc ξ 0 1 (k + 1) 0 = 0 := by
    have h := row 9
    simp only [segRow, Matrix.cons_val] at h
    rwa [rowValue_normal k 0 (k + 1) .south (by norm_num) (by omega)] at h
  have b1 : fc ξ 1 1 (k + 1) 0 = 0 := by
    have h := row 10
    simp only [segRow, Matrix.cons_val] at h
    rwa [rowValue_normal k 1 (k + 1) .south (by norm_num) (by omega)] at h
  have b3 : fc ξ 3 1 (k + 1) 0 = 0 := by
    have h := row 11
    simp only [segRow, Matrix.cons_val] at h
    rwa [rowValue_normal k 3 (k + 1) .south (by norm_num) (by omega)] at h
  have b2 : fc ξ 2 1 (k + 1) 0 = 0 := by
    have h := row 4
    simp only [segRow, Matrix.cons_val] at h
    rw [htrace_top_eq k ξ 1 2 (by norm_num) (by norm_num) (by norm_num)
      (EB 1 (by norm_num) b1)] at h
    exact neg_eq_zero.mp h
  have b4 : fc ξ 4 1 (k + 1) 0 = 0 := by
    have h := row 5
    simp only [segRow, Matrix.cons_val] at h
    rw [htrace_top_eq k ξ 3 4 (by norm_num) (by norm_num) (by norm_num)
      (EB 3 (by norm_num) b3)] at h
    exact neg_eq_zero.mp h
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r
    exacts [EA 0 (by norm_num) a0, EA 1 (by norm_num) a1, EA 2 (by norm_num) a2,
      EA 3 (by norm_num) a3, EA 4 (by norm_num) a4]
  · interval_cases r
    exacts [EB 0 (by norm_num) b0, EB 1 (by norm_num) b1, EB 2 (by norm_num) b2,
      EB 3 (by norm_num) b3, EB 4 (by norm_num) b4]

theorem padRows_cases (row : Row) (h : row ∈ padRows five.rects.length k) :
    ∃ r < 5, (∃ a < k + 2, row = .pad r 0 a (k + 1)) ∨ ∃ b < k + 2, row = .pad r 1 (k + 1) b := by
  simp only [padRows, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_map] at h
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r, by simpa [five] using hr, ?_⟩
  rcases h with ⟨a, ha, e⟩ | ⟨b, hb, e⟩
  · exact Or.inl ⟨a, ha, e.symm⟩
  · exact Or.inr ⟨b, hb, e.symm⟩

theorem nativeRows_cases (row : Row) (h : row ∈ nativeRows five k) :
    (∃ r < 5, ∃ a < k + 1, ∃ b < k + 1, row = .div r a b) ∨
      ∃ (s : Fin 15), ∃ m < k + 1, row = segRow s m := by
  simp only [nativeRows, divRows, vtraceRows, htraceRows, normalRows, List.mem_append,
    List.mem_flatMap, List.mem_map, List.mem_range] at h
  rcases h with ((⟨r, hr, a, ha, b, hb, e⟩ | ⟨f, hf, m, hm, e⟩) | ⟨f, hf, m, hm, e⟩) |
    ⟨f, hf, m, hm, e⟩
  · exact Or.inl ⟨r, by simpa [five] using hr, a, ha, b, hb, e.symm⟩
  · simp only [five, List.mem_cons, List.not_mem_nil, or_false] at hf
    right
    rcases hf with rfl | rfl | rfl | rfl
    exacts [⟨0, m, hm, e.symm⟩, ⟨1, m, hm, e.symm⟩, ⟨2, m, hm, e.symm⟩, ⟨3, m, hm, e.symm⟩]
  · simp only [five, List.mem_cons, List.not_mem_nil, or_false] at hf
    right
    rcases hf with rfl | rfl
    exacts [⟨4, m, hm, e.symm⟩, ⟨5, m, hm, e.symm⟩]
  · simp only [five, List.mem_cons, List.not_mem_nil, or_false] at hf
    right
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨6, m, hm, e.symm⟩, ⟨7, m, hm, e.symm⟩, ⟨8, m, hm, e.symm⟩, ⟨9, m, hm, e.symm⟩,
      ⟨10, m, hm, e.symm⟩, ⟨11, m, hm, e.symm⟩, ⟨12, m, hm, e.symm⟩, ⟨13, m, hm, e.symm⟩,
      ⟨14, m, hm, e.symm⟩]

variable (k ξ) in
/-- Zero divergence coefficients and zero segment row values of degree at most `k+1` put `ξ` in
`nativeKernel five k`. -/
theorem native_of_rows
    (hD : ∀ r < 5, ∀ a < k + 2, ∀ b < k + 2, divC (five.hx r) (five.hy r)
      (fun a b => fc ξ r 0 a b) (fun a b => fc ξ r 1 a b) a b = 0)
    (hR : ∀ (s : Fin 15), ∀ n < k + 2, rowValue five k (segRow s n) ξ = 0) :
    ξ ∈ nativeKernel five k := by
  obtain ⟨hA, hB⟩ := rtSpace_of_rows k ξ hD hR
  have h : ξ ∈ LinearMap.ker (padded five k (nativeRows five k)).mulVecLin := by
    rw [ker_padded]
    refine (mem_ker_listMatrix_iff _ _ _ _).mpr fun row hrow => ?_
    change rowValue five k row ξ = 0
    rcases List.mem_append.mp hrow with hp | hn
    · obtain ⟨r, hr, ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩⟩ := padRows_cases row hp
      · rw [rowValue_pad k r 0 a (k + 1) hr (by norm_num) ha (by omega)]
        exact hA r hr a ha
      · rw [rowValue_pad k r 1 (k + 1) b hr (by norm_num) (by omega) hb]
        exact hB r hr b hb
    · rcases nativeRows_cases row hn with ⟨r, hr, a, ha, b, hb, rfl⟩ | ⟨s, m, hm, rfl⟩
      · rw [rowValue_div k r a b hr ha hb]
        exact hD r hr a (by omega) b (by omega)
      · exact hR s m (by omega)
  exact h

/-! ### Order-k flux conformity -/

/-- Order-k flux conformity, weak kernel to defects: for every `k` and every padded coefficient
vector `ξ`, if `evalRTk k ξ` has zero pairing with the gradient field of every globally `C¹`
scalar, then `ξ ∈ nativeKernel five k`: zero padding, zero divergence, zero tied interior normal
jumps and zero exterior normals. -/
theorem weakKernel_mem_nativeKernel (k : ℕ) {ξ : Fin (fieldSize five.rects.length k) → ℚ}
    (hw : evalRTk k ξ ∈ RectangularSweep.RT0Weak.weakKernel) : ξ ∈ nativeKernel five k :=
  native_of_rows k ξ (fun r hr a ha b hb => divC_eq_zero_of_weak k ξ hw r hr a b ha hb)
    fun s n hn => segRow_eq_zero_of_pairing k ξ (divPoly_eq_zero_of_weak k ξ hw) s
      (fun _ => (RectangularSweep.RT0Weak.weakKernel_iff _).mp hw _ _) n hn

/-- For every `k`, `nativeKernel five k` is the set of padded coefficient vectors whose evaluation
lies in the weak kernel. -/
theorem nativeKernel_iff (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) :
    ξ ∈ nativeKernel five k ↔ evalRTk k ξ ∈ RectangularSweep.RT0Weak.weakKernel :=
  ⟨nativeKernel_le_weakKernel k, weakKernel_mem_nativeKernel k⟩

/-- For every `k`, `nativeKernel five k` is the set of fields of `rtSpace five k` whose evaluation
lies in the weak kernel. -/
theorem nativeKernel_iff_rtSpace (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) :
    ξ ∈ nativeKernel five k ↔
      ξ ∈ rtSpace five k ∧ evalRTk k ξ ∈ RectangularSweep.RT0Weak.weakKernel :=
  ⟨fun h => ⟨padded_le_rtSpace five k _ h, nativeKernel_le_weakKernel k h⟩,
    fun h => weakKernel_mem_nativeKernel k h.2⟩

/-! ### Controls -/

/-- The rows of `nativeRows five k` without the nine exterior normal families. -/
def interiorRows (k : ℕ) : List Row :=
  divRows 5 k ++ vtraceRows five.vfaces 0 k ++ htraceRows five.hfaces 1 k

/-- Padding, divergence and tied interior normal jumps, without exterior normals. -/
abbrev interiorKernel (k : ℕ) := LinearMap.ker (padded five k (interiorRows k)).mulVecLin

theorem rowValue_eq_zero_of_padded (rows : List Row)
    (hξ : ξ ∈ LinearMap.ker (padded five k rows).mulVecLin) (row : Row)
    (hrow : row ∈ padRows five.rects.length k ++ rows) : rowValue five k row ξ = 0 := by
  rw [ker_padded] at hξ
  exact (mem_ker_listMatrix_iff _ _ _ _).mp hξ row hrow

theorem div_mem_interiorRows (r a b : ℕ) (hr : r < 5) (ha : a < k + 1) (hb : b < k + 1) :
    Row.div r a b ∈ interiorRows k := by
  simp only [interiorRows, divRows, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_range]
  exact Or.inl (Or.inl ⟨r, hr, a, ha, b, hb, rfl⟩)

theorem segRow_mem_interiorRows (s : Fin 15) (hs : s.val < 6) (m : ℕ) (hm : m < k + 1) :
    segRow s m ∈ interiorRows k := by
  have hm' : m ≤ k := by omega
  fin_cases s <;> simp at hs <;> simp [segRow, interiorRows, vtraceRows, htraceRows, five, hm']

/-- Pivots of the `k = 0` interior rows. -/
def interior0Pivots : List (Row × ℕ) :=
  [(.htrace 3 4 1 0, 28), (.htrace 1 2 1 0, 12), (.vtrace 2 4 none 0 0, 16), (.pad 0 0 1 1, 3),
    (.pad 0 0 0 1, 1), (.vtrace 0 2 (some 1) 0 0, 0), (.vtrace 0 1 (some 0) 0 0, 8),
    (.div 1 0 0, 10), (.vtrace 1 3 none 0 0, 24), (.div 4 0 0, 34), (.div 3 0 0, 26),
    (.div 2 0 0, 21), (.div 0 0 0, 5), (.pad 4 1 1 1, 39), (.pad 4 1 1 0, 38),
    (.pad 4 0 1 1, 35), (.pad 4 0 0 1, 33), (.pad 3 1 1 1, 31), (.pad 3 1 1 0, 30),
    (.pad 3 0 1 1, 27), (.pad 3 0 0 1, 25), (.pad 2 1 1 1, 23), (.pad 2 1 1 0, 22),
    (.pad 2 0 1 1, 19), (.pad 2 0 0 1, 17), (.pad 1 1 1 1, 15), (.pad 1 1 1 0, 14),
    (.pad 1 0 1 1, 11), (.pad 1 0 0 1, 9), (.pad 0 1 1 1, 7), (.pad 0 1 1 0, 6)]

/-- A kernel family of the `k = 0` interior rows with identity block on `interior0FreeList`. -/
def interior0Data : List (List (ℕ × ℚ)) :=
  [[(4, 1)], [(0, 1), (2, -1), (5, 1)], [(12, 1), (20, 1)],
    [(0, 1), (8, 1), (10, -1), (12, -1), (13, 1), (16, 1), (18, -1), (21, 1)],
    [(10, 1), (12, 1), (13, -1), (24, 1)], [(26, -1), (28, -1), (29, 1)],
    [(0, 1), (8, 1), (10, -1), (12, -1), (13, 1), (16, 1), (32, 1)], [(28, 1), (36, 1)],
    [(34, -1), (37, 1)]]

def interior0FreeList : List ℕ := [4, 5, 20, 21, 24, 29, 32, 36, 37]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Instance `k = 0`: the interior kernel has dimension `9`. -/
theorem interiorKernel_finrank_zero : Module.finrank ℚ (interiorKernel 0) = 9 := by
  rw [show interiorKernel 0 = _ from ker_padded five 0 (interiorRows 0)]
  exact finrank_ker_listMatrix _ _ _ 9 interior0Pivots (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun l => interior0Data.getD l.val []) (by decide +kernel)
    (fun l => ⟨interior0FreeList.getD l.val 0 % fieldSize five.rects.length 0,
      Nat.mod_lt _ (by decide)⟩)
    (by decide +kernel) (by rfl)

/-- Control for the explicit witnesses of `weakKernel_mem_nativeKernel`: without the exterior
segment tests they detect less. Every cell test and every test of the six interior segments pairs
to zero with the evaluation of every field of `interiorKernel k`, for every `k`; at `k = 0` that
space has dimension `9`, against `1` for `nativeKernel five 0`. -/
theorem exterior_tests_needed :
    Module.finrank ℚ (interiorKernel 0) = 9 ∧ Module.finrank ℚ (nativeKernel five 0) = 1 ∧
      ∀ (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ), ξ ∈ interiorKernel k →
        (∀ (i : Cell) (a b : ℕ), inner ℝ (RectangularSweep.RT0Weak.gradientField (cellTest i a b)
          (cellTest_contDiff i a b)) (evalRTk k ξ) = 0) ∧
        ∀ (s : Fin 15), s.val < 6 → ∀ m : ℕ, inner ℝ (RectangularSweep.RT0Weak.gradientField
          (segTest s m) (segTest_contDiff s m)) (evalRTk k ξ) = 0 := by
  refine ⟨interiorKernel_finrank_zero, dimZ_zero, fun k ξ hξ => ?_⟩
  have hrt : ξ ∈ rtSpace five k := padded_le_rtSpace five k _ hξ
  have hD := divC_eq_zero_of_rows k ξ hrt fun r a b hr ha hb =>
    rowValue_eq_zero_of_padded _ hξ _
      (List.mem_append_right _ (div_mem_interiorRows r a b hr ha hb))
  have hdiv : ∀ (i : Cell) (X Y : ℝ), divPoly k ξ (rk i) X Y = 0 := fun i X Y =>
    Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => by
      rw [hD (rk i) (rk_lt i) a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb),
        Rat.cast_zero, zero_mul, zero_mul]
  refine ⟨fun i a' b' => ?_, fun s hs m => ?_⟩
  · rw [pairing_cellTest]
    rw [Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => by
      rw [hD (rk i) (rk_lt i) a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb),
        Rat.cast_zero, zero_mul]]
    ring
  · rw [pairing_segTest k ξ s m hdiv]
    rw [Finset.sum_eq_zero fun n hn => ?_]
    · ring
    rcases Nat.lt_or_ge n (k + 1) with h | h
    · rw [rowValue_eq_zero_of_padded _ hξ _ (List.mem_append_right _
        (segRow_mem_interiorRows s hs n h)), Rat.cast_zero, zero_mul]
    · have hn' : n = k + 1 := by have := Finset.mem_range.mp hn; omega
      rw [hn', segRow_top k ξ hrt s, Rat.cast_zero, zero_mul]

/-- Control for `nativeKernel_le_weakKernel`: without the exterior normal rows the inclusion
fails. Some field of `interiorKernel 0` has its evaluation outside the weak kernel. -/
theorem exterior_rows_needed :
    ∃ ξ ∈ interiorKernel 0, evalRTk 0 ξ ∉ RectangularSweep.RT0Weak.weakKernel := by
  by_contra h
  simp only [not_exists, not_and, not_not] at h
  have hle : interiorKernel 0 ≤ nativeKernel five 0 := fun ξ hξ =>
    weakKernel_mem_nativeKernel 0 (h ξ hξ)
  have := Submodule.finrank_mono hle
  rw [interiorKernel_finrank_zero, dimZ_zero] at this
  omega

/-- Control for `nativeKernel_le_weakKernel`: without the tie the inclusion fails. Some field of
`mortarKernel 0`, which matches the coarse face only by whole-edge moments, has its evaluation
outside the weak kernel. -/
theorem tie_needed :
    ∃ ξ ∈ mortarKernel 0, evalRTk 0 ξ ∉ RectangularSweep.RT0Weak.weakKernel := by
  by_contra h
  simp only [not_exists, not_and, not_not] at h
  have hle : mortarKernel 0 ≤ nativeKernel five 0 := fun ξ hξ =>
    weakKernel_mem_nativeKernel 0 (h ξ hξ)
  have := Submodule.finrank_mono hle
  have hgt := mortar_tie_kernel_gt
  omega

end

end Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic
