import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.GreenCell
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Coverage
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Interval

/-! The patch Green identity on the five cells, for every field order `k` and test degree `p`.
For a padded field `ξ` of `V_k` and a test `v` in the tied continuous space `ker tiedMatrix p`, the
`pairMatrix5` work `v ⬝ᵥ (pairMatrix5 k p *ᵥ ξ)` equals the sum over the native rows of the row
value of `ξ` times the row test of `v`. Row values are the native defect coefficients. Row tests
are moments of `v` alone: cell moments for divergence rows, fine-side trace moments weighted by
the fine side length for interior faces (`1/2` on the hanging halves), and signed exterior trace
moments.

The proof applies `cell_green` on each cell and `assembly` on the faces. `assembly` takes the
moments as data (`Moments`), so the six-rectangle identity in `GreenSix` reuses it. -/

namespace Navier.HangingFaceFlux.RepairContract.PhysicalRTk

open Finset Matrix

/-- The native defect coefficient of a row: the row of `rowMatrix` applied to `ξ`. -/
def rowValue (M : Mesh) (k : ℕ) (row : Row) (ξ : Fin (fieldSize M.rects.length k) → ℚ) : ℚ :=
  ∑ j, fieldEnt M k row j.val * ξ j

theorem rowMatrix_mulVec_apply (M : Mesh) (k : ℕ) (rows : List Row)
    (ξ : Fin (fieldSize M.rects.length k) → ℚ) (i : Fin rows.length) :
    (rowMatrix M k rows *ᵥ ξ) i = rowValue M k (rows.get i) ξ := rfl

theorem rowValue_eq_zero_of_mem (M : Mesh) (k : ℕ) (rows : List Row)
    (ξ : Fin (fieldSize M.rects.length k) → ℚ)
    (hξ : ξ ∈ LinearMap.ker (rowMatrix M k rows).mulVecLin) (row : Row) (hrow : row ∈ rows) :
    rowValue M k row ξ = 0 := by
  rw [rowMatrix_eq_listMatrix] at hξ
  exact (mem_ker_listMatrix_iff _ _ _ _).mp hξ row hrow

/-! ### Moments of a test -/

/-- Cell moment: the monomial formula for `∫₀¹∫₀¹ XᵃYᵇ v_r`. -/
def cellMoment {n : ℕ} (p : ℕ) (v : Fin (scalarSize n p) → ℚ) (r a b : ℕ) : ℚ :=
  ∑ e ∈ range (p + 1), ∑ d ∈ range (p + 1), sc v r e d / ((a + e + 1) * (b + d + 1))

/-- West trace moment: the monomial formula for `∫₀¹ sᵐ v_r(0, s) ds`. -/
def westMoment {n : ℕ} (p : ℕ) (v : Fin (scalarSize n p) → ℚ) (r m : ℕ) : ℚ :=
  ∑ d ∈ range (p + 1), sc v r 0 d / (m + d + 1)

/-- East trace moment: the monomial formula for `∫₀¹ sᵐ v_r(1, s) ds`. -/
def eastMoment {n : ℕ} (p : ℕ) (v : Fin (scalarSize n p) → ℚ) (r m : ℕ) : ℚ :=
  ∑ d ∈ range (p + 1), (∑ e ∈ range (p + 1), sc v r e d) / (m + d + 1)

/-- South trace moment: the monomial formula for `∫₀¹ sᵐ v_r(s, 0) ds`. -/
def southMoment {n : ℕ} (p : ℕ) (v : Fin (scalarSize n p) → ℚ) (r m : ℕ) : ℚ :=
  ∑ e ∈ range (p + 1), sc v r e 0 / (m + e + 1)

/-- North trace moment: the monomial formula for `∫₀¹ sᵐ v_r(s, 1) ds`. -/
def northMoment {n : ℕ} (p : ℕ) (v : Fin (scalarSize n p) → ℚ) (r m : ℕ) : ℚ :=
  ∑ e ∈ range (p + 1), (∑ d ∈ range (p + 1), sc v r e d) / (m + e + 1)

/-- Moments of a test on the five field cells, in the reference coordinates of each cell:
`cell r a b` is `∫∫ XᵃYᵇ v`, and `west, east, south, north` are the side trace moments. -/
structure Moments where
  cell : ℕ → ℕ → ℕ → ℚ
  west : ℕ → ℕ → ℚ
  east : ℕ → ℕ → ℚ
  south : ℕ → ℕ → ℚ
  north : ℕ → ℕ → ℚ

/-- The test of a native row: `-h_x h_y` times the cell moment for a divergence row, the fine
side length times the fine-side trace moment for an interior face, and the signed side length
times the trace moment for an exterior segment. -/
def Moments.rowTest (μ : Moments) : Row → ℚ
  | .div r a b => -(five.hx r * five.hy r) * μ.cell r a b
  | .vtrace _ R _ 0 m => five.hy R * μ.west R m
  | .htrace _ A 1 m => five.hx A * μ.south A m
  | .normal r .west m => -five.hy r * μ.west r m
  | .normal r .east m => five.hy r * μ.east r m
  | .normal r .south m => -five.hx r * μ.south r m
  | .normal r .north m => five.hx r * μ.north r m
  | _ => 0

/-- The moments of a broken test on the five cells. -/
def fiveMoments (p : ℕ) (v : Fin (scalarSize 5 p) → ℚ) : Moments :=
  ⟨cellMoment p v, westMoment p v, eastMoment p v, southMoment p v, northMoment p v⟩

/-- The row test of a five-cell test `v`, from `v` alone. -/
def rowTest (p : ℕ) (v : Fin (scalarSize 5 p) → ℚ) (row : Row) : ℚ := (fiveMoments p v).rowTest row

/-! ### Halves of the coarse face -/

/-- `lowerCoeff`, the coefficients of the restriction `b(s/2)`, by the tie coefficients of
half `0`. -/
theorem lowerCoeff_tie {n : ℕ} (a : Fin n → ℚ) (m : Fin n) :
    lowerCoeff a m = ∑ b : Fin n, a b * tieCoeff (some 0) b.val m.val := by
  rw [Finset.sum_eq_single m]
  · simp [lowerCoeff, tieCoeff, div_eq_mul_inv]
  · intro b _ hb
    have hbv : b.val ≠ m.val := fun h => hb (Fin.ext h)
    simp only [tieCoeff]
    split_ifs with hle
    · have hpos : b.val - m.val ≠ 0 := by omega
      simp [zero_pow hpos]
    · simp
  · simp

/-- `upperCoeff`, the coefficients of the restriction `b((1+s)/2)`, by the tie coefficients of
half `1`. -/
theorem upperCoeff_tie {n : ℕ} (a : Fin n → ℚ) (m : Fin n) :
    upperCoeff a m = ∑ b : Fin n, a b * tieCoeff (some 1) b.val m.val := by
  simp only [upperCoeff, shiftCoeff, lowerCoeff, tieCoeff]
  apply Finset.sum_congr rfl
  intro b _
  split_ifs with hle
  · simp only [Nat.cast_one, one_pow, mul_one]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- The halves identity in coefficients: weight `1/2` on the two restrictions. -/
theorem halves_coeff (n q : ℕ) (f g : ℕ → ℚ) :
    ∑ b ∈ range n, f b * ∑ d ∈ range q, g d / (b + d + 1) =
      (∑ m ∈ range n, (∑ b ∈ range n, f b * tieCoeff (some 0) b m) *
          ∑ m' ∈ range q, (∑ d ∈ range q, g d * tieCoeff (some 0) d m') / (m + m' + 1) +
        ∑ m ∈ range n, (∑ b ∈ range n, f b * tieCoeff (some 1) b m) *
          ∑ m' ∈ range q, (∑ d ∈ range q, g d * tieCoeff (some 1) d m') / (m + m' + 1)) / 2 := by
  let a : Fin n → ℚ := fun b => f b
  let w : Fin q → ℚ := fun d => g d
  have hp (u : Fin n → ℚ) (z : Fin q → ℚ) :
      FiniteComparison.SplitRT0.polynomialProductMoment u z =
        ∑ b : Fin n, u b * ∑ d : Fin q, z d / (b.val + d.val + 1) := by
    simp only [FiniteComparison.SplitRT0.polynomialProductMoment, mul_sum, mul_div_assoc]
  have hm := moment_halves (Navier.FreeSurface.PiecewisePolynomial.dense a *
    Navier.FreeSurface.PiecewisePolynomial.dense w)
  rw [show lowerHalf (Navier.FreeSurface.PiecewisePolynomial.dense a *
      Navier.FreeSurface.PiecewisePolynomial.dense w) =
      Navier.FreeSurface.PiecewisePolynomial.dense (lowerCoeff a) *
        Navier.FreeSurface.PiecewisePolynomial.dense (lowerCoeff w) by
      rw [dense_lowerCoeff, dense_lowerCoeff, lowerHalf, lowerHalf, lowerHalf, Polynomial.mul_comp],
    show upperHalf (Navier.FreeSurface.PiecewisePolynomial.dense a *
      Navier.FreeSurface.PiecewisePolynomial.dense w) =
      Navier.FreeSurface.PiecewisePolynomial.dense (upperCoeff a) *
        Navier.FreeSurface.PiecewisePolynomial.dense (upperCoeff w) by
      rw [dense_upperCoeff, dense_upperCoeff, upperHalf, upperHalf, upperHalf, Polynomial.mul_comp],
    ← polynomialProductMoment_eq_moment, ← polynomialProductMoment_eq_moment,
    ← polynomialProductMoment_eq_moment, hp, hp, hp] at hm
  simp only [lowerCoeff_tie, upperCoeff_tie, a, w] at hm
  simp only [Finset.sum_range]
  exact hm

/-! ### Row values -/

theorem rowValue_eq_sum (k : ℕ) (row : Row) (ξ : Fin (fieldSize five.rects.length k) → ℚ) :
    rowValue five k row ξ = ∑ r ∈ range 5, ∑ c ∈ range 2, ∑ a ∈ range (k + 2), ∑ b ∈ range (k + 2),
      row.entry five r c a b * fc ξ r c a b :=
  sum_field k (fun r c a b => row.entry five r c a b) ξ

theorem rowValue_pad (k r c a b : ℕ) (hr : r < 5) (hc : c < 2) (ha : a < k + 2) (hb : b < k + 2)
    (ξ : Fin (fieldSize five.rects.length k) → ℚ) :
    rowValue five k (.pad r c a b) ξ = fc ξ r c a b := by
  rw [rowValue_eq_sum]
  simp [Row.entry, ite_and, Finset.sum_ite_eq, hr, hc, ha, hb]

theorem rowValue_div (k r a b : ℕ) (hr : r < 5) (ha : a < k + 1) (hb : b < k + 1)
    (ξ : Fin (fieldSize five.rects.length k) → ℚ) :
    rowValue five k (.div r a b) ξ =
      divC (five.hx r) (five.hy r) (fun a b => fc ξ r 0 a b) (fun a b => fc ξ r 1 a b) a b := by
  rw [rowValue_eq_sum]
  simp [Row.entry, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', ite_mul, add_mul,
    Finset.sum_add_distrib, hr, divC, show a + 1 < k + 2 by omega, show a < k + 2 by omega,
    show b < k + 2 by omega, show b + 1 < k + 2 by omega]

/-- Sum of a single-cell, single-component slice. -/
private theorem sum_slice (k L c0 : ℕ) (hL : L < 5) (hc : c0 < 2) (G : ℕ → ℕ → ℚ)
    (ξ : Fin (fieldSize five.rects.length k) → ℚ) :
    ∑ r ∈ range 5, ∑ c ∈ range 2, ∑ a ∈ range (k + 2), ∑ b ∈ range (k + 2),
      (if r = L ∧ c = c0 then G a b * fc ξ r c a b else 0) =
      ∑ a ∈ range (k + 2), ∑ b ∈ range (k + 2), G a b * fc ξ L c0 a b := by
  rw [Finset.sum_eq_single L]
  · rw [Finset.sum_eq_single c0]
    · simp
    · intro c _ hc'; simp [hc']
    · intro h; exact absurd (mem_range.mpr hc) h
  · intro r _ hr; simp [hr]
  · intro h; exact absurd (mem_range.mpr hL) h

theorem rowValue_vtrace (k L R : ℕ) (half : Option ℕ) (m : ℕ) (hL : L < 5) (hR : R < 5)
    (hLR : L ≠ R) (hm : m < k + 2) (ξ : Fin (fieldSize five.rects.length k) → ℚ) :
    rowValue five k (.vtrace L R half 0 m) ξ =
      ∑ b ∈ range (k + 2), (∑ a ∈ range (k + 2), fc ξ L 0 a b) * tieCoeff half b m - fc ξ R 0 0 m := by
  have h : ∀ r c a b, (Row.vtrace L R half 0 m).entry five r c a b * fc ξ r c a b =
      (if r = L ∧ c = 0 then tieCoeff half b m * fc ξ r c a b else 0) -
        (if r = R ∧ c = 0 then (if a = 0 ∧ b = m then 1 else 0) * fc ξ r c a b else 0) := by
    intro r c a b
    simp only [Row.entry]
    by_cases hc : c = 0 <;> by_cases hrL : r = L <;> by_cases hrR : r = R <;>
      by_cases hab : a = 0 ∧ b = m
    all_goals first
      | exact absurd (hrL.symm.trans hrR) hLR
      | simp [hc, hrL, hrR, hab, sub_mul]
  rw [rowValue_eq_sum]
  simp only [h, Finset.sum_sub_distrib, sum_slice k L 0 hL (by omega), sum_slice k R 0 hR (by omega)]
  congr 1
  · rw [Finset.sum_comm]
    apply sum_congr rfl; intro b _
    rw [Finset.sum_mul]
    apply sum_congr rfl; intro a _
    ring
  · simp [ite_and, Finset.sum_ite_eq', hm]

theorem rowValue_htrace (k Bc Ac m : ℕ) (hB : Bc < 5) (hA : Ac < 5) (hBA : Bc ≠ Ac) (hm : m < k + 2)
    (ξ : Fin (fieldSize five.rects.length k) → ℚ) :
    rowValue five k (.htrace Bc Ac 1 m) ξ =
      ∑ b ∈ range (k + 2), fc ξ Bc 1 m b - fc ξ Ac 1 m 0 := by
  have h : ∀ r c a b, (Row.htrace Bc Ac 1 m).entry five r c a b * fc ξ r c a b =
      (if r = Bc ∧ c = 1 then (if a = m then 1 else 0) * fc ξ r c a b else 0) -
        (if r = Ac ∧ c = 1 then (if a = m ∧ b = 0 then 1 else 0) * fc ξ r c a b else 0) := by
    intro r c a b
    simp only [Row.entry]
    by_cases hc : c = 1 <;> by_cases hrB : r = Bc <;> by_cases hrA : r = Ac <;>
      by_cases ham : a = m <;> by_cases hb0 : b = 0
    all_goals first
      | exact absurd (hrB.symm.trans hrA) hBA
      | simp [hc, hrB, hrA, ham, hb0, sub_mul]
  rw [rowValue_eq_sum]
  simp only [h, Finset.sum_sub_distrib, sum_slice k Bc 1 hB (by omega), sum_slice k Ac 1 hA (by omega)]
  congr 1
  · simp [Finset.sum_ite_eq', hm]
  · simp [ite_and, Finset.sum_ite_eq', hm]

theorem rowValue_normal (k r m : ℕ) (side : Side) (hr : r < 5) (hm : m < k + 2)
    (ξ : Fin (fieldSize five.rects.length k) → ℚ) :
    rowValue five k (.normal r side m) ξ =
      match side with
      | .west => fc ξ r 0 0 m
      | .east => ∑ a ∈ range (k + 2), fc ξ r 0 a m
      | .south => fc ξ r 1 m 0
      | .north => ∑ b ∈ range (k + 2), fc ξ r 1 m b := by
  rw [rowValue_eq_sum, Finset.sum_eq_single r]
  · cases side <;> simp [Row.entry, ite_and, Finset.sum_ite_eq', hm]
  · intro r' _ hr'; cases side <;> simp [Row.entry, hr']
  · intro h; exact absurd (mem_range.mpr hr) h

/-- The padding of `V_k`: the first component has no `Y^(k+1)` term. -/
theorem fc_padA (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) (hξ : ξ ∈ rtSpace five k)
    (r a : ℕ) (hr : r < 5) (ha : a < k + 2) : fc ξ r 0 a (k + 1) = 0 := by
  rw [← rowValue_pad k r 0 a (k + 1) hr (by omega) ha (by omega)]
  exact rowValue_eq_zero_of_mem five k _ ξ hξ _ (List.mem_flatMap.mpr ⟨r,
    List.mem_range.mpr (show r < 5 from hr),
    List.mem_append_left _ (List.mem_map.mpr ⟨a, List.mem_range.mpr ha, rfl⟩)⟩)

/-- The padding of `V_k`: the second component has no `X^(k+1)` term. -/
theorem fc_padB (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) (hξ : ξ ∈ rtSpace five k)
    (r b : ℕ) (hr : r < 5) (hb : b < k + 2) : fc ξ r 1 (k + 1) b = 0 := by
  rw [← rowValue_pad k r 1 (k + 1) b hr (by omega) (by omega) hb]
  exact rowValue_eq_zero_of_mem five k _ ξ hξ _ (List.mem_flatMap.mpr ⟨r,
    List.mem_range.mpr (show r < 5 from hr),
    List.mem_append_right _ (List.mem_map.mpr ⟨b, List.mem_range.mpr hb, rfl⟩)⟩)

/-! ### Cell terms and faces -/

section Faces

variable (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) (μ : Moments)

/-- Divergence term of cell `r`. -/
def divTerm (r : ℕ) : ℚ :=
  -(five.hx r * five.hy r) * ∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1),
    divC (five.hx r) (five.hy r) (fun a b => fc ξ r 0 a b) (fun a b => fc ξ r 1 a b) a b *
      μ.cell r a b

/-- East side term of cell `r`: the trace `Σₐ A a b` against the east moment. -/
def eastTerm (r : ℕ) : ℚ := ∑ b ∈ range (k + 1), (∑ a ∈ range (k + 2), fc ξ r 0 a b) * μ.east r b

/-- West side term of cell `r`. -/
def westTerm (r : ℕ) : ℚ := ∑ b ∈ range (k + 1), fc ξ r 0 0 b * μ.west r b

/-- North side term of cell `r`. -/
def northTerm (r : ℕ) : ℚ := ∑ a ∈ range (k + 1), (∑ b ∈ range (k + 2), fc ξ r 1 a b) * μ.north r a

/-- South side term of cell `r`. -/
def southTerm (r : ℕ) : ℚ := ∑ a ∈ range (k + 1), fc ξ r 1 a 0 * μ.south r a

/-- The right side of `cell_green` on cell `r` with the moments `μ`. -/
def cellRHS (r : ℕ) : ℚ :=
  divTerm k ξ μ r + five.hy r * eastTerm k ξ μ r - five.hy r * westTerm k ξ μ r +
    five.hx r * northTerm k ξ μ r - five.hx r * southTerm k ξ μ r

theorem div_part :
    ∑ r ∈ range 5, ∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1),
      rowValue five k (.div r a b) ξ * μ.rowTest (.div r a b) = ∑ r ∈ range 5, divTerm k ξ μ r := by
  apply sum_congr rfl; intro r hr
  rw [divTerm, mul_sum]
  apply sum_congr rfl; intro a ha
  rw [mul_sum]
  apply sum_congr rfl; intro b hb
  rw [rowValue_div k r a b (mem_range.mp hr) (mem_range.mp ha) (mem_range.mp hb)]
  simp only [Moments.rowTest]
  ring

theorem face_vertical (L R : ℕ) (hL : L < 5) (hR : R < 5) (hLR : L ≠ R)
    (hy : five.hy L = five.hy R) (h : ∀ m < k + 1, μ.east L m = μ.west R m) :
    ∑ m ∈ range (k + 1), rowValue five k (.vtrace L R none 0 m) ξ * μ.rowTest (.vtrace L R none 0 m) =
      five.hy L * eastTerm k ξ μ L - five.hy R * westTerm k ξ μ R := by
  rw [eastTerm, westTerm, hy, mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl; intro m hm
  rw [mem_range] at hm
  rw [rowValue_vtrace k L R none m hL hR hLR (by omega), h m hm]
  simp only [Moments.rowTest, tieCoeff, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range,
    show m < k + 2 by omega, if_true]
  ring

theorem face_horizontal (B A : ℕ) (hB : B < 5) (hA : A < 5) (hBA : B ≠ A)
    (hx : five.hx B = five.hx A) (h : ∀ m < k + 1, μ.north B m = μ.south A m) :
    ∑ m ∈ range (k + 1), rowValue five k (.htrace B A 1 m) ξ * μ.rowTest (.htrace B A 1 m) =
      five.hx B * northTerm k ξ μ B - five.hx A * southTerm k ξ μ A := by
  rw [northTerm, southTerm, hx, mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl; intro m hm
  rw [mem_range] at hm
  rw [rowValue_htrace k B A m hB hA hBA (by omega), h m hm]
  simp only [Moments.rowTest]
  ring

/-- Exchange of a coefficient sum and a restriction sum. -/
theorem sum_mul_sum_swap (n n' : ℕ) (E : ℕ → ℚ) (T : ℕ → ℕ → ℚ) (w : ℕ → ℚ) :
    ∑ b ∈ range n, E b * ∑ m ∈ range n', T b m * w m =
      ∑ m ∈ range n', (∑ b ∈ range n, E b * T b m) * w m := by
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro m _
  apply sum_congr rfl; intro b _
  ring

theorem sum_sub_mul (n : ℕ) (G W w : ℕ → ℚ) (c : ℚ) :
    ∑ m ∈ range n, (G m - W m) * (c * w m) = c * ∑ m ∈ range n, G m * w m - c * ∑ m ∈ range n, W m * w m := by
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl; intro m _
  ring

theorem face_hanging (hξ : ξ ∈ rtSpace five k)
    (h0 : ∀ b < k + 1, μ.east 0 b = (∑ m ∈ range (k + 1), tieCoeff (some 0) b m * μ.west 1 m +
      ∑ m ∈ range (k + 1), tieCoeff (some 1) b m * μ.west 2 m) / 2) :
    ∑ m ∈ range (k + 1), rowValue five k (.vtrace 0 1 (some 0) 0 m) ξ *
        μ.rowTest (.vtrace 0 1 (some 0) 0 m) +
      ∑ m ∈ range (k + 1), rowValue five k (.vtrace 0 2 (some 1) 0 m) ξ *
        μ.rowTest (.vtrace 0 2 (some 1) 0 m) =
      five.hy 0 * eastTerm k ξ μ 0 - five.hy 1 * westTerm k ξ μ 1 - five.hy 2 * westTerm k ξ μ 2 := by
  set E : ℕ → ℚ := fun b => ∑ a ∈ range (k + 2), fc ξ 0 0 a b with hE
  have htop : (∑ a ∈ range (k + 2), fc ξ 0 0 a (k + 1)) = 0 :=
    sum_eq_zero fun a ha => fc_padA k ξ hξ 0 a (by norm_num) (mem_range.mp ha)
  have hrv : ∀ (j R : ℕ), R < 5 → R ≠ 0 → ∀ m ∈ range (k + 1),
      rowValue five k (.vtrace 0 R (some j) 0 m) ξ * μ.rowTest (.vtrace 0 R (some j) 0 m) =
        ((∑ b ∈ range (k + 1), E b * tieCoeff (some j) b m) - fc ξ R 0 0 m) *
          (five.hy R * μ.west R m) := by
    intro j R hR hR0 m hm
    rw [mem_range] at hm
    rw [rowValue_vtrace k 0 R (some j) m (by norm_num) hR (Ne.symm hR0) (by omega), sum_range_succ,
      htop, zero_mul, add_zero]
    rfl
  have hEast : eastTerm k ξ μ 0 =
      (∑ m ∈ range (k + 1), (∑ b ∈ range (k + 1), E b * tieCoeff (some 0) b m) * μ.west 1 m +
        ∑ m ∈ range (k + 1), (∑ b ∈ range (k + 1), E b * tieCoeff (some 1) b m) * μ.west 2 m) / 2 := by
    have : eastTerm k ξ μ 0 = ∑ b ∈ range (k + 1), E b *
        ((∑ m ∈ range (k + 1), tieCoeff (some 0) b m * μ.west 1 m +
          ∑ m ∈ range (k + 1), tieCoeff (some 1) b m * μ.west 2 m) / 2) :=
      sum_congr rfl fun b hb => by rw [h0 b (mem_range.mp hb)]
    rw [this, ← sum_mul_sum_swap, ← sum_mul_sum_swap, ← sum_add_distrib, sum_div]
    apply sum_congr rfl; intro b _
    ring
  rw [sum_congr rfl (hrv 0 1 (by norm_num) (by norm_num)),
    sum_congr rfl (hrv 1 2 (by norm_num) (by norm_num)), sum_sub_mul, sum_sub_mul, hEast,
    westTerm, westTerm]
  simp only [show five.hy 0 = 1 from rfl, show five.hy 1 = 1 / 2 from rfl,
    show five.hy 2 = 1 / 2 from rfl]
  ring

theorem normal_west (r : ℕ) (hr : r < 5) :
    ∑ m ∈ range (k + 1), rowValue five k (.normal r .west m) ξ * μ.rowTest (.normal r .west m) =
      -five.hy r * westTerm k ξ μ r := by
  rw [westTerm, mul_sum]
  apply sum_congr rfl; intro m hm
  rw [rowValue_normal k r m .west hr (by rw [mem_range] at hm; omega)]
  simp only [Moments.rowTest]
  ring

theorem normal_east (r : ℕ) (hr : r < 5) :
    ∑ m ∈ range (k + 1), rowValue five k (.normal r .east m) ξ * μ.rowTest (.normal r .east m) =
      five.hy r * eastTerm k ξ μ r := by
  rw [eastTerm, mul_sum]
  apply sum_congr rfl; intro m hm
  rw [rowValue_normal k r m .east hr (by rw [mem_range] at hm; omega)]
  simp only [Moments.rowTest]
  ring

theorem normal_south (r : ℕ) (hr : r < 5) :
    ∑ m ∈ range (k + 1), rowValue five k (.normal r .south m) ξ * μ.rowTest (.normal r .south m) =
      -five.hx r * southTerm k ξ μ r := by
  rw [southTerm, mul_sum]
  apply sum_congr rfl; intro m hm
  rw [rowValue_normal k r m .south hr (by rw [mem_range] at hm; omega)]
  simp only [Moments.rowTest]
  ring

theorem normal_north (r : ℕ) (hr : r < 5) :
    ∑ m ∈ range (k + 1), rowValue five k (.normal r .north m) ξ * μ.rowTest (.normal r .north m) =
      five.hx r * northTerm k ξ μ r := by
  rw [northTerm, mul_sum]
  apply sum_congr rfl; intro m hm
  rw [rowValue_normal k r m .north hr (by rw [mem_range] at hm; omega)]
  simp only [Moments.rowTest]
  ring

end Faces

theorem list_sum_range (n : ℕ) (f : ℕ → ℚ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem list_sum_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℚ) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

theorem sum_range_five (f : ℕ → ℚ) : ∑ r ∈ range 5, f r = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp [sum_range_succ]

/-- The native rows of the five cells as divergence, face and exterior sums. -/
theorem nativeRows_sum (k : ℕ) (g : Row → ℚ) :
    ((nativeRows five k).map g).sum =
      ∑ r ∈ range 5, ∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1), g (.div r a b) +
      (∑ m ∈ range (k + 1), g (.vtrace 0 1 (some 0) 0 m) +
        ∑ m ∈ range (k + 1), g (.vtrace 0 2 (some 1) 0 m) +
        ∑ m ∈ range (k + 1), g (.vtrace 1 3 none 0 m) +
        ∑ m ∈ range (k + 1), g (.vtrace 2 4 none 0 m)) +
      (∑ m ∈ range (k + 1), g (.htrace 1 2 1 m) + ∑ m ∈ range (k + 1), g (.htrace 3 4 1 m)) +
      (∑ m ∈ range (k + 1), g (.normal 0 .west m) + ∑ m ∈ range (k + 1), g (.normal 3 .east m) +
        ∑ m ∈ range (k + 1), g (.normal 4 .east m) + ∑ m ∈ range (k + 1), g (.normal 0 .south m) +
        ∑ m ∈ range (k + 1), g (.normal 1 .south m) + ∑ m ∈ range (k + 1), g (.normal 3 .south m) +
        ∑ m ∈ range (k + 1), g (.normal 0 .north m) + ∑ m ∈ range (k + 1), g (.normal 2 .north m) +
        ∑ m ∈ range (k + 1), g (.normal 4 .north m)) := by
  simp only [nativeRows, divRows, vtraceRows, htraceRows, normalRows, List.map_append,
    List.sum_append, list_sum_flatMap, List.map_map, Function.comp_def, list_sum_range, five,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
  ring

/-- Face assembly on the five cells: for moments `μ` with matching traces on the four conforming
interior faces and the halves relation on the coarse east face, the sum of the cell right sides
equals the native row sum with the row tests of `μ`. -/
theorem assembly (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) (hξ : ξ ∈ rtSpace five k)
    (μ : Moments)
    (h13 : ∀ m < k + 1, μ.east 1 m = μ.west 3 m) (h24 : ∀ m < k + 1, μ.east 2 m = μ.west 4 m)
    (h12 : ∀ m < k + 1, μ.north 1 m = μ.south 2 m) (h34 : ∀ m < k + 1, μ.north 3 m = μ.south 4 m)
    (h0 : ∀ b < k + 1, μ.east 0 b = (∑ m ∈ range (k + 1), tieCoeff (some 0) b m * μ.west 1 m +
      ∑ m ∈ range (k + 1), tieCoeff (some 1) b m * μ.west 2 m) / 2) :
    ∑ r ∈ range 5, cellRHS k ξ μ r =
      ((nativeRows five k).map fun row => rowValue five k row ξ * μ.rowTest row).sum := by
  have ed := div_part k ξ μ
  have ev := face_hanging k ξ μ hξ h0
  have e13 := face_vertical k ξ μ 1 3 (by norm_num) (by norm_num) (by norm_num) rfl h13
  have e24 := face_vertical k ξ μ 2 4 (by norm_num) (by norm_num) (by norm_num) rfl h24
  have e12 := face_horizontal k ξ μ 1 2 (by norm_num) (by norm_num) (by norm_num) rfl h12
  have e34 := face_horizontal k ξ μ 3 4 (by norm_num) (by norm_num) (by norm_num) rfl h34
  have n1 := normal_west k ξ μ 0 (by norm_num)
  have n2 := normal_east k ξ μ 3 (by norm_num)
  have n3 := normal_east k ξ μ 4 (by norm_num)
  have n4 := normal_south k ξ μ 0 (by norm_num)
  have n5 := normal_south k ξ μ 1 (by norm_num)
  have n6 := normal_south k ξ μ 3 (by norm_num)
  have n7 := normal_north k ξ μ 0 (by norm_num)
  have n8 := normal_north k ξ μ 2 (by norm_num)
  have n9 := normal_north k ξ μ 4 (by norm_num)
  rw [nativeRows_sum]
  simp only [sum_range_five, cellRHS] at ed ⊢
  linear_combination -(ed + ev + e13 + e24 + e12 + e34 + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9)

/-! ### Work on the five cells -/

/-- The work of a monomial pairing matrix as a nested sum over coefficients. -/
theorem work_eq_sum {n k p : ℕ} (P : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℚ)
    (Mx : Matrix (Fin (scalarSize n p)) (Fin (fieldSize five.rects.length k)) ℚ)
    (hM : ∀ s j, Mx s j = P (decodeField k j.val).1 (decodeField k j.val).2.1
      (decodeField k j.val).2.2.1 (decodeField k j.val).2.2.2 (decodeScalar p s.val).1
      (decodeScalar p s.val).2.1 (decodeScalar p s.val).2.2)
    (ξ : Fin (fieldSize five.rects.length k) → ℚ) (v : Fin (scalarSize n p) → ℚ) :
    v ⬝ᵥ (Mx *ᵥ ξ) = ∑ ρ ∈ range n, ∑ e ∈ range (p + 1), ∑ d ∈ range (p + 1),
      (∑ r ∈ range 5, ∑ c ∈ range 2, ∑ a ∈ range (k + 2), ∑ b ∈ range (k + 2),
        P r c a b ρ e d * fc ξ r c a b) * sc v ρ e d := by
  have hw : ∀ s : Fin (scalarSize n p), (Mx *ᵥ ξ) s = (match decodeScalar p s.val with
      | (ρ, e, d) => ∑ r ∈ range 5, ∑ c ∈ range 2, ∑ a ∈ range (k + 2), ∑ b ∈ range (k + 2),
          P r c a b ρ e d * fc ξ r c a b) := by
    intro s
    rcases hs : decodeScalar p s.val with ⟨ρ, e, d⟩
    simp only [mulVec, dotProduct, hM, hs]
    exact sum_field k (fun r c a b => P r c a b ρ e d) ξ
  calc v ⬝ᵥ (Mx *ᵥ ξ) = ∑ s, (match decodeScalar p s.val with
      | (ρ, e, d) => ∑ r ∈ range 5, ∑ c ∈ range 2, ∑ a ∈ range (k + 2), ∑ b ∈ range (k + 2),
          P r c a b ρ e d * fc ξ r c a b) * v s := by
        simp only [dotProduct]
        exact sum_congr rfl fun s _ => by rw [hw s, mul_comm]
    _ = _ := sum_scalar n p (fun ρ e d => ∑ r ∈ range 5, ∑ c ∈ range 2, ∑ a ∈ range (k + 2),
          ∑ b ∈ range (k + 2), P r c a b ρ e d * fc ξ r c a b) v

theorem sum_range_two (f : ℕ → ℚ) : ∑ c ∈ range 2, f c = f 0 + f 1 := by
  simp [sum_range_succ]

/-- A ratio with numerator `e` drops the guard `1 ≤ e`. -/
theorem ite_one_le (e : ℕ) (x y : ℚ) :
    (if 1 ≤ e then x * e / y else 0) = x * e / y := by
  split_ifs with h
  · rfl
  · simp [show e = 0 by omega]

theorem pairEntry5_sum (k ρ : ℕ) (hρ : ρ < 5) (ξ : Fin (fieldSize five.rects.length k) → ℚ)
    (e d : ℕ) :
    ∑ r ∈ range 5, ∑ c ∈ range 2, ∑ a ∈ range (k + 2), ∑ b ∈ range (k + 2),
        pairEntry5 r c a b ρ e d * fc ξ r c a b =
      ∑ a ∈ range (k + 2), ∑ b ∈ range (k + 2),
        (fc ξ ρ 0 a b * (five.hy ρ * e / ((a + e) * (b + d + 1))) +
          fc ξ ρ 1 a b * (five.hx ρ * d / ((a + e + 1) * (b + d)))) := by
  rw [sum_eq_single ρ (fun r _ hr => by simp [pairEntry5, hr])
    (fun h => absurd (mem_range.mpr hρ) h), sum_range_two, ← sum_add_distrib]
  apply sum_congr rfl; intro a _
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro b _
  unfold pairEntry5
  rw [if_pos rfl, if_pos rfl, if_pos rfl, if_neg one_ne_zero, ite_one_le, ite_one_le]
  ring

theorem sum_reorder (n q : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℚ) (V : ℕ → ℕ → ℚ) :
    ∑ e ∈ range q, ∑ d ∈ range q, (∑ a ∈ range n, ∑ b ∈ range n, F a b e d) * V e d =
      ∑ a ∈ range n, ∑ b ∈ range n, ∑ e ∈ range q, ∑ d ∈ range q, F a b e d * V e d := by
  simp only [sum_mul]
  calc _ = ∑ e ∈ range q, ∑ a ∈ range n, ∑ b ∈ range n, ∑ d ∈ range q, F a b e d * V e d := by
        apply sum_congr rfl; intro e _
        rw [sum_comm]; apply sum_congr rfl; intro a _; rw [sum_comm]
    _ = _ := by
        rw [sum_comm]; apply sum_congr rfl; intro a _; rw [sum_comm]

theorem five_hx_ne (r : ℕ) (hr : r < 5) : five.hx r ≠ 0 := by
  interval_cases r <;> norm_num [Mesh.hx, five]

theorem five_hy_ne (r : ℕ) (hr : r < 5) : five.hy r ≠ 0 := by
  interval_cases r <;> norm_num [Mesh.hy, five]

/-- The work on the five cells is the sum of the cell right sides. -/
theorem five_decomp (k p : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ)
    (hξ : ξ ∈ rtSpace five k) (v : Fin (scalarSize 5 p) → ℚ) :
    v ⬝ᵥ (pairMatrix5 k p *ᵥ ξ) = ∑ r ∈ range 5, cellRHS k ξ (fiveMoments p v) r := by
  rw [work_eq_sum pairEntry5 (pairMatrix5 k p) (fun _ _ => rfl) ξ v]
  apply sum_congr rfl; intro ρ hρ
  rw [mem_range] at hρ
  simp only [pairEntry5_sum k ρ hρ ξ]
  rw [sum_reorder]
  refine Eq.trans ?_ (cell_green (k + 1) (p + 1) (five.hx ρ) (five.hy ρ) (five_hx_ne ρ hρ)
    (five_hy_ne ρ hρ) (fun a b => fc ξ ρ 0 a b) (fun a b => fc ξ ρ 1 a b) (fun e d => sc v ρ e d)
    (fun a ha => fc_padA k ξ hξ ρ a hρ ha) (fun b hb => fc_padB k ξ hξ ρ b hρ hb))
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro e _
  apply sum_congr rfl; intro d _
  ring

/-! ### Ties -/

/-- Value of a vertical tie on a broken scalar. -/
theorem scalar_vslice {n p : ℕ} (v : Fin (scalarSize n p) → ℚ) (L R m : ℕ) (T : ℕ → ℚ)
    (hL : L < n) (hR : R < n) (hLR : L ≠ R) (hm : m < p + 1) :
    ∑ ρ ∈ range n, ∑ e ∈ range (p + 1), ∑ d ∈ range (p + 1),
      ((if ρ = L then T d else 0) - (if ρ = R ∧ e = 0 ∧ d = m then 1 else 0)) * sc v ρ e d =
      ∑ e ∈ range (p + 1), ∑ d ∈ range (p + 1), sc v L e d * T d - sc v R 0 m := by
  have h : ∀ ρ e d, ((if ρ = L then T d else 0) - (if ρ = R ∧ e = 0 ∧ d = m then 1 else 0)) *
      sc v ρ e d = (if ρ = L then sc v ρ e d * T d else 0) -
        (if ρ = R then (if e = 0 ∧ d = m then sc v ρ e d else 0) else 0) := by
    intro ρ e d
    by_cases hρL : ρ = L <;> by_cases hρR : ρ = R
    all_goals first
      | exact absurd (hρL.symm.trans hρR) hLR
      | simp [hρL, hρR, hLR, sub_mul, mul_comm]
  simp only [h, sum_sub_distrib]
  rw [sum_eq_single L (fun ρ _ hρ => by simp [hρ]) (fun h => absurd (mem_range.mpr hL) h),
    sum_eq_single R (fun ρ _ hρ => by simp [hρ]) (fun h => absurd (mem_range.mpr hR) h)]
  simp [ite_and, hm]

/-- Value of a horizontal continuity row on a broken scalar. -/
theorem scalar_hslice {n p : ℕ} (v : Fin (scalarSize n p) → ℚ) (B A m : ℕ)
    (hB : B < n) (hA : A < n) (hBA : B ≠ A) (hm : m < p + 1) :
    ∑ ρ ∈ range n, ∑ e ∈ range (p + 1), ∑ d ∈ range (p + 1),
      ((if ρ = B ∧ e = m then 1 else 0) - (if ρ = A ∧ d = 0 ∧ e = m then 1 else 0)) * sc v ρ e d =
      ∑ d ∈ range (p + 1), sc v B m d - sc v A m 0 := by
  have h : ∀ ρ e d, ((if ρ = B ∧ e = m then 1 else 0) - (if ρ = A ∧ d = 0 ∧ e = m then 1 else 0)) *
      sc v ρ e d = (if ρ = B then (if e = m then sc v ρ e d else 0) else 0) -
        (if ρ = A then (if e = m ∧ d = 0 then sc v ρ e d else 0) else 0) := by
    intro ρ e d
    by_cases hρB : ρ = B <;> by_cases hρA : ρ = A
    all_goals first
      | exact absurd (hρB.symm.trans hρA) hBA
      | simp [hρB, hρA, hBA, Ne.symm hBA, and_comm]
  simp only [h, sum_sub_distrib]
  rw [sum_eq_single B (fun ρ _ hρ => by simp [hρ]) (fun h => absurd (mem_range.mpr hB) h),
    sum_eq_single A (fun ρ _ hρ => by simp [hρ]) (fun h => absurd (mem_range.mpr hA) h)]
  simp [ite_and, hm]

theorem tied_zero (p : ℕ) (v : Fin (scalarSize 5 p) → ℚ)
    (hv : v ∈ LinearMap.ker (tiedMatrix p).mulVecLin) (row : TiedRow) (hrow : row ∈ tiedRows p) :
    ∑ ρ ∈ range 5, ∑ e ∈ range (p + 1), ∑ d ∈ range (p + 1), row.entry ρ e d * sc v ρ e d = 0 := by
  rw [← sum_scalar 5 p row.entry v]
  exact (mem_ker_listMatrix_iff (tiedEnt p) (tiedRows p) _ v).mp hv row hrow

/-- A vertical tie of `S_p` in coefficients. -/
theorem tied_vtie (p : ℕ) (v : Fin (scalarSize 5 p) → ℚ)
    (hv : v ∈ LinearMap.ker (tiedMatrix p).mulVecLin) (L R : ℕ) (half : Option ℕ)
    (hL : L < 5) (hR : R < 5) (hLR : L ≠ R) (hf : (L, R, half) ∈ five.vfaces) (m : ℕ)
    (hm : m < p + 1) :
    ∑ e ∈ range (p + 1), ∑ d ∈ range (p + 1), sc v L e d * tieCoeff half d m = sc v R 0 m := by
  have h := tied_zero p v hv (.vtie L R half m) (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨(L, R, half), hf, List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩⟩))
  simp only [TiedRow.entry] at h
  rw [scalar_vslice v L R m (fun d => tieCoeff half d m) hL hR hLR hm] at h
  linarith

/-- A horizontal continuity row of `S_p` in coefficients. -/
theorem tied_hcont (p : ℕ) (v : Fin (scalarSize 5 p) → ℚ)
    (hv : v ∈ LinearMap.ker (tiedMatrix p).mulVecLin) (B A : ℕ)
    (hB : B < 5) (hA : A < 5) (hBA : B ≠ A) (hf : (B, A) ∈ five.hfaces) (m : ℕ) (hm : m < p + 1) :
    ∑ d ∈ range (p + 1), sc v B m d = sc v A m 0 := by
  have h := tied_zero p v hv (.hcont B A m) (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨(B, A), hf, List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩⟩))
  simp only [TiedRow.entry] at h
  rw [scalar_hslice v B A m hB hA hBA hm] at h
  linarith

theorem east_eq_west {n p : ℕ} (v : Fin (scalarSize n p) → ℚ) (L R : ℕ)
    (h : ∀ m < p + 1, ∑ e ∈ range (p + 1), sc v L e m = sc v R 0 m) (b : ℕ) :
    eastMoment p v L b = westMoment p v R b :=
  sum_congr rfl fun d hd => by rw [h d (mem_range.mp hd)]

theorem north_eq_south {n p : ℕ} (v : Fin (scalarSize n p) → ℚ) (B A : ℕ)
    (h : ∀ m < p + 1, ∑ d ∈ range (p + 1), sc v B m d = sc v A m 0) (a : ℕ) :
    northMoment p v B a = southMoment p v A a :=
  sum_congr rfl fun e he => by rw [h e (mem_range.mp he)]

/-- A conforming vertical tie identifies the east trace of the left cell with the west trace of
the right cell. -/
theorem trace_of_none {n p : ℕ} (v : Fin (scalarSize n p) → ℚ) (L R m : ℕ) (hm : m < p + 1)
    (h : ∑ e ∈ range (p + 1), ∑ d ∈ range (p + 1), sc v L e d * tieCoeff none d m = sc v R 0 m) :
    ∑ e ∈ range (p + 1), sc v L e m = sc v R 0 m := by
  rw [← h]
  simp [tieCoeff, hm]

/-- The east moment of the coarse cell from the two tied halves. -/
theorem east_halves {p : ℕ} (v : Fin (scalarSize 5 p) → ℚ) (k : ℕ)
    (h0 : ∀ m < p + 1, ∑ e ∈ range (p + 1), ∑ d ∈ range (p + 1), sc v 0 e d * tieCoeff (some 0) d m =
      sc v 1 0 m)
    (h1 : ∀ m < p + 1, ∑ e ∈ range (p + 1), ∑ d ∈ range (p + 1), sc v 0 e d * tieCoeff (some 1) d m =
      sc v 2 0 m) (b : ℕ) (hb : b < k + 1) :
    eastMoment p v 0 b = (∑ m ∈ range (k + 1), tieCoeff (some 0) b m * westMoment p v 1 m +
      ∑ m ∈ range (k + 1), tieCoeff (some 1) b m * westMoment p v 2 m) / 2 := by
  have hh := halves_coeff (k + 1) (p + 1) (fun b' => if b' = b then 1 else 0)
    (fun d => ∑ e ∈ range (p + 1), sc v 0 e d)
  have hg : ∀ (j R : ℕ), (∀ m < p + 1, ∑ e ∈ range (p + 1), ∑ d ∈ range (p + 1),
      sc v 0 e d * tieCoeff (some j) d m = sc v R 0 m) → ∀ m : ℕ,
      ∑ m' ∈ range (p + 1), (∑ d ∈ range (p + 1), (∑ e ∈ range (p + 1), sc v 0 e d) *
        tieCoeff (some j) d m') / (m + m' + 1) = westMoment p v R m := by
    intro j R hj m
    refine sum_congr rfl fun m' hm' => ?_
    rw [← hj m' (mem_range.mp hm'), sum_comm]
    simp only [sum_mul]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range, hb, if_true, hg 0 1 h0,
    hg 1 2 h1] at hh
  rw [eastMoment, hh]

/-- The patch Green identity on the five cells, for every `k` and `p`. -/
theorem patch_green_identity (k p : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ)
    (hξ : ξ ∈ rtSpace five k) (v : Fin (scalarSize 5 p) → ℚ)
    (hv : v ∈ LinearMap.ker (tiedMatrix p).mulVecLin) :
    v ⬝ᵥ (pairMatrix5 k p *ᵥ ξ) =
      ((nativeRows five k).map fun row => rowValue five k row ξ * rowTest p v row).sum := by
  have tv := tied_vtie p v hv
  have th := tied_hcont p v hv
  have hn : ∀ L R, L < 5 → R < 5 → L ≠ R → (L, R, (none : Option ℕ)) ∈ five.vfaces →
      ∀ m < p + 1, ∑ e ∈ range (p + 1), sc v L e m = sc v R 0 m :=
    fun L R hL hR hLR hf m hm => trace_of_none v L R m hm (tv L R none hL hR hLR hf m hm)
  rw [five_decomp k p ξ hξ v]
  exact assembly k ξ hξ (fiveMoments p v)
    (fun m _ => east_eq_west v 1 3 (hn 1 3 (by norm_num) (by norm_num) (by norm_num)
      (by simp [five])) m)
    (fun m _ => east_eq_west v 2 4 (hn 2 4 (by norm_num) (by norm_num) (by norm_num)
      (by simp [five])) m)
    (fun m _ => north_eq_south v 1 2 (th 1 2 (by norm_num) (by norm_num) (by norm_num)
      (by simp [five])) m)
    (fun m _ => north_eq_south v 3 4 (th 3 4 (by norm_num) (by norm_num) (by norm_num)
      (by simp [five])) m)
    (east_halves v k (tv 0 1 (some 0) (by norm_num) (by norm_num) (by norm_num) (by simp [five]))
      (tv 0 2 (some 1) (by norm_num) (by norm_num) (by norm_num) (by simp [five])))

/-- Every native defect coefficient of a field of `nativeKernel five k` vanishes. -/
theorem rowValue_native_zero (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ)
    (hξ : ξ ∈ nativeKernel five k) (row : Row) (hrow : row ∈ nativeRows five k) :
    rowValue five k row ξ = 0 := by
  have h : ξ ∈ LinearMap.ker (padded five k (nativeRows five k)).mulVecLin := hξ
  rw [ker_padded] at h
  exact (mem_ker_listMatrix_iff _ _ _ _).mp h row (List.mem_append_right _ hrow)

/-- Corollary: a field of `nativeKernel five k` does zero `pairMatrix5` work against every element
of `ker tiedMatrix p`, for every `k` and `p`. -/
theorem native_work_zero (k p : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ)
    (hξ : ξ ∈ nativeKernel five k) (v : Fin (scalarSize 5 p) → ℚ)
    (hv : v ∈ LinearMap.ker (tiedMatrix p).mulVecLin) :
    v ⬝ᵥ (pairMatrix5 k p *ᵥ ξ) = 0 := by
  rw [patch_green_identity k p ξ (padded_le_rtSpace five k _ hξ) v hv]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hx
  rw [rowValue_native_zero k ξ hξ row hrow, zero_mul]

/-! ### Control: the tie matters -/

/-- The control field of `V_0`: the constant first component `1` on `C0`, zero elsewhere. -/
def tieControlField : Fin (fieldSize five.rects.length 0) → ℚ := toVec _ [(0, 1)]

/-- The control test of degree `0`: the indicator of `K00`. It breaks the tie on the lower half of
the coarse face. -/
def tieControlTest : Fin (scalarSize 5 0) → ℚ := toVec _ [(1, 1)]

theorem tieControlField_mem : tieControlField ∈ rtSpace five 0 :=
  toVec_mem_ker (fieldEnt five 0) (padRows five.rects.length 0) _ _ (by decide +kernel)

theorem tieControlTest_not_tied : tieControlTest ∉ LinearMap.ker (tiedMatrix 0).mulVecLin := by
  intro h
  have := tied_vtie 0 tieControlTest h 0 1 (some 0) (by norm_num) (by norm_num) (by norm_num)
    (by simp [five]) 0 (by norm_num)
  revert this
  decide +kernel

/-- Instance `k = 0`, `p = 0`: the control does zero work. -/
theorem tieControl_work : tieControlTest ⬝ᵥ (pairMatrix5 0 0 *ᵥ tieControlField) = 0 := by
  decide +kernel

/-- Instance `k = 0`, `p = 0`: the native row sum of the control is `1/2`, from the lower hanging
half (row value `1`, row test `1/2`). -/
theorem tieControl_rows :
    ((nativeRows five 0).map fun row => rowValue five 0 row tieControlField *
      rowTest 0 tieControlTest row).sum = 1 / 2 := by
  decide +kernel

/-- Control at `k = 0`, `p = 0`: for a test outside `ker tiedMatrix 0` the identity of
`patch_green_identity` fails. -/
theorem green_needs_tie : ∃ ξ ∈ rtSpace five 0, ∃ v : Fin (scalarSize 5 0) → ℚ,
    v ∉ LinearMap.ker (tiedMatrix 0).mulVecLin ∧ v ⬝ᵥ (pairMatrix5 0 0 *ᵥ ξ) ≠
      ((nativeRows five 0).map fun row => rowValue five 0 row ξ * rowTest 0 v row).sum := by
  refine ⟨tieControlField, tieControlField_mem, tieControlTest, tieControlTest_not_tied, ?_⟩
  rw [tieControl_work, tieControl_rows]
  norm_num

end Navier.HangingFaceFlux.RepairContract.PhysicalRTk
