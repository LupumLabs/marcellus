import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.OneDimForm

/-! Two certificates of the same one-dimensional form, `OneDim.xForm 4 12 _`: degree `p = 4` on the
partition `0, 1, 3/2, 2`, dimension `13`, threshold `1/12`.

* The integer congruence check (`witness4_accepted`) with a square witness of entries of
  magnitude at most `2^9` gives `sigPos = 3` and `sigNeg = 10` (`xForm_4_inertia`).
* `RatInertiaCertificate.checkAttained` (`attained4_accepted`) with the exact factor
  `xForm 4 12 _ = Lᵀ diag(d) L`, its inverse and weights with ten negative entries gives mode count
  `10` below `0` against the zero reference (`xForm_4_modeCount_attained`). -/

open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount

namespace OneDim

/-- A square rational matrix stored by rows: entry `(i, j)` is entry `j` of row `i`, zero when
the row or the entry is missing. -/
def ofRows (n : ℕ) (rows : List (List ℚ)) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => (rows.getD i []).getD j 0

/-- Columns of the congruence witness for `xScaled 4 12 _`. -/
def witness4 : List (List ℤ) := [
  ([0, 8, -293, 288, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
  ([-109, -144, 33, 159, -46, 0, -1, -5, 0, 0, 8, 0, 0] : List ℤ),
  ([71, -5, 121, 178, 15, -1, 0, 10, 0, 0, 25, 0, 0] : List ℤ),
  ([116, -85, -10, -2, 9, -6, 0, -16, 0, 0, -2, 0, 0] : List ℤ),
  ([-12, 1, 14, -21, 3, 3, 1, -13, 1, -1, 5, -2, 1] : List ℤ),
  ([6, 5, -7, -12, 0, -1, -1, 0, -4, 0, 2, -2, 1] : List ℤ),
  ([-3, -3, -13, -17, 0, 0, 0, -2, 2, 1, -4, 1, 2] : List ℤ),
  ([-5, -6, -14, 24, -1, 1, 1, -6, 1, 1, 3, -4, -1] : List ℤ),
  ([-27, -36, 32, -31, -6, 2, 2, -9, -3, 1, 3, 2, 0] : List ℤ),
  ([-109, -28, -60, 99, -28, -3, 2, 21, 0, 0, -10, -1, 0] : List ℤ),
  ([-483, 496, 62, -512, 8, -5, 0, -15, 0, 0, 12, 1, 0] : List ℤ),
  ([103, 102, -10, -103, -28, 0, 0, -1, 0, 0, 1, 0, 0] : List ℤ),
  ([0, -8, -290, -285, 0, 0, 0, 0, 0, 0, 1, 0, 0] : List ℤ)]

theorem witness4_accepted :
    rowsCheck (3 * 4 + 1) (xScaled 4 12 (by norm_num)) witness4 = true ∧
      rowsPosCount (3 * 4 + 1) (xScaled 4 12 (by norm_num)) witness4 = 3 ∧
      rowsNegCount (3 * 4 + 1) (xScaled 4 12 (by norm_num)) witness4 = 10 ∧
      ∀ i k, (scaledEntry 4 12 (by norm_num) i k).den = 1 := by
  decide +kernel

/-- Inertia of `xForm 4 12 _` cast to `ℝ` by the congruence check: `sigPos = 3`, `sigNeg = 10`. -/
theorem xForm_4_inertia :
    sigPos ((xForm 4 12 (by norm_num)).map ((↑) : ℚ → ℝ)).toQuadraticForm' = 3 ∧
      sigNeg ((xForm 4 12 (by norm_num)).map ((↑) : ℚ → ℝ)).toQuadraticForm' = 10 := by
  obtain ⟨hcheck, hpos, hneg, hden⟩ := witness4_accepted
  have hequiv := xForm_equivalent (by norm_num) hden
  obtain ⟨hp, hn⟩ := inertia_of_rowsCheck (xScaled_symm 4 12 (by norm_num)) hcheck
  exact ⟨hequiv.sigPos_eq.trans (hp.trans hpos), hequiv.sigNeg_eq.trans (hn.trans hneg)⟩

/-- Rows of the exact factor `L` with `xForm 4 12 _ = Lᵀ diag(d) L`. -/
def factor4 : List (List ℚ) := [
  ([0, 0, 0, 0, 9/91, 0, 1, 0, 0, 0, 0, 0, 0] : List ℚ),
  ([-7/50, 7/50, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] : List ℚ),
  ([-91/40, -91/40, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] : List ℚ),
  ([0, 0, 0, 0, 0, 0, 0, 9/406, 0, 1, 0, 0, 0] : List ℚ),
  ([0, -7/260, 7/260, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] : List ℚ),
  ([0, 203/1135, 203/1135, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] : List ℚ),
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9/406, 0, 1] : List ℚ),
  ([0, 0, -7/260, 7/260, 0, 0, 0, 0, 0, 0, 0, 1, 0] : List ℚ),
  ([0, 0, 203/1135, 203/1135, 0, 0, 0, 0, 0, 0, 1, 0, 0] : List ℚ),
  ([1, 1093/1037, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℚ),
  ([0, 1, 214803143/104886565, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℚ),
  ([0, 0, 1, -21726098187535/37517683253467, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℚ),
  ([0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℚ)]

/-- The weights `d` of the exact factor. -/
def weights4 : List ℚ := [
  -91/45, -25/21, 20/91, -203/45, -65/21, -1135/812, -203/45, -65/21, -1135/812, -1037/1200,
  20977313/146888976, -37517683253467/74284860795600, 40579802358158/187588416267335]

/-- Rows of `L⁻¹`. -/
def factorInverse4 : List (List ℚ) := [
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1093/1037, 226402927/104886565,
    46896875895853/37517683253467] : List ℚ),
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -214803143/104886565,
    -44494108237877/37517683253467] : List ℚ),
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 21726098187535/37517683253467] : List ℚ),
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : List ℚ),
  ([0, 0, 1, 0, 0, 0, 0, 0, 0, 91/40, -637/5185, 18849649/74918975,
    27331482109477/187588416267335] : List ℚ),
  ([0, 1, 0, 0, 0, 0, 0, 0, 0, 7/50, -1491/5185, 44120607/74918975,
    63973688893611/187588416267335] : List ℚ),
  ([1, 0, -9/91, 0, 0, 0, 0, 0, 0, -9/40, 63/5185, -1864251/74918975,
    -2703113615223/187588416267335] : List ℚ),
  ([0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -203/1135, 14042206/74918975,
    20360819560438/187588416267335] : List ℚ),
  ([0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 7/260, -6147879/74918975,
    -8914258557267/187588416267335] : List ℚ),
  ([0, 0, 0, 1, 0, -9/406, 0, 0, 0, 0, 9/2270, -2178963/524432825,
    -451348216857/187588416267335] : List ℚ),
  ([0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -203/1135, -52980121729178/187588416267335] : List ℚ),
  ([0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 7/260, -2125790297337/187588416267335] : List ℚ),
  ([0, 0, 0, 0, 0, 0, 1, 0, -9/406, 0, 0, 9/2270, 1174436195967/187588416267335] : List ℚ)]

/-- The exact factor certificate of `xForm 4 12 _`. -/
def attained4 : RatInertiaCertificate (3 * 4 + 1) where
  A := xForm 4 12 (by norm_num)
  L := ofRows (3 * 4 + 1) factor4
  d := fun i => weights4.getD i 0
  inverse := some (ofRows (3 * 4 + 1) factorInverse4)

theorem attained4_accepted : attained4.checkAttained = true ∧ attained4.negCount = 10 := by
  decide +kernel

/-- Mode count of `xForm 4 12 _` cast to `ℝ` below `0` against the zero reference, by
`checkAttained`: `10`. -/
theorem xForm_4_modeCount_attained :
    modeCount ((xForm 4 12 (by norm_num)).map ((↑) : ℚ → ℝ)).toQuadraticForm' 0 0 = 10 := by
  obtain ⟨h, hneg⟩ := attained4_accepted
  rw [← hneg]
  exact attained4.modeCount_eq_of_checkAttained h (LinearEquiv.refl ℝ _) fun x => by
    simp [matrixForm_apply, RatInertiaCertificate.realA, attained4]

end OneDim

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount
