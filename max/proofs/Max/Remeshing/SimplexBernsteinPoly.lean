import Max.Remeshing.SimplexBernstein

/-!
# Products, lifts and diagonals of bivariate data

Operations on the data of `Max.SimplexBernstein`, each with its evaluation: `mul` multiplies two
polynomials, `sub` subtracts, `sumTables` adds a list of tables, `liftS p` and `liftT p` read a
polynomial `p` of one variable as a polynomial in the first or the second variable, and
`diagonal P` is the polynomial `a ↦ P(a, a)` of one variable. `leastEntry` is the least entry of a
table, and `le_of_leastEntry` turns it into a lower bound on every entry.
-/

namespace Max.SimplexBernstein

set_option autoImplicit false

variable {α : Type*} [CommRing α]

/-- Data of the product of `∑ r b z^b` and the polynomial `Q` (`evalWith_mulRow`). -/
def mulRow (r : List α) (Q : List (List α)) : List (List α) :=
  r.foldr (fun c acc => add (smul c Q) (shiftZ acc)) []

/-- Data of the product of the polynomials `P` and `Q` (`evalWith_mul`). -/
def mul (P Q : List (List α)) : List (List α) :=
  P.foldr (fun r acc => add (mulRow r Q) (shiftX acc)) []

/-- Data of `P - Q`: `add P (smul (-1) Q)` (`evalWith_sub`). -/
def sub (P Q : List (List α)) : List (List α) := add P (smul (-1) Q)

/-- Data of the sum of a list of polynomials, `[]` for the empty list (`evalWith_sumTables`). -/
def sumTables (l : List (List (List α))) : List (List α) := l.foldr add []

/-- `p.map ([·])`: the polynomial `p` of one variable read in the first variable
(`evalWith_liftS`). -/
def liftS (p : List α) : List (List α) := p.map ([·])

/-- `[p]`: the polynomial `p` of one variable read in the second variable (`evalWith_liftT`). -/
def liftT (p : List α) : List (List α) := [p]

/-- Coefficients of the polynomial `a ↦ P(a, a)` of one variable (`rowEval_diagonal`). -/
def diagonal (P : List (List α)) : List α := P.foldr (fun r acc => addRow r (0 :: acc)) []

variable (f : α →+* ℝ)

theorem evalWith_mulRow (r : List α) (Q : List (List α)) (x z : ℝ) :
    evalWith f (mulRow r Q) x z = rowEval f r z * evalWith f Q x z := by
  induction r with
  | nil => simp [mulRow, evalWith, rowEval]
  | cons c r ih =>
    simp only [mulRow, List.foldr_cons] at ih ⊢
    rw [evalWith_add, evalWith_smul, evalWith_shiftZ, ih, rowEval]
    ring

theorem evalWith_mul (P Q : List (List α)) (x z : ℝ) :
    evalWith f (mul P Q) x z = evalWith f P x z * evalWith f Q x z := by
  induction P with
  | nil => simp [mul, evalWith]
  | cons r P ih =>
    simp only [mul, List.foldr_cons] at ih ⊢
    rw [evalWith_add, evalWith_mulRow, evalWith_shiftX, ih, evalWith]
    ring

theorem evalWith_sub (P Q : List (List α)) (x z : ℝ) :
    evalWith f (sub P Q) x z = evalWith f P x z - evalWith f Q x z := by
  rw [sub, evalWith_add, evalWith_smul, map_neg, map_one]
  ring

theorem evalWith_sumTables (l : List (List (List α))) (x z : ℝ) :
    evalWith f (sumTables l) x z = (l.map fun P => evalWith f P x z).sum := by
  induction l with
  | nil => simp [sumTables, evalWith]
  | cons P l ih =>
    simp only [sumTables, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [evalWith_add, ih]

theorem evalWith_liftS (p : List α) (x z : ℝ) : evalWith f (liftS p) x z = rowEval f p x := by
  induction p with
  | nil => simp [liftS, evalWith, rowEval]
  | cons c p ih =>
    simp only [liftS, List.map_cons, evalWith, rowEval] at ih ⊢
    rw [ih]
    ring

theorem evalWith_liftT (p : List α) (x z : ℝ) : evalWith f (liftT p) x z = rowEval f p z := by
  simp [liftT, evalWith]

theorem rowEval_diagonal (P : List (List α)) (a : ℝ) :
    rowEval f (diagonal P) a = evalWith f P a a := by
  induction P with
  | nil => simp [diagonal, rowEval, evalWith]
  | cons r P ih =>
    simp only [diagonal, List.foldr_cons] at ih ⊢
    rw [rowEval_addRow, rowEval, ih, map_zero, zero_add, evalWith]

/-- The least entry of a table, `none` when it has no entries. For the tables of `bernstein` and
`bernsteinAffine` it is a lower bound only under the hypotheses of `le_eval_of_bernstein` and
`le_eval_affine_of_bernstein`. -/
def leastEntry (T : List (List ℚ)) : Option ℚ := T.flatten.min?

theorem le_of_leastEntry {T : List (List ℚ)} {m : ℚ} (h : leastEntry T = some m) :
    ∀ r ∈ T, ∀ b ∈ r, m ≤ b :=
  fun r hr b hb => (List.le_min?_iff h).1 le_rfl b (List.mem_flatten.2 ⟨r, hr, hb⟩)

end Max.SimplexBernstein
