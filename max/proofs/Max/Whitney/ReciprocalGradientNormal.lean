import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A residual and its weighted dual certify the exact least-squares value of
two affine row blocks sharing the same real unknowns. No rank hypothesis is
needed. Integer rows may have independent denominator clearings. -/

namespace Max.ReciprocalGradientNormal

noncomputable section

/-- Each integer affine row carries its own rational squared-defect weight. -/
structure Rows (Row Col : Type*) where
  coeff : Row → Col → ℤ
  rhs : Row → ℤ
  weight : Row → ℚ

namespace Rows

variable {I C : Type*} [Fintype C] (R : Rows I C)

/-- Linear part of a cleared row in real coordinates. -/
def linear (u : C → ℝ) (i : I) : ℝ := ∑ j, (R.coeff i j : ℝ) * u j

def residual (u : C → ℝ) (i : I) : ℝ := R.linear u i - R.rhs i

def loss [Fintype I] (u : C → ℝ) : ℝ := ∑ i, (R.weight i : ℝ) * (R.residual u i) ^ 2

/-- Linear term of the loss expansion, with the common factor two omitted. -/
def moment [Fintype I] (u : C → ℝ) (j : C) : ℝ :=
  ∑ i, (R.weight i : ℝ) * R.residual u i * R.coeff i j

def primal (x : C → ℤ) (d : ℤ) (r : I → ℤ) : Prop :=
  ∀ i, r i = (∑ j, R.coeff i j * x j) - d * R.rhs i

def weighted (s : ℤ) (r z : I → ℤ) : Prop :=
  ∀ i, (s : ℚ) * R.weight i * (r i : ℚ) = (z i : ℚ)

def transpose [Fintype I] (z : I → ℤ) (j : C) : ℤ :=
  ∑ i, R.coeff i j * z i

theorem expand_loss [Fintype I] (u v : C → ℝ) :
    R.loss v = R.loss u + 2 * (∑ j, R.moment u j * (v j - u j)) +
      ∑ i, (R.weight i : ℝ) * (R.linear (fun j => v j - u j) i) ^ 2 := by
  let h := fun j => v j - u j
  have shift (i : I) : R.residual v i = R.residual u i + R.linear h i := by
    simp [residual, linear, h, mul_sub, Finset.sum_sub_distrib]
  have crossTerm : (∑ i, (R.weight i : ℝ) * R.residual u i * R.linear h i) =
      ∑ j, R.moment u j * h j := by
    unfold linear moment
    simp only [Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
    exact Finset.sum_comm
  calc
    R.loss v = ∑ i, ((R.weight i : ℝ) * (R.residual u i) ^ 2 +
        2 * ((R.weight i : ℝ) * R.residual u i * R.linear h i) +
        (R.weight i : ℝ) * (R.linear h i) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [shift]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, crossTerm, loss, h]

end Rows

variable {I J C : Type*} [Fintype I] [Fintype J] [Fintype C]

/-- Completing both squares leaves only the two homogeneous weighted losses
when their combined normal equation holds. -/
theorem completed_square (F : Rows I C) (B : Rows J C) (u v : C → ℝ)
    (normal : ∀ j, F.moment u j + B.moment u j = 0) :
    F.loss v + B.loss v = F.loss u + B.loss u +
      (∑ i, (F.weight i : ℝ) * (F.linear (fun j => v j - u j) i) ^ 2) +
      ∑ i, (B.weight i : ℝ) * (B.linear (fun j => v j - u j) i) ^ 2 := by
  have cancel : (∑ j, F.moment u j * (v j - u j)) +
      (∑ j, B.moment u j * (v j - u j)) = 0 := by
    simp only [← Finset.sum_add_distrib, ← add_mul, normal, zero_mul, Finset.sum_const_zero]
  rw [F.expand_loss u v, B.expand_loss u v]
  linarith

/-- Real map represented by one common positive certificate denominator. -/
def point (x : C → ℤ) (d : ℤ) (j : C) : ℝ := (x j : ℝ) / (d : ℝ)

/-- Exact signed pairing of the two primal and weighted residual blocks. -/
def value (rF zF : I → ℤ) (rB zB : J → ℤ) (d s : ℤ) : ℚ :=
  (((∑ i, rF i * zF i) + ∑ i, rB i * zB i : ℤ) : ℚ) / ((d : ℚ) ^ 2 * (s : ℚ))

namespace Rows

variable (R : Rows I C) {x : C → ℤ} {d s : ℤ} {r z : I → ℤ}

omit [Fintype I] in
theorem scaled_residual (hd : 0 < d) (hp : R.primal x d r) (i : I) :
    (d : ℝ) * R.residual (point x d) i = (r i : ℝ) := by
  have h : (r i : ℝ) = (∑ j, (R.coeff i j : ℝ) * (x j : ℝ)) - (d : ℝ) * R.rhs i := by
    exact_mod_cast hp i
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [h]
  simp only [residual, linear, point, mul_div_assoc', ← Finset.sum_div]
  field_simp

omit [Fintype I] in
private theorem scaled_weighted (hd : 0 < d) (hp : R.primal x d r) (hw : R.weighted s r z)
    (i : I) :
    ((d : ℝ) * s) * ((R.weight i : ℝ) * R.residual (point x d) i) = (z i : ℝ) := by
  have h : (s : ℝ) * R.weight i * (r i : ℝ) = z i := by exact_mod_cast hw i
  rw [← h, ← R.scaled_residual hd hp i]
  ring

theorem scaled_moment (hd : 0 < d) (hp : R.primal x d r) (hw : R.weighted s r z) (j : C) :
    ((d : ℝ) * s) * R.moment (point x d) j = (R.transpose z j : ℝ) := by
  simp only [moment, transpose, Finset.mul_sum, Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, R.scaled_weighted hd hp hw, mul_comm]

theorem scaled_loss (hd : 0 < d) (hp : R.primal x d r) (hw : R.weighted s r z) :
    ((d : ℝ)^2 * s) * R.loss (point x d) = ((∑ i, r i * z i : ℤ) : ℝ) := by
  simp only [loss, Finset.mul_sum, Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← R.scaled_weighted hd hp hw i, ← R.scaled_residual hd hp i]
  ring

end Rows

/-- A passing rational normal certificate attains the exact minimum over the
entire real parameter space, including when some columns are unconstrained. -/
theorem certificate_sharp (F : Rows I C) (B : Rows J C) (x : C → ℤ)
    (rF zF : I → ℤ) (rB zB : J → ℤ) (d s : ℤ)
    (hd : 0 < d) (hs : 0 < s)
    (wF : ∀ i, 0 < F.weight i) (wB : ∀ i, 0 < B.weight i)
    (pF : F.primal x d rF) (pB : B.primal x d rB)
    (aF : F.weighted s rF zF) (aB : B.weighted s rB zB)
    (normal : ∀ j, F.transpose zF j + B.transpose zB j = 0) :
    0 ≤ value rF zF rB zB d s ∧
      F.loss (point x d) + B.loss (point x d) = (value rF zF rB zB d s : ℝ) ∧
      ∀ v : C → ℝ, (value rF zF rB zB d s : ℝ) ≤ F.loss v + B.loss v := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have normReal (j : C) : F.moment (point x d) j + B.moment (point x d) j = 0 := by
    have cancel : ((d : ℝ) * s) * (F.moment (point x d) j + B.moment (point x d) j) = 0 := by
      rw [mul_add, F.scaled_moment hd pF aF, B.scaled_moment hd pB aB]
      exact_mod_cast normal j
    exact (mul_eq_zero.mp cancel).resolve_left (mul_ne_zero hd'.ne' hs'.ne')
  have attains : F.loss (point x d) + B.loss (point x d) = (value rF zF rB zB d s : ℝ) := by
    simp only [value, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_mul, Int.cast_add]
    apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ hd'.ne') hs'.ne')).2
    rw [mul_comm, mul_add, F.scaled_loss hd pF aF, B.scaled_loss hd pB aB]
    simp only [Rat.cast_add, Rat.cast_intCast]
  have positiveF (i : I) : (0 : ℝ) ≤ F.weight i := by exact_mod_cast (wF i).le
  have positiveB (i : J) : (0 : ℝ) ≤ B.weight i := by exact_mod_cast (wB i).le
  have nonneg : (0 : ℝ) ≤ value rF zF rB zB d s := by
    rw [← attains]
    exact add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (positiveF i) (sq_nonneg _))
      (Finset.sum_nonneg fun i _ => mul_nonneg (positiveB i) (sq_nonneg _))
  refine ⟨by exact_mod_cast nonneg, attains, fun v => ?_⟩
  rw [completed_square F B _ v normReal, attains]
  apply le_trans (le_add_of_nonneg_right ?_) (le_add_of_nonneg_right ?_)
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (positiveF i) (sq_nonneg _)
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (positiveB i) (sq_nonneg _)

/-- Independent positive diagonal masses in the declared coefficient basis. -/
structure DiagonalMass (ι : Type*) where
  mass : ι → ℚ
  positive : ∀ i, 0 < mass i

namespace DiagonalMass

variable {U V : Type*}

theorem real_pos (S : DiagonalMass U) (i : U) : (0 : ℝ) < S.mass i := by
  exact_mod_cast S.positive i

def pairing [Fintype U] (S : DiagonalMass U) (u v : U → ℝ) : ℝ :=
  ∑ i, (S.mass i : ℝ) * u i * v i

def applyMap [Fintype U] (A : V → U → ℝ) (u : U → ℝ) (j : V) : ℝ := ∑ i, A j i * u i

/-- Coordinate adjoint for a map from a source mass to a target mass. -/
def adjoint (S : DiagonalMass U) (T : DiagonalMass V) (A : V → U → ℝ) (i : U) (j : V) : ℝ :=
  (T.mass j : ℝ) * A j i / (S.mass i : ℝ)

theorem adjoint_pairing [Fintype U] [Fintype V] (S : DiagonalMass U) (T : DiagonalMass V)
    (A : V → U → ℝ) (u : U → ℝ) (v : V → ℝ) :
    T.pairing (applyMap A u) v = S.pairing u (applyMap (S.adjoint T A) v) := by
  simp only [pairing, applyMap, adjoint, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  field_simp [(S.real_pos i).ne']

/-- The orthonormal coordinate axis indexed by i is eᵢ / √mᵢ. -/
def axis (S : DiagonalMass U) [DecidableEq U] (i k : U) : ℝ :=
  if k = i then 1 / Real.sqrt (S.mass i : ℝ) else 0

theorem axis_pairing [Fintype U] [DecidableEq U] (S : DiagonalMass U) (i k : U) :
    S.pairing (S.axis i) (S.axis k) = if i = k then 1 else 0 := by
  classical
  by_cases eq : i = k
  · subst k
    simp [pairing, axis, mul_ite]
    field_simp [(Real.sqrt_pos.mpr (S.real_pos i)).ne']
    exact (Real.sq_sqrt (S.real_pos i).le).symm
  · simp [pairing, axis, mul_ite, eq, Ne.symm eq]

/-- The normalized axes span every coordinate vector, including in dimension zero. -/
theorem axis_expansion [Fintype U] [DecidableEq U] (S : DiagonalMass U) (u : U → ℝ) (k : U) :
    (∑ i, (Real.sqrt (S.mass i : ℝ) * u i) * S.axis i k) = u k := by
  classical
  simp [axis, mul_ite]
  field_simp [(Real.sqrt_pos.mpr (S.real_pos k)).ne']

theorem apply_axis [Fintype U] [DecidableEq U] (S : DiagonalMass U) (A : V → U → ℝ)
    (i : U) (j : V) : applyMap A (S.axis i) j = A j i / Real.sqrt (S.mass i : ℝ) := by
  classical
  simp [applyMap, axis, mul_ite, div_eq_mul_inv]

/-- Sum the squared target norms of the images of the orthonormal source axes. -/
def hilbertSchmidtSq [Fintype U] [Fintype V] [DecidableEq U]
    (S : DiagonalMass U) (T : DiagonalMass V) (A : V → U → ℝ) : ℝ :=
  ∑ i, T.pairing (applyMap A (S.axis i)) (applyMap A (S.axis i))

theorem hilbertSchmidtSq_entries [Fintype U] [Fintype V] [DecidableEq U]
    (S : DiagonalMass U) (T : DiagonalMass V) (A : V → U → ℝ) :
    S.hilbertSchmidtSq T A =
      ∑ o : V × U, ((T.mass o.1 / S.mass o.2 : ℚ) : ℝ) * (A o.1 o.2) ^ 2 := by
  simp only [hilbertSchmidtSq, pairing, S.apply_axis, Fintype.sum_prod_type, Rat.cast_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  have nonzero := (Real.sqrt_pos.mpr (S.real_pos i)).ne'
  have sq := Real.sq_sqrt (S.real_pos i).le
  rw [← sq]
  rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
  field_simp

/-- All edge maps have one signed work entry X per source and target edge.
The inverse divides by the target edge mass. -/
def workCoordinates (T : DiagonalMass V) : (V → U → ℝ) ≃ (V × U → ℝ) where
  toFun F c := (T.mass c.1 : ℝ) * F c.1 c.2
  invFun X l k := X (l,k) / (T.mass l : ℝ)
  left_inv F := by
    funext l k
    exact mul_div_cancel_left₀ _ (T.real_pos l).ne'
  right_inv X := by
    funext c
    exact mul_div_cancel₀ _ (T.real_pos c.1).ne'

theorem adjoint_from_work (S : DiagonalMass U) (T : DiagonalMass V) (X : V × U → ℝ)
    (k : U) (l : V) : S.adjoint T (T.workCoordinates.symm X) k l = X (l,k) / S.mass k := by
  simp only [adjoint, workCoordinates, Equiv.coe_fn_symm_mk]
  field_simp [(T.real_pos l).ne', (S.real_pos k).ne']

end DiagonalMass

namespace Rows

variable {R C : Type*}

/-- Coefficient-by-coefficient contract for a declared integer block. Each row
has its own positive rational rescaling and inverse-square weight adjustment. -/
structure Assembled (E : Rows R C) (clear : R → ℚ) (kernel : R → C → ℝ)
    (load : R → ℝ) (metric : R → ℚ) : Prop where
  clear_pos : ∀ i, 0 < clear i
  coeff_eq : ∀ i j, (E.coeff i j : ℝ) = (clear i : ℝ) * kernel i j
  rhs_eq : ∀ i, (E.rhs i : ℝ) = (clear i : ℝ) * load i
  weight_eq : ∀ i, E.weight i = metric i / (clear i)^2

theorem Assembled.weight_pos {E : Rows R C} {clear kernel load metric}
    (h : E.Assembled clear kernel load metric) (positive : ∀ i, 0 < metric i) (i : R) :
    0 < E.weight i := by
  rw [h.weight_eq]
  exact div_pos (positive i) (sq_pos_of_pos (h.clear_pos i))

theorem Assembled.loss_eq [Fintype R] [Fintype C] {E : Rows R C} {clear kernel load metric}
    (h : E.Assembled clear kernel load metric) (u : C → ℝ) :
    E.loss u = ∑ i, (metric i : ℝ) * ((∑ j, kernel i j * u j) - load i) ^ 2 := by
  apply Finset.sum_congr rfl
  intro i _
  have hclear : (clear i : ℝ) ≠ 0 := by exact_mod_cast (h.clear_pos i).ne'
  simp only [residual, linear, h.coeff_eq, h.rhs_eq, h.weight_eq, Rat.cast_div, Rat.cast_pow,
    mul_assoc, ← Finset.mul_sum, ← mul_sub]
  field_simp

end Rows

/-- Scalar and edge indices can differ on both meshes. The matrices give the
two gradients and the fixed scalar forward transfer in these four frames. -/
structure GradientData (Vs Vt Es Et : Type*) where
  sourceScalar : DiagonalMass Vs
  targetScalar : DiagonalMass Vt
  sourceEdge : DiagonalMass Es
  targetEdge : DiagonalMass Et
  Ds : Es → Vs → ℝ
  Dt : Et → Vt → ℝ
  scalarForward : Vt → Vs → ℝ

namespace GradientData

variable {Vs Vt Es Et : Type*} (P : GradientData Vs Vt Es Et)

def scalarReverse := P.sourceScalar.adjoint P.targetScalar P.scalarForward

def forwardLoad [Fintype Vt] (o : Et × Vs) : ℝ := ∑ j, P.Dt o.1 j * P.scalarForward j o.2
def reverseLoad [Fintype Vs] (o : Es × Vt) : ℝ := ∑ i, P.Ds o.1 i * P.scalarReverse i o.2

def forwardWeight (o : Et × Vs) : ℚ := P.targetEdge.mass o.1 / P.sourceScalar.mass o.2
def reverseWeight (o : Es × Vt) : ℚ := P.sourceEdge.mass o.1 / P.targetScalar.mass o.2

/-- A forward row couples one target edge to every source edge. -/
def forwardKernel [DecidableEq Et] (o : Et × Vs) (c : Et × Es) : ℝ :=
  if c.1 = o.1 then P.Ds c.2 o.2 / (P.targetEdge.mass o.1 : ℝ) else 0

/-- A reverse row couples one source edge to every target edge. -/
def reverseKernel [DecidableEq Es] (o : Es × Vt) (c : Et × Es) : ℝ :=
  if c.2 = o.1 then P.Dt c.1 o.2 / (P.sourceEdge.mass o.1 : ℝ) else 0

/-- Coordinate entries of F Ds − Dt A. -/
def forwardDefect [Fintype Es] [Fintype Vt] (F : Et → Es → ℝ) (l : Et) (i : Vs) : ℝ :=
  (∑ k, F l k * P.Ds k i) - P.forwardLoad (l,i)

/-- Coordinate entries of F* Dt − Ds A*, with both physical adjoints fixed by the four masses. -/
def reverseDefect [Fintype Et] [Fintype Vs] (F : Et → Es → ℝ) (k : Es) (j : Vt) : ℝ :=
  (∑ l, P.sourceEdge.adjoint P.targetEdge F k l * P.Dt l j) - P.reverseLoad (k,j)

variable [Fintype Vs] [Fintype Vt] [Fintype Es] [Fintype Et]

/-- Joint physical Hilbert–Schmidt defect of a reciprocal edge pair. -/
def physicalLoss [DecidableEq Vs] [DecidableEq Vt] (F : Et → Es → ℝ) : ℝ :=
  P.sourceScalar.hilbertSchmidtSq P.targetEdge (P.forwardDefect F) +
  P.targetScalar.hilbertSchmidtSq P.sourceEdge (P.reverseDefect F)

omit [Fintype Vs] in
theorem forward_row [DecidableEq Et] (X : Et × Es → ℝ) (o : Et × Vs) :
    (∑ c, P.forwardKernel o c * X c) - P.forwardLoad o =
      P.forwardDefect (P.targetEdge.workCoordinates.symm X) o.1 o.2 := by
  classical
  rcases o with ⟨l, i⟩
  simp only [Fintype.sum_prod_type, forwardKernel, forwardDefect, ite_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    DiagonalMass.workCoordinates, Equiv.coe_fn_symm_mk, sub_left_inj]
  apply Finset.sum_congr rfl
  intro k _
  ring

omit [Fintype Vt] in
theorem reverse_row [DecidableEq Es] (X : Et × Es → ℝ) (o : Es × Vt) :
    (∑ c, P.reverseKernel o c * X c) - P.reverseLoad o =
      P.reverseDefect (P.targetEdge.workCoordinates.symm X) o.1 o.2 := by
  classical
  rcases o with ⟨k,j⟩
  simp only [Fintype.sum_prod_type, reverseKernel, reverseDefect, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, DiagonalMass.adjoint_from_work, sub_left_inj]
  apply Finset.sum_congr rfl
  intro l _
  ring

variable [DecidableEq Vs] [DecidableEq Vt] [DecidableEq Es] [DecidableEq Et]

/-- The row assembly assumptions identify every declared integer coefficient,
load and weight. They can be checked independently for each physical mesh. -/
theorem loss_eq_physical (E : Rows (Et × Vs) (Et × Es)) (J : Rows (Es × Vt) (Et × Es))
    {fClear bClear} (fRows : E.Assembled fClear P.forwardKernel P.forwardLoad P.forwardWeight)
    (bRows : J.Assembled bClear P.reverseKernel P.reverseLoad P.reverseWeight) (X : Et × Es → ℝ) :
    E.loss X + J.loss X = P.physicalLoss (P.targetEdge.workCoordinates.symm X) := by
  simp only [fRows.loss_eq, bRows.loss_eq, P.forward_row, P.reverse_row, physicalLoss,
    DiagonalMass.hilbertSchmidtSq_entries, forwardWeight, reverseWeight]

/-- The certified physical value is attained, and no real forward edge matrix
with its mass adjoint has a smaller joint gradient defect. -/
theorem certificate_physical_sharp (E : Rows (Et × Vs) (Et × Es)) (J : Rows (Es × Vt) (Et × Es))
    {fClear bClear} (fRows : E.Assembled fClear P.forwardKernel P.forwardLoad P.forwardWeight)
    (bRows : J.Assembled bClear P.reverseKernel P.reverseLoad P.reverseWeight)
    (x : Et × Es → ℤ) (rF zF : Et × Vs → ℤ) (rB zB : Es × Vt → ℤ) (d s : ℤ)
    (hd : 0 < d) (hs : 0 < s) (pF : E.primal x d rF) (pB : J.primal x d rB)
    (aF : E.weighted s rF zF) (aB : J.weighted s rB zB)
    (normal : ∀ c, E.transpose zF c + J.transpose zB c = 0) :
    0 ≤ value rF zF rB zB d s ∧
      P.physicalLoss (P.targetEdge.workCoordinates.symm (point x d)) = (value rF zF rB zB d s : ℝ) ∧
      ∀ F : Et → Es → ℝ, (value rF zF rB zB d s : ℝ) ≤ P.physicalLoss F := by
  obtain ⟨nonneg, attained, lower⟩ := certificate_sharp E J x rF zF rB zB d s hd hs
    (fRows.weight_pos fun i => div_pos (P.targetEdge.positive i.1) (P.sourceScalar.positive i.2))
    (bRows.weight_pos fun i => div_pos (P.sourceEdge.positive i.1) (P.targetScalar.positive i.2))
    pF pB aF aB normal
  refine ⟨nonneg, (P.loss_eq_physical E J fRows bRows _).symm.trans attained, fun F => ?_⟩
  simpa only [P.loss_eq_physical E J fRows bRows, Equiv.symm_apply_apply] using
    lower (P.targetEdge.workCoordinates F)

end GradientData

end

end Max.ReciprocalGradientNormal
