import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessLegendre
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.EndpointRecovery.Bridge
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessConformity

/-! Separable physical residuals of a single compact tensor mode on the five-cell patch. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessFields

open Matrix Finset Polynomial RangeCertificate PhysicalRTk PhysicalRTk.Analytic
noncomputable section

/-- Orthogonality identifies the defect in modal coordinates directly from its monomial
coefficients. This is a one-dimensional finite sum at the actual polynomial degree. -/
theorem coordinate_coeff_sum (n d : ℕ) (p : ℚ[X]) (hd : p.natDegree < d) :
    ∑ i : Fin d, p.coeff i * dualMonomial n i = residualCoordinate n p := by
  rw [← residualCoordinate_synthesis]
  congr 1
  have e := p.as_sum_range_C_mul_X_pow' hd
  rw [← Fin.sum_univ_eq_sum_range] at e
  simpa only [Polynomial.smul_eq_C_mul] using e.symm

theorem packetPolynomial_coeff (n i : ℕ) : (packetPolynomial n).coeff i = modeCoeff n i := by
  rw [packetPolynomial, coeff_smul, smul_eq_mul, legendre_eq_dense, coeff_dense]
  rfl

private theorem coef_sum_eval (p : ℚ[X]) (d : ℕ) (hd : p.natDegree < d) :
    ∑ i ∈ range d, p.coeff i = p.eval 1 := by simp [eval_eq_sum_range' hd]

/-- Selected first and second coordinate polynomials of a compact basis tensor. Cell support
is carried by the first factor. Each factor records the vector component. -/
def tensorX {k : ℕ} (s : Slot k) (cell component : ℕ) : ℚ[X] :=
  if cell = rk s.1 ∧ component = componentNumber s.2 then packetPolynomial (degrees s.2).1 else 0

def tensorY {k : ℕ} (s : Slot k) (component : ℕ) : ℚ[X] :=
  if component = componentNumber s.2 then packetPolynomial (degrees s.2).2 else 0

theorem tensorX_degree {k : ℕ} (s : Slot k) (cell component : ℕ) : (tensorX s cell component).natDegree < k+2 := by
  rcases s with ⟨c, ⟨i,j⟩ | ⟨i,j⟩⟩ <;> simp only [tensorX, degrees, componentNumber]
  all_goals split <;> simp <;> omega

theorem tensorY_degree {k : ℕ} (s : Slot k) (component : ℕ) : (tensorY s component).natDegree < k+2 := by
  rcases s with ⟨c, ⟨i,j⟩ | ⟨i,j⟩⟩ <;> simp only [tensorY, degrees, componentNumber]
  all_goals split <;> simp <;> omega

theorem tensorX_tangential_degree {k : ℕ} (s : Slot k) (cell : ℕ) : (tensorX s cell 1).natDegree < k+1 := by
  rcases s with ⟨c, ⟨i,j⟩ | ⟨i,j⟩⟩ <;> simp only [tensorX, degrees, componentNumber]
  all_goals (split <;> simp); omega

theorem tensorY_tangential_degree {k : ℕ} (s : Slot k) : (tensorY s 0).natDegree < k+1 := by
  rcases s with ⟨c, ⟨i,j⟩ | ⟨i,j⟩⟩ <;> simp [tensorY, degrees, componentNumber]
  omega

private theorem fc_tensor {k : ℕ} (s : Slot k) (r c a b : ℕ) (hr : r < 5) (hc : c < 2)
    (ha : a < k+2) (hb : b < k+2) :
    fc ((legendreToPadded k).col s) r c a b = (tensorX s r c).coeff a * (tensorY s c).coeff b := by
  rw [fc_conversion s hr hc ha hb]
  by_cases hr' : r = rk s.1 <;> by_cases hc' : c = componentNumber s.2 <;>
    simp [tensorX, tensorY, hr', hc', packetPolynomial_coeff]

/-- The two one-dimensional derivatives carry the physical inverse cell widths. -/
theorem div_column {k : ℕ} (s : Slot k) (c : Fin 5) (a b : Fin (k+1)) :
    rowValue five k (.div c a b) ((legendreToPadded k).col s) =
      (tensorX s c 0).derivative.coeff a * (tensorY s 0).coeff b / five.hx c +
      (tensorX s c 1).coeff a * (tensorY s 1).derivative.coeff b / five.hy c := by
  rw [rowValue_div _ _ _ _ c.isLt a.isLt b.isLt, divC,
    fc_tensor s _ _ _ _ c.isLt (by decide) (by omega) (by omega),
    fc_tensor s _ _ _ _ c.isLt (by decide) (by omega) (by omega)]
  simp only [coeff_derivative]
  ring

/-- Affine substitution on the intact coarse face and the identity on an equal face. -/
def tracePull : Option ℕ → ℚ[X] → ℚ[X]
  | none, p => p
  | some j, p => p.comp (C (1/2) * X + C ((j : ℚ)/2))

private theorem pull_power (h : Option ℕ) (b d : ℕ) (hb : b < d) :
    tracePull h (X^b) = ∑ m : Fin d, tieCoeff h b m • (X^m.val : ℚ[X]) := by
  classical
  cases h with
  | none =>
    rw [Finset.sum_eq_single (⟨b,hb⟩ : Fin d)]
    · simp [tracePull, tieCoeff]
    · intro m _ hm
      have hn : b ≠ m.val := fun e => hm (Fin.ext e.symm)
      simp [tieCoeff, hn]
    · simp
  | some j =>
    apply Polynomial.funext
    intro t
    apply Rat.cast_injective (α := ℝ)
    have hsum := tie_sum j b d (by omega) (t : ℝ)
    simp only [tracePull, pow_comp, X_comp, eval_pow, eval_add, eval_mul, eval_C, eval_X,
      eval_finsetSum, eval_smul, smul_eq_mul, Rat.cast_pow, Rat.cast_add,
      Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_sum]
    rw [← Fin.sum_univ_eq_sum_range] at hsum
    convert hsum.symm using 1
    ring

private theorem pull_coeff {d : ℕ} (h : Option ℕ) (p : ℚ[X]) (hd : p.natDegree < d) (m : Fin d) :
    (tracePull h p).coeff m = ∑ b ∈ range d, p.coeff b * tieCoeff h b m := by
  have decomp : tracePull h p = ∑ b : Fin d, p.coeff b • tracePull h (X^b.val) := by
    have v := p.as_sum_range_C_mul_X_pow' hd
    rw [← Fin.sum_univ_eq_sum_range] at v
    cases h with
    | none => simpa [tracePull, Polynomial.smul_eq_C_mul] using v
    | some j =>
      let t : ℚ[X] := C (1/2) * X + C ((j : ℚ)/2)
      change p.comp t = ∑ b : Fin d, p.coeff b • ((X^b.val).comp t)
      calc
        _ = (∑ b : Fin d, C (p.coeff b) * X^b.val).comp t := congrArg (fun q => q.comp t) v
        _ = _ := by rw [Polynomial.sum_comp]; simp only [mul_comp, C_comp, Polynomial.smul_eq_C_mul]
  rw [decomp, finsetSum_coeff]
  simp_rw [coeff_smul, smul_eq_mul]
  apply Eq.trans _ (Fin.sum_univ_eq_sum_range _ _)
  apply Finset.sum_congr rfl
  intro b _
  rw [pull_power h b d b.isLt, finsetSum_coeff]
  simp [Polynomial.coeff_X_pow, Fin.val_inj]

/-- Coarse east minus fine west, both in the positive x direction and both parameterized on
the physical comparison face. -/
theorem vertical_column {k : ℕ} (s : Slot k) (L R : Fin 5) (hLR : L ≠ R) (h : Option ℕ)
    (m : Fin (k+1)) :
    rowValue five k (.vtrace L R h 0 m) ((legendreToPadded k).col s) =
      (tensorX s L 0).eval 1 * (tracePull h (tensorY s 0)).coeff m -
        (tensorX s R 0).eval 0 * (tensorY s 0).coeff m := by
  rw [rowValue_vtrace _ _ _ _ _ L.isLt R.isLt (fun e => hLR (Fin.ext e)) (by omega)]
  rw [fc_tensor s R 0 0 m R.isLt (by decide) (by omega) (by omega), ← coeff_zero_eq_eval_zero]
  apply congrArg (fun z => z - _)
  have hcoef := pull_coeff h (tensorY s 0) (tensorY_degree ..) (⟨m.val,by omega⟩ : Fin (k+2))
  change _ = _ * (tracePull h (tensorY s 0)).coeff m.val
  rw [show (tracePull h (tensorY s 0)).coeff m.val = _ from hcoef, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  have hinner : (∑ a ∈ range (k+2), fc ((legendreToPadded k).col s) L 0 a b) =
      (tensorX s L 0).eval 1 * (tensorY s 0).coeff b := by
    rw [← coef_sum_eval _ _ (tensorX_degree ..), Finset.sum_mul]
    exact Finset.sum_congr rfl (fun a ha => fc_tensor s L 0 a b L.isLt (by decide)
      (Finset.mem_range.mp ha) (Finset.mem_range.mp hb))
  rw [hinner]
  ring

private theorem sum_along_x {k : ℕ} (s : Slot k) (c : Fin 5) (m : Fin (k+1)) :
    ∑ a ∈ range (k+2), fc ((legendreToPadded k).col s) c 0 a m =
      (tensorX s c 0).eval 1 * (tensorY s 0).coeff m := by
  rw [← coef_sum_eval _ _ (tensorX_degree ..), Finset.sum_mul]
  exact Finset.sum_congr rfl (fun a ha => fc_tensor s c 0 a m c.isLt (by decide)
    (Finset.mem_range.mp ha) (by omega))

private theorem sum_along_y {k : ℕ} (s : Slot k) (c : Fin 5) (m : Fin (k+1)) :
    ∑ b ∈ range (k+2), fc ((legendreToPadded k).col s) c 1 m b =
      (tensorX s c 1).coeff m * (tensorY s 1).eval 1 := by
  rw [← coef_sum_eval _ _ (tensorY_degree ..), Finset.mul_sum]
  exact Finset.sum_congr rfl (fun b hb => fc_tensor s c 1 m b c.isLt (by decide)
    (by omega) (Finset.mem_range.mp hb))

/-- The native row convention uses positive coordinate components on exterior faces and
left-minus-right or below-minus-above in the interior. -/
inductive NativeEdge where
  | normal (c : Fin 5) (side : Side)
  | vertical (l r : Fin 5) (half : Option ℕ) (hne : l ≠ r)
  | horizontal (b a : Fin 5) (hne : b ≠ a)

def NativeEdge.row (f : NativeEdge) (m : ℕ) : PhysicalRTk.Row := match f with
  | .normal c side => .normal c side m
  | .vertical l r h _ => .vtrace l r h 0 m
  | .horizontal b a _ => .htrace b a 1 m

/-- Positional face multipliers in the packet, including the two intact coarse restrictions. -/
def packetEdge : Fin 15 → NativeEdge := ![.normal 0 .west, .normal 0 .south, .normal 0 .north,
  .normal 1 .south, .normal 3 .south, .normal 3 .east, .normal 2 .north, .normal 4 .north,
  .normal 4 .east, .vertical 1 3 none (by decide), .vertical 2 4 none (by decide),
  .horizontal 1 2 (by decide), .horizontal 3 4 (by decide), .vertical 0 1 (some 0) (by decide),
  .vertical 0 2 (some 1) (by decide)]

theorem packetEdge_label (f : Fin 15) (m : ℕ) : nativeFace ((packetEdge f).row m) = some (f,m) := by
  fin_cases f <;> rfl

def NativeEdge.polynomial {k : ℕ} (f : NativeEdge) (s : Slot k) : ℚ[X] := match f with
  | .normal c .west => (tensorX s c 0).eval 0 • tensorY s 0
  | .normal c .east => (tensorX s c 0).eval 1 • tensorY s 0
  | .normal c .south => (tensorY s 1).eval 0 • tensorX s c 1
  | .normal c .north => (tensorY s 1).eval 1 • tensorX s c 1
  | .vertical l r h _ => (tensorX s l 0).eval 1 • tracePull h (tensorY s 0) -
      (tensorX s r 0).eval 0 • tensorY s 0
  | .horizontal b a _ => (tensorY s 1).eval 1 • tensorX s b 1 -
      (tensorY s 1).eval 0 • tensorX s a 1

theorem NativeEdge.column {k : ℕ} (f : NativeEdge) (s : Slot k) (m : Fin (k+1)) :
    rowValue five k (f.row m) ((legendreToPadded k).col s) = (f.polynomial s).coeff m := by
  cases f with
  | normal c side =>
    rw [row, rowValue_normal _ _ _ _ c.isLt (by omega)]
    cases side <;> simp only [polynomial, coeff_smul, smul_eq_mul, sum_along_x, sum_along_y]
    · rw [fc_tensor s c 0 0 m c.isLt (by decide) (by omega) (by omega), coeff_zero_eq_eval_zero]
    · rw [fc_tensor s c 1 m 0 c.isLt (by decide) (by omega) (by omega), coeff_zero_eq_eval_zero]
      exact mul_comm _ _
    · exact mul_comm _ _
  | vertical l r h hne =>
    simpa [row, polynomial] using vertical_column s l r hne h m
  | horizontal b a hne =>
    rw [row, rowValue_htrace _ _ _ _ b.isLt a.isLt (fun h => hne (Fin.ext h)) (by omega),
      sum_along_y, fc_tensor s a 1 m 0 a.isLt (by decide) (by omega) (by omega),
      coeff_zero_eq_eval_zero]
    simp only [polynomial, coeff_sub, coeff_smul, smul_eq_mul]
    ring

private theorem tracePull_degree (h : Option ℕ) (p : ℚ[X]) : (tracePull h p).natDegree ≤ p.natDegree := by
  cases h with
  | none => rfl
  | some j =>
    apply natDegree_comp_le.trans
    have ht : (C (1/2 : ℚ)*X + C ((j : ℚ)/2)).natDegree ≤ 1 :=
      by simpa only [natDegree_add_C] using
        (natDegree_C_mul_le (1/2 : ℚ) X).trans natDegree_X_le
    exact (Nat.mul_le_mul_left p.natDegree ht).trans (by simp)

theorem NativeEdge.polynomial_degree {k : ℕ} (f : NativeEdge) (s : Slot k) :
    (f.polynomial s).natDegree < k+1 := by
  have x (c : Fin 5) := tensorX_tangential_degree s c
  have y := tensorY_tangential_degree s
  cases f with
  | normal c side => cases side <;> first
      | exact (natDegree_smul_le ..).trans_lt y
      | exact (natDegree_smul_le ..).trans_lt (x c)
  | vertical l r h hne =>
    apply Nat.lt_succ_of_le
    apply (natDegree_sub_le ..).trans
    exact max_le
      ((natDegree_smul_le ..).trans ((tracePull_degree ..).trans (Nat.le_of_lt_succ y)))
      ((natDegree_smul_le ..).trans (Nat.le_of_lt_succ y))
  | horizontal b a hne =>
    apply Nat.lt_succ_of_le
    apply (natDegree_sub_le ..).trans
    exact max_le
      ((natDegree_smul_le ..).trans (Nat.le_of_lt_succ (x b)))
      ((natDegree_smul_le ..).trans (Nat.le_of_lt_succ (x a)))

private theorem sum_range_list {A : Type*} [AddCommMonoid A] (n : ℕ) (g : ℕ → A) :
    ((List.range n).map g).sum = ∑ i : Fin n, g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Fin.sum_univ_castSucc, ih]; simp

private theorem sum_map_flat {A B : Type*} (xs : List A) (ys : A → List B) (g : B → ℚ) :
    ((xs.flatMap ys).map g).sum = (xs.map fun a => ((ys a).map g).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- The sum of the actual named physical rows, reordered into the five volume tensors and
fifteen explicit positional face blocks. Holds for every row functional. -/
theorem native_fold (k : ℕ) (g : PhysicalRTk.Row → ℚ) :
    ((nativeRows five k).map g).sum =
      (∑ c : Fin 5, ∑ a : Fin (k+1), ∑ b : Fin (k+1), g (.div c a b)) +
      ∑ f : Fin 15, ∑ m : Fin (k+1), g ((packetEdge f).row m) := by
  simp only [nativeRows, divRows, vtraceRows, htraceRows, normalRows, List.map_append,
    List.sum_append, sum_map_flat, List.map_map, Function.comp_def, sum_range_list]
  simp only [five, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have h15 (q : Fin 15 → ℚ) : ∑ i, q i = q 0 + q 1 + q 2 + q 3 + q 4 + q 5 + q 6 + q 7 + q 8 + q 9 + q 10 + q 11 + q 12 + q 13 + q 14 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    abel
  rw [h15]
  change _ = (∑ c : Fin 5, ∑ a : Fin (k+1), ∑ b : Fin (k+1), g (.div c a b)) +
    ((∑ m : Fin (k+1), g (.normal 0 .west m)) +
     (∑ m : Fin (k+1), g (.normal 0 .south m)) +
     (∑ m : Fin (k+1), g (.normal 0 .north m)) +
     (∑ m : Fin (k+1), g (.normal 1 .south m)) +
     (∑ m : Fin (k+1), g (.normal 3 .south m)) +
     (∑ m : Fin (k+1), g (.normal 3 .east m)) +
     (∑ m : Fin (k+1), g (.normal 2 .north m)) +
     (∑ m : Fin (k+1), g (.normal 4 .north m)) +
     (∑ m : Fin (k+1), g (.normal 4 .east m)) +
     (∑ m : Fin (k+1), g (.vtrace 1 3 none 0 m)) +
     (∑ m : Fin (k+1), g (.vtrace 2 4 none 0 m)) +
     (∑ m : Fin (k+1), g (.htrace 1 2 1 m)) +
     (∑ m : Fin (k+1), g (.htrace 3 4 1 m)) +
     (∑ m : Fin (k+1), g (.vtrace 0 1 (some 0) 0 m)) +
     (∑ m : Fin (k+1), g (.vtrace 0 2 (some 1) 0 m)))
  simp only [add_zero]
  ac_rfl

/-- Contract the rebased face functional with one physical row polynomial. -/
theorem dual_face_apply {d : ℕ} (l : Fin d → ℚ) (P : ℚ[X]) (hp : P.natDegree < d) :
    (∑ a : Fin d, (∑ n, l n * dualMonomial n a) * P.coeff a) =
      ∑ n, l n * residualCoordinate n P := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [← coordinate_coeff_sum n d P hp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- The contraction of a volume multiplier with a separated residual is a product of
one-dimensional modal coordinates. -/
theorem dual_bulk_apply {d : ℕ} (l : Fin d → Fin d → ℚ) (X Y : ℚ[X])
    (hx : X.natDegree < d) (hy : Y.natDegree < d) :
    (∑ a : Fin d, ∑ b : Fin d, (∑ n, ∑ m, l n m * dualMonomial n a * dualMonomial m b) *
      (X.coeff a * Y.coeff b)) = ∑ n, ∑ m, l n m * residualCoordinate n X * residualCoordinate m Y := by
  let w (z t : Fin d × Fin d) := (l t.1 t.2 * dualMonomial t.1 z.1 * dualMonomial t.2 z.2) *
    (X.coeff z.1 * Y.coeff z.2)
  calc
    _ = ∑ z, ∑ t, w z t := by simp only [w, Fintype.sum_prod_type, Finset.sum_mul]
    _ = ∑ t, ∑ z, w z t := Finset.sum_comm
    _ = _ := by
      simp only [w, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro n _
      apply Finset.sum_congr rfl
      intro m _
      rw [← coordinate_coeff_sum n d X hx, ← coordinate_coeff_sum m d Y hy]
      simp only [Finset.mul_sum, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- In physical mesh order, contract one divergence tensor against independent modal
coordinates in its horizontal and vertical variables. -/
def NativePacket.bulk {k : ℕ} (p : NativePacket k) (c : Fin 5) (X Y : ℚ[X]) : ℚ :=
  ∑ n, ∑ m, p.divergence (multiplierCell c) n m * residualCoordinate n X * residualCoordinate m Y

private theorem NativePacket.volume_work {k : ℕ} (p : NativePacket k) (c : Fin 5) (s : Slot k) :
    (∑ a : Fin (k+1), ∑ b : Fin (k+1), p.rebaseRow (.div c a b) *
      rowValue five k (.div c a b) ((legendreToPadded k).col s)) =
      p.bulk c (tensorX s c 0).derivative (tensorY s 0) / five.hx c +
      p.bulk c (tensorX s c 1) (tensorY s 1).derivative / five.hy c := by
  have dX : (tensorX s c 0).derivative.natDegree < k+1 := by
    have h := natDegree_derivative_le (tensorX s c 0)
    have h' := tensorX_degree s c 0
    omega
  have dY : (tensorY s 1).derivative.natDegree < k+1 := by
    have h := natDegree_derivative_le (tensorY s 1)
    have h' := tensorY_degree s 1
    omega
  simp only [div_column, rebaseRow, bulk]
  rw [← dual_bulk_apply _ _ _ dX (tensorY_tangential_degree s),
      ← dual_bulk_apply _ _ _ (tensorX_tangential_degree s c) dY]
  simp only [Finset.sum_div, mul_add, ← mul_div_assoc, Finset.sum_add_distrib]

private theorem NativePacket.rebase_edge {k : ℕ} (p : NativePacket k) (f : Fin 15) (m : Fin (k+1)) :
    p.rebaseRow ((packetEdge f).row m) = ∑ n, p.face f n * dualMonomial n m := by
  fin_cases f <;> rfl

private theorem NativePacket.face_work {k : ℕ} (p : NativePacket k) (f : Fin 15) (s : Slot k) :
    (∑ m : Fin (k+1), p.rebaseRow ((packetEdge f).row m) *
      rowValue five k ((packetEdge f).row m) ((legendreToPadded k).col s)) =
      ∑ n, p.face f n * residualCoordinate n ((packetEdge f).polynomial s) := by
  simp only [rebase_edge, NativeEdge.column]
  exact dual_face_apply _ _ (NativeEdge.polynomial_degree ..)

/-- Separated Legendre duals of the divergence and all signed face defects, divided by
the actual compact physical modal mass of this single slot. -/
def NativePacket.sparseCoeff {k : ℕ} (p : NativePacket k) (s : Slot k) : ℚ :=
  ((∑ c : Fin 5, (p.bulk c (tensorX s c 0).derivative (tensorY s 0) / five.hx c +
      p.bulk c (tensorX s c 1) (tensorY s 1).derivative / five.hy c)) +
    ∑ f : Fin 15, ∑ n, p.face f n * residualCoordinate n ((packetEdge f).polynomial s)) / slotMass s

/-- The evaluated separated expression equals the weighted transpose of the already
verified native matrix, for every packet and degree. -/
theorem NativePacket.trialCoeff_eq_sparse {k : ℕ} (p : NativePacket k) : trialCoeff p.rebase = p.sparseCoeff := by
  funext s
  let w (row : PhysicalRTk.Row) := p.rebaseRow row * rowValue five k row ((legendreToPadded k).col s)
  have hrows : (∑ i : RangeCertificate.Row k, w (rawNativeRow k i)) = ((nativeRows five k).map w).sum := by
    rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
    exact (rawRowIndex k).sum_comp (fun j => w ((nativeRows five k).get j))
  change (∑ i : RangeCertificate.Row k, compactNativeMatrix k i s * p.rebase i) / slotMass s = _
  calc
    _ = ((nativeRows five k).map w).sum / slotMass s := by
      rw [← hrows]
      congr 1
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ = _ := by
      rw [native_fold]
      simp only [w, p.volume_work, p.face_work, sparseCoeff]

theorem NativePacket.physicalTrial_sparse {k : ℕ} (p : NativePacket k) :
    (p.physicalTrial : PatchField) = field p.sparseCoeff := by rw [p.physicalTrial_coe, p.trialCoeff_eq_sparse]

/-- A factorized volume multiplier contracts by one weighted sum in each variable per
factor, with no materialization of the volume matrix. -/
theorem NativePacket.bulk_factors {k q : ℕ} (p : NativePacket k) (c : Fin 5) (X Y : ℚ[X])
    (L R : Fin q → Fin (k+1) → ℚ)
    (h : ∀ i j, p.divergence (multiplierCell c) i j = ∑ t, L t i * R t j) :
    p.bulk c X Y = ∑ t, (∑ i, L t i * residualCoordinate i X) * (∑ j, R t j * residualCoordinate j Y) := by
  simp only [bulk, h, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]; enter [2,m]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- A mode contributes only on its supporting cell and its own positive-coordinate component. -/
def slotGate {k : ℕ} (s : Slot k) (c component : ℕ) : ℚ :=
  if c = rk s.1 ∧ component = componentNumber s.2 then 1 else 0

def modalDelta (i j : ℕ) : ℚ := if i = j then 1 else 0

def pulledMode (half : Option ℕ) (j n : ℕ) : ℚ :=
  residualCoordinate j (tracePull half (packetPolynomial n))

@[simp] theorem pulledMode_equal (j n : ℕ) : pulledMode none j n = modalDelta j n := residualCoordinate_mode j n
@[simp] theorem pulledMode_lower (j n : ℕ) : pulledMode (some 0) j n = halfEntry false j n := by
  simp [pulledMode,tracePull,halfEntry,packetHalf]
@[simp] theorem pulledMode_upper (j n : ℕ) : pulledMode (some 1) j n = halfEntry true j n := by
  simp [pulledMode,tracePull,halfEntry,packetHalf]

/-- The complete signed endpoint, jump and half-restriction contribution of one positional
face multiplier to one compact mode. Horizontal and vertical normals retain their own components. -/
def NativeEdge.modeEntry {k : ℕ} (f : NativeEdge) (s : Slot k) (j : ℕ) : ℚ :=
  let x := (degrees s.2).1
  let y := (degrees s.2).2
  match f with
  | .normal c .west => slotGate s c 0 * (-1)^x * modalDelta j y
  | .normal c .east => slotGate s c 0 * modalDelta j y
  | .normal c .south => slotGate s c 1 * (-1)^y * modalDelta j x
  | .normal c .north => slotGate s c 1 * modalDelta j x
  | .vertical l r h _ => slotGate s l 0 * pulledMode h j y - slotGate s r 0 * (-1)^x * modalDelta j y
  | .horizontal b a _ => slotGate s b 1 * modalDelta j x - slotGate s a 1 * (-1)^y * modalDelta j x

private theorem tracePull_zero (h : Option ℕ) : tracePull h 0 = 0 := by cases h <;> simp [tracePull]

theorem NativeEdge.modeEntry_eq {k : ℕ} (f : NativeEdge) (s : Slot k) (j : ℕ) :
    residualCoordinate j (f.polynomial s) = f.modeEntry s j := by
  cases f with
  | normal c side =>
    by_cases hc : c.val = rk s.1 <;> cases side <;>
      by_cases h0 : 0 = componentNumber s.2 <;> by_cases h1 : 1 = componentNumber s.2 <;>
      simp [polynomial,modeEntry,tensorX,tensorY,slotGate,hc,h0,h1,residualCoordinate_mode,modalDelta]
  | vertical l r h hn =>
    by_cases hl : l.val = rk s.1 <;> by_cases hr : r.val = rk s.1 <;>
      by_cases h0 : 0 = componentNumber s.2 <;>
      simp [polynomial,modeEntry,tensorX,tensorY,slotGate,hl,hr,h0,tracePull_zero,pulledMode,residualCoordinate_mode,modalDelta]
  | horizontal b a hn =>
    by_cases hb : b.val = rk s.1 <;> by_cases ha : a.val = rk s.1 <;>
      by_cases h1 : 1 = componentNumber s.2 <;>
      simp [polynomial,modeEntry,tensorX,tensorY,slotGate,hb,ha,h1,residualCoordinate_mode,modalDelta]

/-- In the active cell the undifferentiated tangential coordinate selects exactly one
multiplier index. The remaining axis uses the parity-triangular derivative. -/
def NativePacket.volumeSlot {k : ℕ} (p : NativePacket k) (s : Slot k) : ℚ :=
  let c := rk s.1
  match s.2 with
  | .inl (i,j) => (∑ n, p.divergence (multiplierCell c) n j * (derivativeEntry n i : ℚ)) / five.hx c
  | .inr (i,j) => (∑ m, p.divergence (multiplierCell c) i m * (derivativeEntry m j : ℚ)) / five.hy c

theorem NativePacket.volumeSlot_eq {k : ℕ} (p : NativePacket k) (s : Slot k) :
    (∑ c : Fin 5, (p.bulk c (tensorX s c 0).derivative (tensorY s 0) / five.hx c +
      p.bulk c (tensorX s c 1) (tensorY s 1).derivative / five.hy c)) = p.volumeSlot s := by
  rw [Finset.sum_eq_single (⟨rk s.1,rk_lt s.1⟩ : Fin 5)]
  · rcases s with ⟨c, ⟨i,j⟩ | ⟨i,j⟩⟩ <;>
      simp [bulk,volumeSlot,tensorX,tensorY,degrees,componentNumber,residualCoordinate_mode,
        residualCoordinate_derivative,Fin.val_inj,mul_ite,Finset.sum_ite_eq']
  · intro c _ hc
    have he : c.val ≠ rk s.1 := fun h => hc (Fin.ext h)
    simp [bulk,tensorX,he]
  · simp

theorem NativePacket.sparseCoeff_slot {k : ℕ} (p : NativePacket k) (s : Slot k) :
    p.sparseCoeff s = (p.volumeSlot s + ∑ f : Fin 15, ∑ j, p.face f j * (packetEdge f).modeEntry s j) / slotMass s := by
  simp only [sparseCoeff,p.volumeSlot_eq,NativeEdge.modeEntry_eq]

/-! ## Physical rotation of a local separated scalar -/

open MeasureTheory RectangularSweep
open RectangularSweep.Reflection (square rot fieldCell State Stream)

/-- Finite Legendre synthesis through the degree of the actual univariate polynomial. -/
theorem coordinate_synthesis (d : ℕ) (P : ℚ[X]) (hP : P.natDegree < d) :
    (∑ i : Fin d, residualCoordinate i P • packetPolynomial i) = P := by
  apply residualCoordinate_ext
  intro j
  simp only [map_sum, map_smul, smul_eq_mul, residualCoordinate_mode]
  by_cases hj : j < d
  · rw [Finset.sum_eq_single (⟨j,hj⟩ : Fin d)]
    · simp
    · intro i _ hi
      simp [show j ≠ i.val from fun e => hi (Fin.ext e.symm)]
    · simp
  · rw [residualCoordinate_eq_zero_of_natDegree_lt j P (by omega)]
    exact Finset.sum_eq_zero fun i _ => by simp [show j ≠ i.val by omega]

/-- Evaluation uses the rational packet normalization on a real physical coordinate. -/
def realEval (P : ℚ[X]) (t : ℝ) : ℝ := (P.map (algebraMap ℚ ℝ)).eval t

theorem coordinate_eval_sum (d : ℕ) (P : ℚ[X]) (hP : P.natDegree < d) (t : ℝ) :
    (∑ i : Fin d, (residualCoordinate i P : ℝ) * mode i t) = realEval P t := by
  have h := congrArg (fun Q => (Q.map (algebraMap ℚ ℝ)).eval t) (coordinate_synthesis d P hP)
  simpa only [Polynomial.smul_eq_C_mul, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, packetPolynomial_eval,
    eq_ratCast (algebraMap ℚ ℝ), realEval] using h

/-- A polynomial in local coordinates, rewritten in the original physical coordinate. -/
def physicalPoly (P : ℚ[X]) (a h : ℝ) : ℝ[X] :=
  (P.map (algebraMap ℚ ℝ)).comp (C h⁻¹ * (X-C a))

theorem physicalPoly_eval (P : ℚ[X]) (a h t : ℝ) :
    (physicalPoly P a h).eval t = realEval P ((t-a)/h) := by
  simp [physicalPoly, realEval, div_eq_inv_mul]

theorem physicalPoly_derivative (P : ℚ[X]) (a h t : ℝ) :
    (physicalPoly P a h).derivative.eval t = realEval P.derivative ((t-a)/h) / h := by
  simp [physicalPoly, derivative_comp, derivative_map, realEval, div_eq_inv_mul]

/-- The first component is ∂y and the second component is −∂x, each scaled by the
physical cell width. Coefficients are in the compact RT slots. -/
def localRotCoeff (r : ℕ) (c : Cell) (P Q : ℚ[X]) : Component r → ℚ
  | .inl (i,j) => residualCoordinate i P * residualCoordinate j Q.derivative / five.hy (rk c)
  | .inr (i,j) => -(residualCoordinate i P.derivative * residualCoordinate j Q) / five.hx (rk c)

/-- Local physical stream of the same two coordinate polynomials. -/
def localStream (c : Cell) (P Q : ℚ[X]) : Reflection.Stream :=
  EndpointRecovery.tensorStream (physicalPoly P (square c).left (square c).side)
    (physicalPoly Q (square c).bottom (square c).side)

theorem localStream_apply (c : Cell) (P Q : ℚ[X]) (z : ℂ) :
    (localStream c P Q).val z = realEval P (locX c z) * realEval Q (locY c z) := by
  change (physicalPoly P _ _).eval _ * (physicalPoly Q _ _).eval _ = _
  rw [physicalPoly_eval, physicalPoly_eval]
  rfl

private theorem localStream_rot (c : Cell) (P Q : ℚ[X]) (z : ℂ) :
    rot (localStream c P Q) z =
      ⟨realEval P (locX c z) * realEval Q.derivative (locY c z) / (square c).side,
       -(realEval P.derivative (locX c z) * realEval Q (locY c z)) / (square c).side⟩ := by
  rw [localStream, EndpointRecovery.rot_tensorStream, physicalPoly_derivative, physicalPoly_derivative,
    physicalPoly_eval, physicalPoly_eval]
  apply Complex.ext <;> dsimp only [locX,locY] <;> ring

private def compactCell {r : ℕ} (c : Cell) (x : Component r → ℚ) : Reflection.V c :=
  ∑ d, (x d : ℝ) • basisField (c,d) c

private theorem field_apply_eq {r : ℕ} (x : Coeff r) (c : Cell) :
    field x c = compactCell c (fun d => x (c,d)) := by
  simp only [field, evaluate, Fintype.linearCombination_apply, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single c]
  · rfl
  · intro b _ hb
    exact Finset.sum_eq_zero fun d _ => by rw [basisField_off_cell (b,d) (Ne.symm hb), smul_zero]
  · simp

private theorem compactCell_ae {r : ℕ} (c : Cell) (x : Component r → ℚ) :
    (compactCell c x : ℂ → ℂ) =ᵐ[volume.restrict (square c).cell]
      fun z => ∑ d, (x d : ℝ) • cellMode c d z := by
  have h : ∀ᵐ z ∂volume.restrict (square c).cell, ∀ d, (((x d : ℝ) • basisField (c,d) c : Reflection.V c) : ℂ → ℂ) z =
      (x d : ℝ) • cellMode c d z := by
    rw [Filter.eventually_all]
    intro d
    filter_upwards [Lp.coeFn_smul (x d : ℝ) (basisField (c,d) c), basisField_on_cell (c,d)] with z hs hb
    simpa only [Pi.smul_apply,hb] using hs
  filter_upwards [Lp.coeFn_fun_finsetSum univ (fun d => (x d : ℝ) • basisField (c,d) c), h] with z hs hz
  change ((∑ d, (x d : ℝ) • basisField (c,d) c : Reflection.V c) : ℂ → ℂ) z = _
  rw [hs]
  exact Finset.sum_congr rfl fun d _ => hz d

private theorem eval_tensor {n m : ℕ} (P Q : ℚ[X]) (hP : P.natDegree < n) (hQ : Q.natDegree < m)
    (x y h : ℝ) :
    (∑ i : Fin n, ∑ j : Fin m, ((residualCoordinate i P : ℝ) * residualCoordinate j Q / h) *
      (mode i x * mode j y)) = realEval P x * realEval Q y / h := by
  rw [← coordinate_eval_sum n P hP, ← coordinate_eval_sum m Q hQ]
  simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- All derivatives, signs, inverses of physical widths and coordinate caps bind to the
measured field of the scalar product itself. -/
theorem localRotCoeff_physical (r : ℕ) (c : Cell) (P Q : ℚ[X])
    (hP : P.natDegree < r+2) (hQ : Q.natDegree < r+2) :
    compactCell c (localRotCoeff r c P Q) = fieldCell c (localStream c P Q) := by
  apply Lp.ext
  have he : (fieldCell c (localStream c P Q) : ℂ → ℂ) =ᵐ[volume.restrict (square c).cell]
      rot (localStream c P Q) := by
    apply MemLp.coeFn_toLp
    exact (memLp_two_iff_integrable_sq_norm (Reflection.rot_continuous _).aestronglyMeasurable).2
      ((square c).integrable_cell ((Reflection.rot_continuous _).norm.pow 2).continuousOn)
  filter_upwards [compactCell_ae c (localRotCoeff r c P Q), he] with z hc hs
  rw [hc, hs, localStream_rot]
  have hPd : P.derivative.natDegree < r+1 := by have := natDegree_derivative_le P; omega
  have hQd : Q.derivative.natDegree < r+1 := by have := natDegree_derivative_le Q; omega
  apply Complex.ext
  · simpa [Fintype.sum_sum_type,Fintype.sum_prod_type,cellMode,componentAxis,degrees,localRotCoeff,
      locX,locY,←side_hy] using eval_tensor P Q.derivative hP hQd (locX c z) (locY c z) (square c).side
  · have h := congrArg Neg.neg (eval_tensor P.derivative Q hPd hQ (locX c z) (locY c z) (square c).side)
    simpa [Fintype.sum_sum_type,Fintype.sum_prod_type,cellMode,componentAxis,degrees,localRotCoeff,
      locX,locY,←side_hx,neg_div,neg_mul,Finset.sum_neg_distrib] using h

/-- Each pair denotes the product of a horizontal and a vertical coordinate polynomial. -/
abbrev ScalarTerm := ℚ[X] × ℚ[X]

def termsState (T : Cell → List ScalarTerm) : Reflection.State :=
  fun c => ((T c).map fun t => localStream c t.1 t.2).sum

/-- The compact rotated field is the sum of the local, differentiated scalar factors. -/
def rotCoeff (r : ℕ) (T : Cell → List ScalarTerm) : Coeff r :=
  fun s => ((T s.1).map fun t => localRotCoeff r s.1 t.1 t.2 s.2).sum

def TermsBounded (r : ℕ) (T : List ScalarTerm) : Prop :=
  ∀ t ∈ T, t.1.natDegree < r+2 ∧ t.2.natDegree < r+2

private theorem compactCell_add {r : ℕ} (c : Cell) (a b : Component r → ℚ) :
    compactCell c (fun d => a d + b d) = compactCell c a + compactCell c b := by
  simp [compactCell,add_smul,Finset.sum_add_distrib]

/-- The field evaluated in the physical RT basis is exactly the measured scalar rotation
for any finite separated representation respecting the scalar degree budget. -/
theorem field_rotCoeff (r : ℕ) (T : Cell → List ScalarTerm) (h : ∀ c, TermsBounded r (T c)) :
    field (rotCoeff r T) = Reflection.field (termsState T) := by
  apply PiLp.ext
  intro c
  rw [field_apply_eq,Reflection.field_apply]
  have aux (ts : List ScalarTerm) (ht : TermsBounded r ts) :
      compactCell c (fun d => (ts.map fun t => localRotCoeff r c t.1 t.2 d).sum) =
        fieldCell c ((ts.map fun t => localStream c t.1 t.2).sum) := by
    induction ts with
    | nil => simp [compactCell]
    | cons t ts ih =>
      have hd := ht t (List.mem_cons_self ..)
      simp only [List.map_cons,List.sum_cons,map_add]
      rw [compactCell_add,localRotCoeff_physical _ _ _ _ hd.1 hd.2,
        ih (fun t h => ht t (List.mem_cons_of_mem _ h))]
  exact aux (T c) (h c)

/-- The underlying scalar in local coordinates, before its rotation. -/
def termsValue (T : List ScalarTerm) (x y : ℝ) : ℝ :=
  (T.map fun t => realEval t.1 x * realEval t.2 y).sum

theorem termsState_value (T : Cell → List ScalarTerm) (c : Cell) (z : ℂ) :
    (termsState T c).val z = termsValue (T c) (locX c z) (locY c z) := by
  have aux (ts : List ScalarTerm) :
      ((ts.map fun t => localStream c t.1 t.2).sum : Reflection.Stream).val z =
        termsValue ts (locX c z) (locY c z) := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      change (localStream c t.1 t.2).val z + _ = _ + _
      exact congrArg₂ (·+·) (localStream_apply c t.1 t.2 z) ih
  exact aux _

/-- The integrated packet factors vanish at both endpoints in their local coordinate. -/
def bubblePolynomial (i : ℕ) : ℚ[X] := (1/2 : ℚ) • (packetPolynomial (i+2)-packetPolynomial i)

@[simp] theorem bubblePolynomial_eval (i : ℕ) (t : ℝ) : realEval (bubblePolynomial i) t = integratedMode i t := by
  simp only [realEval,bubblePolynomial,Polynomial.smul_eq_C_mul,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_sub,eval_mul,eval_C,eval_sub,packetPolynomial_eval,eq_ratCast (algebraMap ℚ ℝ),
    Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,integratedMode]
  ring

theorem bubblePolynomial_degree (r : ℕ) (i : Fin r) : (bubblePolynomial i).natDegree < r+2 := by
  apply (natDegree_smul_le ..).trans_lt
  exact (natDegree_sub_le ..).trans_lt (by simp)

def tracePolynomial {r : ℕ} (a : Fin r → ℚ) : ℚ[X] := ∑ i, a i • bubblePolynomial i

theorem tracePolynomial_degree {r : ℕ} (a : Fin r → ℚ) : (tracePolynomial a).natDegree < r+2 := by
  apply Nat.lt_succ_of_le
  apply natDegree_sum_le_of_forall_le
  exact fun i _ => (natDegree_smul_le ..).trans (Nat.le_of_lt_succ (bubblePolynomial_degree r i))

@[simp] theorem tracePolynomial_eval {r : ℕ} (a : Fin r → ℚ) (t : ℝ) :
    realEval (tracePolynomial a) t = ∑ i, (a i : ℝ)*integratedMode i t := by
  simp only [tracePolynomial,realEval,Polynomial.smul_eq_C_mul,Polynomial.map_sum,Polynomial.map_mul,
    Polynomial.map_C,eval_finsetSum,eval_mul,eval_C,eq_ratCast (algebraMap ℚ ℝ)]
  exact Finset.sum_congr rfl fun i _ => congrArg ((a i : ℝ)* ·) (bubblePolynomial_eval i t)

theorem tracePull_eval (j : ℕ) (P : ℚ[X]) (t : ℝ) :
    realEval (tracePull (some j) P) t = realEval P (((j : ℝ)+t)/2) := by
  simp only [realEval,tracePull,Polynomial.map_comp,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,
    map_X,eval_comp,eval_add,eval_mul,eval_C,eval_X,eq_ratCast (algebraMap ℚ ℝ),Rat.cast_div,
    Rat.cast_one,Rat.cast_ofNat,Rat.cast_natCast]
  congr 1
  ring

@[simp] theorem realEval_X (x : ℝ) : realEval X x = x := by simp [realEval]
@[simp] theorem realEval_hat (x : ℝ) : realEval (1-X) x = 1-x := by simp [realEval]
@[simp] theorem realEval_smul (a : ℚ) (P : ℚ[X]) (x : ℝ) : realEval (a • P) x = a * realEval P x := by
  simp only [realEval,Polynomial.smul_eq_C_mul,Polynomial.map_mul,Polynomial.map_C,eval_mul,eval_C,
    eq_ratCast (algebraMap ℚ ℝ)]

/-- The five shared interior edges and the interior vertex in the checked scalar hierarchy. -/
def interiorTerms {r : ℕ} (H : Hierarchy r) : Cell → List ScalarTerm :=
  ![[(X,tracePolynomial H.coarse)],
    [(1-X,tracePull (some 0) (tracePolynomial H.coarse)),(X,tracePolynomial H.lowerVertical),
      (tracePolynomial H.leftHorizontal,X),(H.vertex • X,X)],
    [(1-X,tracePolynomial H.lowerVertical),(tracePolynomial H.rightHorizontal,X),
      (H.vertex • (1-X),X)],
    [(1-X,tracePolynomial H.upperVertical),(tracePolynomial H.rightHorizontal,1-X),
      (H.vertex • (1-X),1-X)],
    [(1-X,tracePull (some 1) (tracePolynomial H.coarse)),(X,tracePolynomial H.upperVertical),
      (tracePolynomial H.leftHorizontal,1-X),(H.vertex • X,1-X)]]

private theorem bounded_cons {r : ℕ} (t : ScalarTerm) (T : List ScalarTerm) :
    TermsBounded r (t::T) ↔ (t.1.natDegree < r+2 ∧ t.2.natDegree < r+2) ∧ TermsBounded r T := by
  simp [TermsBounded]

private theorem bounded_nil (r : ℕ) : TermsBounded r [] := by simp [TermsBounded]

theorem interiorTerms_bounded {r : ℕ} (H : Hierarchy r) (c : Cell) : TermsBounded r (interiorTerms H c) := by
  have hX : (X : ℚ[X]).natDegree < r+2 := by simp
  have hhat : (1-X : ℚ[X]).natDegree < r+2 := (natDegree_sub_le ..).trans_lt (by simp)
  have ht (j) (a : Fin r → ℚ) := (tracePull_degree (some j) (tracePolynomial a)).trans_lt (tracePolynomial_degree a)
  have hs (P : ℚ[X]) (h : P.natDegree < r+2) := (natDegree_smul_le H.vertex P).trans_lt h
  fin_cases c
  case' «0» => change TermsBounded r [(X,tracePolynomial H.coarse)]
  case' «1» => change TermsBounded r [(1-X,tracePull (some 0) (tracePolynomial H.coarse)),(X,tracePolynomial H.lowerVertical),(tracePolynomial H.leftHorizontal,X),(H.vertex • X,X)]
  case' «2» => change TermsBounded r [(1-X,tracePolynomial H.lowerVertical),(tracePolynomial H.rightHorizontal,X),(H.vertex • (1-X),X)]
  case' «3» => change TermsBounded r [(1-X,tracePolynomial H.upperVertical),(tracePolynomial H.rightHorizontal,1-X),(H.vertex • (1-X),1-X)]
  case' «4» => change TermsBounded r [(1-X,tracePull (some 1) (tracePolynomial H.coarse)),(X,tracePolynomial H.upperVertical),(tracePolynomial H.leftHorizontal,1-X),(H.vertex • X,1-X)]
  all_goals simp only [bounded_cons,bounded_nil, hX,hhat,tracePolynomial_degree,ht,hs X hX,hs (1-X) hhat,and_self]

/-- Each compressed bubble block contributes one pair of integrated polynomials per rank. -/
def SeparatedHierarchy.bubbleTerms {r : ℕ} (p : SeparatedHierarchy r) (c : Cell) : List ScalarTerm :=
  List.ofFn fun t : Fin (p.rank (scalarPacketCell c)) =>
    (tracePolynomial (fun i => dyadic p.factorExponent (p.leftFactor _ t i)),
     tracePolynomial (fun i => dyadic p.factorExponent (p.rightFactor _ t i)))

def SeparatedHierarchy.terms {r : ℕ} (p : SeparatedHierarchy r) (c : Cell) : List ScalarTerm :=
  p.bubbleTerms c ++ interiorTerms p.decode c

theorem SeparatedHierarchy.terms_bounded {r : ℕ} (p : SeparatedHierarchy r) (c : Cell) :
    TermsBounded r (p.terms c) := by
  intro t h
  rcases List.mem_append.mp h with hb | hi
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
    exact ⟨tracePolynomial_degree _,tracePolynomial_degree _⟩
  · exact interiorTerms_bounded _ _ _ hi

private theorem dyadic_dot {n : ℕ} (e : ℕ) (a b : Fin n → ℤ) :
    dyadic (2*e) (∑ i, a i*b i) = ∑ i, dyadic e (a i)*dyadic e (b i) := by
  simp only [dyadic,two_mul,pow_add,Int.cast_sum,Int.cast_mul,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem SeparatedHierarchy.bubbleTerms_value {r : ℕ} (p : SeparatedHierarchy r) (c : Cell) (x y : ℝ) :
    termsValue (p.bubbleTerms c) x y =
      ∑ i, ∑ j, (p.decode.bubble c i j : ℝ)*integratedMode i x*integratedMode j y := by
  simp only [termsValue,bubbleTerms,List.map_ofFn,List.sum_ofFn,Function.comp_apply,tracePolynomial_eval,
    decode,dyadic_dot,Rat.cast_sum,Rat.cast_mul,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]; enter [2,j]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => by ring

@[simp] theorem termsValue_append (A B : List ScalarTerm) (x y : ℝ) :
    termsValue (A++B) x y = termsValue A x y + termsValue B x y := by simp [termsValue]

/-- The compressed factor rows reproduce the already glued scalar on the five original
cells. Both half restrictions come from the single polynomial on the east of the coarse cell. -/
theorem SeparatedHierarchy.termsState_eq {r : ℕ} (p : SeparatedHierarchy r) :
    termsState p.terms = hierarchicalState p.decode := by
  funext c
  apply Subtype.ext
  funext z
  rw [termsState_value, hierarchicalState_localValue, Hierarchy.localValue_formula]
  simp only [terms,termsValue_append,bubbleTerms_value,add_right_inj]
  generalize locX c z = x
  generalize locY c z = y
  fin_cases c <;> simp [interiorTerms,termsValue,tracePull_eval] <;> ring

/-- The compact modal coefficients used in Gram arithmetic determine a genuine weak
zero-exterior stream with no feasibility assumption. -/
theorem SeparatedHierarchy.rotCoeff_mem {r : ℕ} (p : SeparatedHierarchy r) :
    field (rotCoeff r p.terms) ∈ RectangularSweep.RT0Weak.weakKernel := by
  rw [field_rotCoeff r _ p.terms_bounded,p.termsState_eq]
  exact hierarchicalField_mem p.decode

def SeparatedHierarchy.stream {r : ℕ} (p : SeparatedHierarchy r) : Stream r :=
  ⟨rotCoeff r p.terms,(compactNativeMatrix_rat_iff r _).mpr p.rotCoeff_mem⟩

/-! ## A free scalar potential on the same five cells -/

/-- Read the sweep cell owning a mesh-by-row cell index. -/
def sweepCell : ℕ → Cell | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 2 | _ => 3

@[simp] theorem sweepCell_rk (c : Cell) : sweepCell (rk c) = c := by fin_cases c <;> rfl

def termCoeff (T : List ScalarTerm) (e d : ℕ) : ℚ := (T.map fun t => t.1.coeff e * t.2.coeff d).sum

/-- Coefficients of the exact scalar in the monomial convention of the physical free-gradient theorem. -/
def termsScalar (r : ℕ) (T : Cell → List ScalarTerm) : Fin (scalarSize 5 (r+1)) → ℚ :=
  fun s => let (c,e,d) := decodeScalar (r+1) s.val
           termCoeff (T (sweepCell c)) e d

private theorem termsScalar_sc (r : ℕ) (T : Cell → List ScalarTerm) (c e d : ℕ)
    (hc : c < 5) (he : e < r+2) (hd : d < r+2) :
    sc (termsScalar r T) c e d = termCoeff (T (sweepCell c)) e d := by
  unfold sc
  rw [dif_pos ⟨hc,he,hd⟩]
  simp only [termsScalar,decodeScalar_encode (r+1) c e d he hd]

private theorem realEval_monomials (P : ℚ[X]) (n : ℕ) (hn : P.natDegree < n) (x : ℝ) :
    realEval P x = ∑ i ∈ range n, (P.coeff i : ℝ)*x^i := by
  have h := congrArg (fun Q => (Q.map (algebraMap ℚ ℝ)).eval x) (P.as_sum_range_C_mul_X_pow' hn)
  simpa only [realEval,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
    map_X,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eq_ratCast (algebraMap ℚ ℝ)] using h

private theorem termsCoeff_eval (r : ℕ) (T : List ScalarTerm) (ht : TermsBounded r T) (x y : ℝ) :
    coeffPoly (r+2) (fun e d => (termCoeff T e d : ℝ)) x y = termsValue T x y := by
  induction T with
  | nil => simp [coeffPoly,termCoeff,termsValue]
  | cons t ts ih =>
    obtain ⟨hd,ht⟩ := bounded_cons _ _ |>.mp ht
    have hi := ih ht
    unfold coeffPoly at hi ⊢
    simp only [termCoeff,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul,add_mul,Finset.sum_add_distrib]
    change _ + _ = realEval t.1 x * realEval t.2 y + termsValue ts x y
    congr 1
    · rw [realEval_monomials t.1 _ hd.1,realEval_monomials t.2 _ hd.2]
      simp only [Finset.sum_mul,Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => by ring

/-- Original scalar cell polynomials, including the one unbroken coarse polynomial. -/
theorem termsScalar_value (r : ℕ) (T : Cell → List ScalarTerm) (ht : ∀ c, TermsBounded r (T c)) (c : Cell) :
    scalar5 (r+1) (termsScalar r T) c = (termsState T c).val := by
  funext z
  rw [termsState_value, ← termsCoeff_eval r _ (ht c)]
  unfold scalar5 rectScalar coeffPoly
  refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun d hd => ?_
  change (sc (termsScalar r T) (rk c) e d : ℝ) * locX c z ^ e * locY c z ^ d = _
  rw [termsScalar_sc r T _ _ _ (rk_lt c) (mem_range.mp he) (mem_range.mp hd),sweepCell_rk]

/-- The quarter turn of these compact slots is exactly the ordinary physical gradient. -/
theorem packetGradient_rotCoeff (r : ℕ) (T : Cell → List ScalarTerm) (ht : ∀ c, TermsBounded r (T c)) :
    WitnessConformity.packetGradient r (rotCoeff r T) = scalarGradient5 (r+1) (termsScalar r T) := by
  change Complex.I • field (rotCoeff r T) = _
  rw [field_rotCoeff _ _ ht]
  apply PiLp.ext
  intro c
  rw [PiLp.smul_apply,Reflection.field_apply]
  apply Lp.ext
  have he : (fieldCell c (termsState T c) : ℂ → ℂ) =ᵐ[volume.restrict (square c).cell] rot (termsState T c) := by
    apply MemLp.coeFn_toLp
    exact (memLp_two_iff_integrable_sq_norm (Reflection.rot_continuous _).aestronglyMeasurable).2
      ((square c).integrable_cell ((Reflection.rot_continuous _).norm.pow 2).continuousOn)
  filter_upwards [Lp.coeFn_smul Complex.I (fieldCell c (termsState T c)), he,
    (memLp_gradient (contDiff_scalar5 (r+1) (termsScalar r T) c) c).coeFn_toLp] with z hs hz hg
  change (Complex.I • fieldCell c (termsState T c) : Reflection.V c) z =
    ((memLp_gradient (contDiff_scalar5 (r+1) (termsScalar r T) c) c).toLp _) z
  rw [hs,Pi.smul_apply,hz,hg,termsScalar_value _ _ ht]
  apply Complex.ext <;> simp [Reflection.rot,FrozenTrace.gradient,smul_eq_mul,Complex.mul_re,Complex.mul_im]

/-- Rational polynomial trace on a named side in its own tangential coordinate. -/
def sideTerm (side : Side) (t : ScalarTerm) : ℚ[X] := match side with
  | .west => t.1.eval 0 • t.2 | .east => t.1.eval 1 • t.2
  | .south => t.2.eval 0 • t.1 | .north => t.2.eval 1 • t.1

def sidePoly (side : Side) (T : List ScalarTerm) : ℚ[X] := (T.map (sideTerm side)).sum

private def capTrace (d : ℕ) (side : Side) (S : ℕ → ℕ → ℚ) (m : ℕ) : ℚ := match side with
  | .west => S 0 m | .east => ∑ e ∈ range d, S e m
  | .south => S m 0 | .north => ∑ f ∈ range d, S m f

private theorem capTrace_add (d : ℕ) (s : Side) (F G : ℕ → ℕ → ℚ) (m : ℕ) :
    capTrace d s (fun a b => F a b + G a b) m = capTrace d s F m + capTrace d s G m := by
  cases s <;> simp [capTrace,Finset.sum_add_distrib]

private theorem sideTerm_coeff (r : ℕ) (t : ScalarTerm) (s : Side) (m : ℕ)
    (hx : t.1.natDegree < r+2) (hy : t.2.natDegree < r+2) :
    (sideTerm s t).coeff m = capTrace (r+2) s (fun a b => t.1.coeff a * t.2.coeff b) m := by
  cases s <;> simp only [sideTerm,capTrace,coeff_smul,smul_eq_mul,←coeff_zero_eq_eval_zero]
  · rw [← Finset.sum_mul,coef_sum_eval _ _ hx]
  · exact mul_comm _ _
  · rw [← Finset.mul_sum,coef_sum_eval _ _ hy,mul_comm]

private theorem sidePoly_coeff (r : ℕ) (T : List ScalarTerm) (ht : TermsBounded r T) (s : Side) (m : ℕ) :
    (sidePoly s T).coeff m = capTrace (r+2) s (termCoeff T) m := by
  induction T with
  | nil => cases s <;> simp [sidePoly,termCoeff,capTrace]
  | cons t ts ih =>
    obtain ⟨hd,ht⟩ := (bounded_cons _ _).mp ht
    change (sideTerm s t + sidePoly s ts).coeff m = capTrace (r+2) s (fun a b => _ + termCoeff ts a b) m
    rw [coeff_add, capTrace_add, sideTerm_coeff _ _ _ _ hd.1 hd.2, ih ht]

private theorem sidePoly_degree (r : ℕ) (s : Side) (T : List ScalarTerm) (ht : TermsBounded r T) :
    (sidePoly s T).natDegree < r+2 := by
  induction T with
  | nil => simp [sidePoly]
  | cons t ts ih =>
    obtain ⟨hd,ht⟩ := (bounded_cons _ _).mp ht
    apply (natDegree_add_le ..).trans_lt
    exact max_lt (by cases s <;> first | exact (natDegree_smul_le ..).trans_lt hd.1 | exact (natDegree_smul_le ..).trans_lt hd.2) (ih ht)

/-- The four vertical and two horizontal equalities on the scalar. The lower and upper
restrictions refer to a single east trace of C0. Exterior traces are free. -/
structure TermsTied (T : Cell → List ScalarTerm) : Prop where
  lower : tracePull (some 0) (sidePoly .east (T 0)) = sidePoly .west (T 1)
  upper : tracePull (some 1) (sidePoly .east (T 0)) = sidePoly .west (T 4)
  lowerRight : sidePoly .east (T 1) = sidePoly .west (T 2)
  upperRight : sidePoly .east (T 4) = sidePoly .west (T 3)
  leftAbove : sidePoly .north (T 1) = sidePoly .south (T 4)
  rightAbove : sidePoly .north (T 2) = sidePoly .south (T 3)

private theorem TermsTied.vertical {T : Cell → List ScalarTerm} (h : TermsTied T) (L R : ℕ) (q : Option ℕ)
    (hf : (L,R,q) ∈ five.vfaces) :
    tracePull q (sidePoly .east (T (sweepCell L))) = sidePoly .west (T (sweepCell R)) := by
  simp [five] at hf
  rcases hf with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  exacts [h.lower,h.upper,h.lowerRight,h.upperRight]

private theorem TermsTied.horizontal {T : Cell → List ScalarTerm} (h : TermsTied T) (B A : ℕ)
    (hf : (B,A) ∈ five.hfaces) : sidePoly .north (T (sweepCell B)) = sidePoly .south (T (sweepCell A)) := by
  simp [five] at hf
  rcases hf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  exacts [h.leftAbove,h.rightAbove]

private theorem vface_indices (L R : ℕ) (q : Option ℕ) (hf : (L,R,q) ∈ five.vfaces) :
    L < 5 ∧ R < 5 ∧ L ≠ R := by
  simp [five] at hf
  rcases hf with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide

private theorem hface_indices (B A : ℕ) (hf : (B,A) ∈ five.hfaces) : B < 5 ∧ A < 5 ∧ B ≠ A := by
  simp [five] at hf
  rcases hf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

/-- Exact face-polynomial equalities imply admission to the physical tied scalar matrix. -/
theorem termsScalar_tied (r : ℕ) (T : Cell → List ScalarTerm) (ht : ∀ c, TermsBounded r (T c))
    (h : TermsTied T) : termsScalar r T ∈ LinearMap.ker (tiedMatrix (r+1)).mulVecLin := by
  apply (mem_ker_listMatrix_iff (tiedEnt (r+1)) (tiedRows (r+1)) _ (termsScalar r T)).mpr
  intro row hr
  rw [show ((fun j : Fin (scalarSize 5 (r+1)) => tiedEnt (r+1) row j.val) ⬝ᵥ termsScalar r T) = _ from
    sum_scalar 5 (r+1) row.entry (termsScalar r T)]
  simp only [tiedRows,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_range] at hr
  rcases hr with ⟨⟨L,R,q⟩,hf,m,hm,rfl⟩ | ⟨⟨B,A⟩,hf,m,hm,rfl⟩
  · obtain ⟨hl,hr,hn⟩ := vface_indices _ _ _ hf
    simp only [TiedRow.entry]
    rw [scalar_vslice _ L R m (fun i => tieCoeff q i m) hl hr hn hm,sub_eq_zero,Finset.sum_comm]
    have he := congrArg (fun P : ℚ[X] => P.coeff m) (h.vertical L R q hf)
    have hp := pull_coeff q (sidePoly .east (T (sweepCell L)))
      (sidePoly_degree r _ _ (ht _)) (⟨m,hm⟩ : Fin (r+2))
    change (tracePull q (sidePoly .east (T (sweepCell L)))).coeff m = _ at he
    rw [show (tracePull q (sidePoly .east (T (sweepCell L)))).coeff m = _ from hp,
      sidePoly_coeff r _ (ht _) .west m] at he
    rw [termsScalar_sc r T R 0 m hr (by omega) hm]
    refine Eq.trans ?_ he
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [sidePoly_coeff r _ (ht _) .east d]
    change _ = (∑ e ∈ range (r+2), termCoeff (T (sweepCell L)) e d)*_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun e he => congrArg (· * _) (termsScalar_sc r T L e d hl (mem_range.mp he) (mem_range.mp hd))
  · obtain ⟨hb,ha,hn⟩ := hface_indices _ _ hf
    simp only [TiedRow.entry]
    rw [scalar_hslice _ B A m hb ha hn hm,sub_eq_zero]
    have he := congrArg (fun P : ℚ[X] => P.coeff m) (h.horizontal B A hf)
    change (sidePoly .north (T (sweepCell B))).coeff m = _ at he
    rw [sidePoly_coeff r _ (ht _) .north m,sidePoly_coeff r _ (ht _) .south m] at he
    rw [termsScalar_sc r T A m 0 ha hm (by omega)]
    exact (Finset.sum_congr rfl fun d hd => termsScalar_sc r T B m d hb hm (mem_range.mp hd)).trans he

theorem packetGradient_mem_of_ties (r : ℕ) (T : Cell → List ScalarTerm) (ht : ∀ c, TermsBounded r (T c))
    (h : TermsTied T) : WitnessConformity.packetGradient r (rotCoeff r T) ∈ RectangularSweep.RT0Weak.weakKernelᗮ := by
  rw [packetGradient_rotCoeff r T ht]
  exact WitnessConformity.five_gradient_mem_orthogonal _ _ (termsScalar_tied r T ht h)

private theorem tracePull_add (q : Option ℕ) (P Q : ℚ[X]) : tracePull q (P+Q) = tracePull q P + tracePull q Q := by
  cases q <;> simp [tracePull,add_comp]

@[simp] theorem sidePoly_append (s : Side) (A B : List ScalarTerm) : sidePoly s (A++B) = sidePoly s A + sidePoly s B := by
  simp [sidePoly]

theorem TermsTied.append {A B : Cell → List ScalarTerm} (a : TermsTied A) (b : TermsTied B) :
    TermsTied (fun c => A c ++ B c) := by
  constructor <;> simp only [sidePoly_append,tracePull_add]
  exacts [congrArg₂ (·+·) a.lower b.lower,congrArg₂ (·+·) a.upper b.upper,
    congrArg₂ (·+·) a.lowerRight b.lowerRight,congrArg₂ (·+·) a.upperRight b.upperRight,
    congrArg₂ (·+·) a.leftAbove b.leftAbove,congrArg₂ (·+·) a.rightAbove b.rightAbove]

@[simp] theorem bubblePolynomial_at_zero (i : ℕ) : (bubblePolynomial i).eval 0 = 0 := by
  simp [bubblePolynomial,pow_add]
@[simp] theorem bubblePolynomial_at_one (i : ℕ) : (bubblePolynomial i).eval 1 = 0 := by
  simp [bubblePolynomial]
@[simp] theorem tracePolynomial_at_zero {r : ℕ} (a : Fin r → ℚ) : (tracePolynomial a).eval 0 = 0 := by
  simp [tracePolynomial,eval_finsetSum]
@[simp] theorem tracePolynomial_at_one {r : ℕ} (a : Fin r → ℚ) : (tracePolynomial a).eval 1 = 0 := by
  simp [tracePolynomial,eval_finsetSum]

@[simp] theorem SeparatedHierarchy.bubble_side {r : ℕ} (p : SeparatedHierarchy r) (c : Cell) (s : Side) :
    sidePoly s (p.bubbleTerms c) = 0 := by
  cases s <;> simp [sidePoly,bubbleTerms,sideTerm,List.map_ofFn,List.sum_ofFn]

private theorem interiorTerms_tied {r : ℕ} (H : Hierarchy r) : TermsTied (interiorTerms H) := by
  constructor <;> simp [interiorTerms,sidePoly,sideTerm,tracePull]

theorem SeparatedHierarchy.terms_tied {r : ℕ} (p : SeparatedHierarchy r) : TermsTied p.terms := by
  apply TermsTied.append _ (interiorTerms_tied _)
  constructor <;> simp [tracePull_zero]

/-- Free exterior coefficient blocks have the original geometric side assignment. Interior
bubble and edge data retain their compressed stream layout. Corner values are in increasing
integer grid-point order with the fixed origin and hanging midpoint omitted. -/
structure FreeHierarchy (r : ℕ) where
  interior : SeparatedHierarchy r
  exterior : Fin 9 → Fin r → ℚ
  vertex : Fin 9 → ℚ

/-- One exterior polynomial extended by the hat on its own cell. -/
def onSide (s : Side) (P : ℚ[X]) : ScalarTerm := match s with
  | .west => (1-X,P) | .east => (X,P) | .south => (P,1-X) | .north => (P,X)

/-- Assign each free scalar exterior block to its original cell and side. The right
fine cells load the two east blocks before the two horizontal blocks. -/
def freeExteriorLayout (c : Cell) : List (Fin 9 × Side) :=
  match c.val with
  | 0 => [(0,.west),(1,.south),(2,.north)]
  | 1 => [(3,.south)]
  | 2 => [(5,.east),(7,.south)]
  | 3 => [(6,.east),(8,.north)]
  | _ => [(4,.north)]

def FreeHierarchy.outerTerms {r : ℕ} (p : FreeHierarchy r) (c : Cell) : List ScalarTerm :=
  (freeExteriorLayout c).map fun (i,s) => onSide s (tracePolynomial (p.exterior i))

private theorem FreeHierarchy.outerTied {r : ℕ} (p : FreeHierarchy r) : TermsTied p.outerTerms := by
  constructor <;> simp [outerTerms,freeExteriorLayout,sidePoly,sideTerm,onSide,tracePull_zero]

private theorem onSide_degree {r : ℕ} (s : Side) (a : Fin r → ℚ) :
    (onSide s (tracePolynomial a)).1.natDegree < r+2 ∧ (onSide s (tracePolynomial a)).2.natDegree < r+2 := by
  have hh : (1-X : ℚ[X]).natDegree < r+2 := (natDegree_sub_le ..).trans_lt (by simp)
  cases s <;> simp [onSide,tracePolynomial_degree,hh]

private theorem FreeHierarchy.outerBounded {r : ℕ} (p : FreeHierarchy r) (c : Cell) : TermsBounded r (p.outerTerms c) := by
  fin_cases c <;> simp [outerTerms,freeExteriorLayout,bounded_cons,bounded_nil,onSide_degree]

/-- Bilinear interpolation of four corner values, ordered southwest, southeast,
northwest and northeast. -/
def vertexTerms (a b c d : ℚ) : List ScalarTerm :=
  [(a • (1-X),1-X),(b • X,1-X),(c • (1-X),X),(d • X,X)]

/-- The hanging midpoint uses the mean of the two coarse endpoints in the bilinear part.
The concurrent coarse edge bubble already contributes its own midpoint value. -/
def FreeHierarchy.cornerTerms {r : ℕ} (p : FreeHierarchy r) (c : Cell) : List ScalarTerm :=
  let v := p.vertex
  let mid := (v 1 + v 2)/2
  match c.val with
  | 0 => vertexTerms 0 (v 1) (v 0) (v 2)
  | 1 => vertexTerms (v 1) (v 3) mid (v 4)
  | 2 => vertexTerms (v 3) (v 6) (v 4) (v 7)
  | 3 => vertexTerms (v 4) (v 7) (v 5) (v 8)
  | _ => vertexTerms mid (v 4) (v 2) (v 5)

private def lerp (a b : ℚ) : ℚ[X] := a • (1-X) + b • X

private theorem vertex_side (s : Side) (a b c d : ℚ) : sidePoly s (vertexTerms a b c d) =
    match s with | .west => lerp a c | .east => lerp b d | .south => lerp a b | .north => lerp c d := by
  cases s <;> simp [sidePoly,vertexTerms,sideTerm,lerp]

private theorem lerp_half (up : Bool) (a b : ℚ) : tracePull (some (if up then 1 else 0)) (lerp a b) =
    if up then lerp ((a+b)/2) b else lerp a ((a+b)/2) := by
  cases up <;> apply Polynomial.funext <;> intro t <;> simp [tracePull,lerp] <;> ring

private theorem FreeHierarchy.cornerTied {r : ℕ} (p : FreeHierarchy r) : TermsTied p.cornerTerms := by
  constructor <;> simp [cornerTerms,vertex_side]
  · exact lerp_half false _ _
  · exact lerp_half true _ _

private theorem vertexBounded (r : ℕ) (a b c d : ℚ) : TermsBounded r (vertexTerms a b c d) := by
  have hX : (X : ℚ[X]).natDegree < r+2 := by simp
  have hh : (1-X : ℚ[X]).natDegree < r+2 := (natDegree_sub_le ..).trans_lt (by simp)
  have hs (k : ℚ) (P : ℚ[X]) (h : P.natDegree < r+2) := (natDegree_smul_le k P).trans_lt h
  simp only [vertexTerms,bounded_cons,bounded_nil,hX,hh,hs _ _ hh,hs _ _ hX,and_self]

private theorem FreeHierarchy.cornerBounded {r : ℕ} (p : FreeHierarchy r) (c : Cell) : TermsBounded r (p.cornerTerms c) := by
  fin_cases c <;> apply vertexBounded

def FreeHierarchy.terms {r : ℕ} (p : FreeHierarchy r) (c : Cell) : List ScalarTerm :=
  p.interior.terms c ++ p.outerTerms c ++ p.cornerTerms c

theorem FreeHierarchy.terms_tied {r : ℕ} (p : FreeHierarchy r) : TermsTied p.terms :=
  (p.interior.terms_tied.append p.outerTied).append p.cornerTied

theorem FreeHierarchy.terms_bounded {r : ℕ} (p : FreeHierarchy r) (c : Cell) : TermsBounded r (p.terms c) := by
  intro t h
  rcases List.mem_append.mp h with hi | hv
  · rcases List.mem_append.mp hi with hb | he
    · exact p.interior.terms_bounded c t hb
    · exact p.outerBounded c t he
  · exact p.cornerBounded c t hv

/-- Free-boundary gradient membership for every input packet under the specified edge and
vertex constructor, with no hypotheses on the input numbers or on a trace decoder. -/
theorem FreeHierarchy.gradient_mem {r : ℕ} (p : FreeHierarchy r) :
    WitnessConformity.packetGradient r (rotCoeff r p.terms) ∈ RectangularSweep.RT0Weak.weakKernelᗮ :=
  packetGradient_mem_of_ties _ _ p.terms_bounded p.terms_tied

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessFields
