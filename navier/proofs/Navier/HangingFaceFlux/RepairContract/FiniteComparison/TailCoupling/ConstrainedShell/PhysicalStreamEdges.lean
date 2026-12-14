import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.PhysicalTerminal
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DegreeEdgeTraceRepair.Primitive
import Navier.HangingFaceFlux.RepairContract.PhysicalRT0.Tensor
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.WeakSpace.GluedInclusion

/-! Exact measured pairings of the terminal shell with the physical scalar edge lifts. -/

noncomputable section

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.PhysicalStreamEdges

open Polynomial MeasureTheory Finset RectangularSweep RangeCertificate PhysicalTerminal MovingQuotient
open RectangularSweep.Reflection (square)
open DegreeEdgeTraceRepair (coarsePair)

/-- The shifted mode in the increasing physical coordinate, with value one at the right end. -/
def L (n : ℕ) : ℝ[X] := (-1 : ℝ)^n • DegreeEdgeTraceRepair.mode n

private theorem eval_L (n : ℕ) (x : ℝ) : (L n).eval x = RangeCertificate.mode n x := by
  symm
  simpa [RangeCertificate.mode, L, DegreeEdgeTraceRepair.mode, PhysicalRTk.legendre,
    eval_smul, smul_eq_mul, eval_map, eval₂_map, aeval_def,
    RingHom.ext_int ((algebraMap ℚ ℝ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℝ)] using
    (shiftedLegendre_eval_symm n (1 - x : ℝ))

private theorem L_degree (n : ℕ) : (L n).natDegree = n := by
  rw [L, natDegree_smul _ (by positivity), DegreeEdgeTraceRepair.mode_natDegree]

private theorem L_low {i j : ℕ} (h : i < j) : L i ∈ degreeLT ℝ j :=
  mem_degreeLT.mpr (degree_le_natDegree.trans_lt (by rw [L_degree]; exact_mod_cast h))

private theorem L_orthogonal (n : ℕ) {q : ℝ[X]} (hq : q ∈ degreeLT ℝ n) :
    coarsePair (L n) q = 0 := by
  simp [L, DegreeEdgeTraceRepair.mode_orthogonal n hq]

private theorem L_gram (i j : ℕ) :
    coarsePair (L i) (L j) = if i = j then 1 / (2 * (i : ℝ) + 1) else 0 := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [if_neg h.ne, DegreeEdgeTraceRepair.coarsePair_comm, L_orthogonal j (L_low h)]
  · simp only [L, if_true, map_smul, LinearMap.smul_apply, smul_eq_mul,
      DegreeEdgeTraceRepair.mode_mass, ← mul_assoc, ← mul_pow]
    norm_num
  · rw [if_neg h.ne', L_orthogonal i (L_low h)]

/-- Legendre coefficient obtained by normalizing the unit-interval moment. -/
def coefficient (n : ℕ) (q : ℝ[X]) : ℝ :=
  (2 * (n : ℝ) + 1) * coarsePair (L n) q

private theorem coefficient_eq (n : ℕ) {q : ℝ[X]} (hq : q ∈ degreeLE ℝ n) :
    coefficient n q = (-1 : ℝ)^n * DegreeEdgeTraceRepair.topCoefficient n q := by
  simp only [coefficient, L, map_smul, LinearMap.smul_apply, smul_eq_mul,
    DegreeEdgeTraceRepair.mode_pair_coefficient n hq, DegreeEdgeTraceRepair.mode_mass]
  field_simp

private theorem crop_low (n : ℕ) {q : ℝ[X]} (hq : q ∈ degreeLE ℝ n) :
    q - coefficient n q • L n ∈ degreeLT ℝ n := by
  simpa only [L, coefficient_eq n hq, smul_smul, mul_assoc, ← mul_pow, neg_one_mul,
    neg_neg, one_pow, mul_one, DegreeEdgeTraceRepair.crop, mul_comm ((-1 : ℝ)^n)
      (DegreeEdgeTraceRepair.topCoefficient n q)] using DegreeEdgeTraceRepair.crop_mem n hq

private theorem expand (n : ℕ) {q : ℝ[X]} (hq : q ∈ degreeLT ℝ n) :
    ∑ i ∈ range n, coefficient i q • L i = q := by
  induction n generalizing q with
  | zero =>
    have hz := mem_degreeLT.mp hq
    rw [Nat.cast_zero] at hz
    simp [degree_eq_bot.mp (Nat.WithBot.lt_zero_iff.mp hz)]
  | succ n ih =>
    let r := q - coefficient n q • L n
    have hq' : q ∈ degreeLE ℝ n := by rwa [← degreeLT_succ_eq_degreeLE]
    have hr := ih (q := r) (crop_low n hq')
    have hc (i : ℕ) (hi : i ∈ range n) : coefficient i q = coefficient i r := by
      simp [r, coefficient, map_sub, map_smul, smul_eq_mul, L_gram, (mem_range.mp hi).ne]
    rw [sum_range_succ, sum_congr rfl (fun i hi => congrArg (· • L i) (hc i hi)), hr]
    exact sub_add_cancel _ _

/-- Endpoint-vanishing scalar mode of tangential order at least two. -/
def J (p : ℕ) : ℝ[X] := L p - L (p-2)

private theorem J_primitive (n : ℕ) : J (n+2) =
    (-(2 * (2 * ((n+1 : ℕ) : ℝ) + 1)) * (-1 : ℝ)^n) •
      DegreeEdgeTraceRepair.primitive (n+1) := by
  rw [DegreeEdgeTraceRepair.primitive_adjacent, smul_smul]
  have h : -(2 * (2 * ((n+1 : ℕ) : ℝ) + 1)) * (-1 : ℝ)^n *
      (1 / (2 * (2 * ((n+1 : ℕ) : ℝ) + 1))) = -(-1 : ℝ)^n := by
    field_simp
  rw [h, J, Nat.add_sub_cancel, L, L, pow_add]
  norm_num
  rw [smul_sub, neg_sub]

theorem J_endpoints (n : ℕ) : (J (n+2)).eval 0 = 0 ∧ (J (n+2)).eval 1 = 0 := by
  obtain ⟨h₀, h₁⟩ := DegreeEdgeTraceRepair.primitive_endpoints (n := n+1) (by omega)
  simp [J_primitive, eval_smul, h₀, h₁]

theorem J_derivative (n : ℕ) : (J (n+2)).derivative =
    (2 * (2 * ((n+1 : ℕ) : ℝ) + 1)) • L (n+1) := by
  rw [J_primitive, derivative_smul, DegreeEdgeTraceRepair.primitive_derivative, L, smul_smul, pow_succ]
  congr 1
  ring

private theorem expand_eval (n : ℕ) {q : ℝ[X]} (hq : q ∈ degreeLT ℝ n) (x : ℝ) :
    ∑ i : Fin n, coefficient i q * RangeCertificate.mode i x = q.eval x := by
  rw [Fin.sum_univ_eq_sum_range (fun i => coefficient i q * RangeCertificate.mode i x)]
  simpa only [eval_finsetSum, eval_smul, smul_eq_mul, eval_L] using
    congrArg (Polynomial.eval x) (expand n hq)

private theorem derivative_low {k : ℕ} {q : ℝ[X]} (hq : q ∈ degreeLE ℝ (k+1)) :
    q.derivative ∈ degreeLT ℝ (k+1) := by
  rw [degreeLT_succ_eq_degreeLE, mem_degreeLE, ← natDegree_le_iff_degree_le]
  have h : q.natDegree ≤ k+1 := natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp hq)
  exact (natDegree_derivative_le _).trans (by omega)

private def atCell (a h : ℝ) (q : ℝ[X]) (x : ℝ) := q.eval ((x-a)/h)

private theorem atCell_smooth (a h : ℝ) (q : ℝ[X]) : ContDiff ℝ 1 (atCell a h q) := by
  have hs : ContDiff ℝ 1 (fun x => q.eval x) := by
    refine contDiff_one_iff_deriv.mpr ⟨q.differentiable, ?_⟩
    convert q.derivative.continuous using 1
    ext x
    exact (q.hasDerivAt x).deriv
  exact hs.comp ((contDiff_id.sub contDiff_const).div_const _)

private theorem atCell_deriv (a h : ℝ) (q : ℝ[X]) (x : ℝ) :
    deriv (atCell a h q) x = q.derivative.eval ((x-a)/h) * (1/h) := by
  change deriv (fun y => q.eval ((y-a)/h)) x = _
  simpa only [Function.comp_def, smul_eq_mul, mul_comm] using
    ((q.hasDerivAt _).scomp x (((hasDerivAt_id' x).sub_const a).div_const h)).deriv

/-- A separable scalar in the increasing physical coordinates of one packet cell. -/
def tensorStream (c : Fin 5) (f g : ℝ[X]) : Reflection.Stream :=
  let K := square (packetCellToSweep c)
  ⟨PhysicalRT0.tensor (atCell K.left K.side f) (atCell K.bottom K.side g),
    PhysicalRT0.tensor_smooth (atCell_smooth ..) (atCell_smooth ..)⟩

/-- The physical stream curl differentiates in the increasing cell coordinates and divides
each derivative by the cell side. -/
theorem rot_tensorStream (c : Fin 5) (f g : ℝ[X]) (z : ℂ) :
    let K := square (packetCellToSweep c)
    let s := (z.re-K.left)/K.side
    let t := (z.im-K.bottom)/K.side
    Reflection.rot (tensorStream c f g) z =
      ⟨(f.eval s * g.derivative.eval t)/K.side, -(f.derivative.eval s * g.eval t)/K.side⟩ := by
  dsimp only
  let K := square (packetCellToSweep c)
  let ψ := PhysicalRT0.tensor (atCell K.left K.side f) (atCell K.bottom K.side g)
  change (⟨(FrozenTrace.gradient ψ z).im, -(FrozenTrace.gradient ψ z).re⟩ : ℂ) = _
  rw [PhysicalRT0.tensor_gradient (atCell_smooth ..) (atCell_smooth ..)]
  apply Complex.ext <;> simp only [atCell, atCell_deriv] <;> ring

private def onCell (c : Fin 5) (f g : ℝ[X]) : Reflection.State :=
  Pi.single (packetCellToSweep c) (tensorStream c f g)

/-- The actual broken L² curl of the scalar tensor, extended by zero on the other cells. -/
def rotTensor (c : Fin 5) (f g : ℝ[X]) : PatchField :=
  Reflection.field (onCell c f g)

private theorem field_onCell (c : Fin 5) (f g : ℝ[X]) :
    Reflection.field (onCell c f g) = rotTensor c f g := rfl

/-- The measured tensor curl agrees almost everywhere with the supported pointwise curl. -/
theorem rotTensor_ae (c : Fin 5) (f g : ℝ[X]) (d : Cell) :
    (rotTensor c f g d : ℂ → ℂ) =ᵐ[volume.restrict (square d).cell]
      fun z => if d = packetCellToSweep c then Reflection.rot (tensorStream c f g) z else 0 := by
  by_cases hd : d = packetCellToSweep c
  · subst d
    simp only [rotTensor, onCell, Reflection.field_apply, Pi.single_eq_same]
    unfold Reflection.fieldCell
    apply MemLp.coeFn_toLp
    have hc := Reflection.rot_continuous (tensorStream c f g)
    exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
      ((square (packetCellToSweep c)).integrable_cell (hc.norm.pow 2).continuousOn)
  · simp only [rotTensor, onCell, Reflection.field_apply, Pi.single_eq_of_ne hd, map_zero, hd, if_false]
    exact Lp.coeFn_zero ℂ 2 (volume.restrict (square d).cell)

private theorem evaluate_ae {k : ℕ} (x : Slot k → ℝ) (c : Cell) :
    (evaluate k x c : ℂ → ℂ) =ᵐ[volume.restrict (square c).cell]
      fun z => ∑ j, x j • (if c = j.1 then cellMode c j.2 z else 0) := by
  have he : evaluate k x c = ∑ j, x j • basisField j c := by
    change (PiLp.projₗ (𝕜 := ℝ) 2 Reflection.V c) (evaluate k x) = _
    simp [evaluate, Fintype.linearCombination_apply]
  have hb (j : Slot k) : (basisField j c : ℂ → ℂ) =ᵐ[volume.restrict (square c).cell]
      fun z => if c = j.1 then cellMode c j.2 z else 0 := by
    by_cases hc : c = j.1
    · subst c
      simpa using basisField_on_cell j
    · simp only [hc, if_false, basisField_off_cell j hc]
      exact Lp.coeFn_zero ℂ 2 (volume.restrict (square c).cell)
  have hs (j : Slot k) : ((x j • basisField j c : Reflection.V c) : ℂ → ℂ) =ᵐ[
      volume.restrict (square c).cell] fun z => x j •
        (if c = j.1 then cellMode c j.2 z else 0) := by
    filter_upwards [Lp.coeFn_smul (x j) (basisField j c), hb j] with z h hz
    simp only [Pi.smul_apply, h, hz]
  rw [he]
  filter_upwards [Lp.coeFn_fun_finsetSum univ (fun j => x j • basisField j c),
    ae_all_iff.mpr hs] with z h hz
  rw [h]
  exact sum_congr rfl (fun j _ => hz j)

private def rotCoeffs (k : ℕ) (c : Fin 5) (f g : ℝ[X]) (j : Slot k) : ℝ :=
  if j.1 = packetCellToSweep c then
    match j.2 with
    | .inl (i,l) => (coefficient i f * coefficient l g.derivative)/(square j.1).side
    | .inr (i,l) => -(coefficient i f.derivative * coefficient l g)/(square j.1).side
  else 0

private theorem tensor_sum {m l : ℕ} {f g : ℝ[X]} (hf : f ∈ degreeLT ℝ m)
    (hg : g ∈ degreeLT ℝ l) (x y h α : ℝ) :
    (∑ i : Fin m, ∑ j : Fin l, (α * (coefficient i f * coefficient j g)/h) *
      (RangeCertificate.mode i x * RangeCertificate.mode j y)) = α * (f.eval x * g.eval y)/h := by
  rw [← expand_eval m hf x, ← expand_eval l hg y, sum_mul_sum, mul_sum, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, sum_div]
  exact sum_congr rfl fun j _ => by ring

/-- A tensor stream of degree at most k+1 in each variable has its physical curl in
the compact measured polynomial range of order k, with one inverse side factor. -/
theorem rotTensor_eq_evaluate {k : ℕ} (c : Fin 5) {f g : ℝ[X]}
    (hf : f ∈ degreeLE ℝ (k+1)) (hg : g ∈ degreeLE ℝ (k+1)) :
    rotTensor c f g = evaluate k (rotCoeffs k c f g) := by
  apply PiLp.ext
  intro d
  apply Lp.ext
  filter_upwards [rotTensor_ae c f g d, evaluate_ae (rotCoeffs k c f g) d] with z h₁ h₂
  rw [h₁, h₂, Fintype.sum_prod_type, sum_eq_single (packetCellToSweep c)]
  · by_cases hd : d = packetCellToSweep c
    · subst d
      rw [if_pos rfl, rot_tensorStream, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hfl : f ∈ degreeLT ℝ (k+2) := by rwa [degreeLT_succ_eq_degreeLE]
      have hgl : g ∈ degreeLT ℝ (k+2) := by rwa [degreeLT_succ_eq_degreeLE]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.re_sum, Complex.smul_re, smul_eq_mul,
          rotCoeffs, if_true, cellMode, degrees, componentAxis, Complex.one_re, Complex.I_re,
          mul_one, mul_zero, sum_const_zero, add_zero]
        simpa only [one_mul] using (tensor_sum hfl (derivative_low hg) _ _ _ 1).symm
      · simp only [Complex.add_im, Complex.im_sum, Complex.smul_im, smul_eq_mul,
          rotCoeffs, if_true, cellMode, degrees, componentAxis, Complex.one_im, Complex.I_im,
          mul_one, mul_zero, sum_const_zero, zero_add]
        simpa only [neg_one_mul] using (tensor_sum (derivative_low hf) hgl _ _ _ (-1)).symm
    · simp [hd]
  · intro j _ hj
    simp [rotCoeffs, hj]
  · simp

/-- Physical side length in packet order. -/
def side (c : Fin 5) : ℝ := (square (packetCellToSweep c)).side

private theorem side_table (c : Fin 5) : side c = if c = 0 then 1 else 1/2 := by
  fin_cases c <;> rfl

private theorem slotMass_square {k : ℕ} (s : Slot k) :
    (slotMass s : ℝ) = (square s.1).side ^ 2 /
      ((2 * ((degrees s.2).1 : ℝ) + 1) * (2 * ((degrees s.2).2 : ℝ) + 1)) := by
  rcases s with ⟨c,j⟩
  have harea : (square c).side ^ 2 = if c = 0 then 1 else 1/4 := by
    fin_cases c <;> norm_num [square]
  rw [harea]
  simp only [slotMass, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat, Rat.cast_natCast,
    Rat.cast_one, apply_ite (Rat.cast : ℚ → ℝ)]

private theorem basis_pair {k : ℕ} (c : Fin 5) {f g : ℝ[X]}
    (hf : f ∈ degreeLE ℝ (k+1)) (hg : g ∈ degreeLE ℝ (k+1)) (s : Slot k) :
    inner ℝ (basisField s) (rotTensor c f g) =
      if s.1 = packetCellToSweep c then side c *
        (match s.2 with
        | .inl (i,j) => coarsePair (L i) f * coarsePair (L j) g.derivative
        | .inr (i,j) => -(coarsePair (L i) f.derivative * coarsePair (L j) g))
      else 0 := by
  rw [rotTensor_eq_evaluate c hf hg, coordinate_inner, slotMass_square]
  obtain ⟨d, ⟨i,j⟩ | ⟨i,j⟩⟩ := s <;> by_cases hd : d = packetCellToSweep c
  all_goals
    first
    | subst d
      simp only [rotCoeffs, if_true, side, degrees, coefficient]
      field_simp [(square (packetCellToSweep c)).side_pos.ne']
    | simp [rotCoeffs, hd]

private theorem field_sum {k : ℕ} (x : Coeff k) :
    field k x = ∑ i, x i • basisField (slot k i) := by
  change evaluate k (insert k x) = _
  rw [evaluate, Fintype.linearCombination_apply]
  let f (s : Slot k) := insert k x s • basisField s
  change ∑ s, f s = _
  calc
    _ = ∑ s ∈ univ.image (slot k), f s := by
      apply (sum_subset (subset_univ _) ?_).symm
      intro s _ hs
      have hz : ¬ ∃ i, slot k i = s := by simpa using hs
      simp [f, insert_off x hz]
    _ = _ := by
      rw [sum_image (fun i _ j _ he => slot_injective k he)]
      simp [f]

/-- Unit-interval moment of a terminal strip with k+1 coefficients. -/
def stripPair (k : ℕ) (a : ℕ → ℝ) (q : ℝ[X]) : ℝ :=
  ∑ j ∈ range (k+1), a j * coarsePair (L j) q

/-- Actual physical tensor pairing against the four terminal strips. The area of the
cell and the inverse side from differentiation leave one factor of its side length. -/
theorem tensor_pair (k : ℕ) (u : Patch) (c : Fin 5) {f g : ℝ[X]}
    (hf : f ∈ degreeLE ℝ (k+1)) (hg : g ∈ degreeLE ℝ (k+1)) :
    inner ℝ (field k (cap k u)) (rotTensor c f g) =
      side c * (coarsePair (L (k+1)) f * stripPair k (u.a c) g.derivative +
        stripPair k (u.b c) f * coarsePair (L k) g.derivative -
        stripPair k (u.c c) f.derivative * coarsePair (L (k+1)) g -
        coarsePair (L k) f.derivative * stripPair k (u.d c) g) := by
  simp only [field_sum, sum_inner, real_inner_smul_left, Index, Fintype.sum_prod_type,
    basis_pair c hf hg]
  rw [sum_eq_single c]
  · simp only [slot, Fin.sum_univ_four, if_true, cap, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.val_last, Fin.val_castSucc, stripPair, ← Fin.sum_univ_eq_sum_range, mul_sub, mul_add,
      sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  · intro d _ hd
    simp [slot, hd]
  · simp

theorem J_degree (p : ℕ) : J p ∈ degreeLE ℝ p := by
  have h (j : ℕ) (hj : j ≤ p) : L j ∈ degreeLE ℝ p :=
    mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp (by rwa [L_degree]))
  exact (degreeLE ℝ p).sub_mem (h p le_rfl) (h (p-2) (Nat.sub_le ..))

theorem coefficient_J (n : ℕ) : coefficient (n+2) (J (n+2)) = 1 := by
  rw [J, Nat.add_sub_cancel]
  simp only [coefficient, map_sub, L_gram, if_true, if_neg (show n+2 ≠ n by omega), sub_zero]
  field_simp

private theorem coefficient_low (p : ℕ) {q : ℝ[X]} (hq : q ∈ degreeLT ℝ p) :
    coefficient p q = 0 := by simp [coefficient, L_orthogonal p hq]

private theorem top_pair (p : ℕ) (q : ℝ[X]) :
    coarsePair (L p) q = coefficient p q / (2 * (p : ℝ)+1) := by
  rw [coefficient, mul_comm, mul_div_cancel_right₀ _ (by positivity)]

private theorem top_derivative_pair (n : ℕ) {q : ℝ[X]} (hq : q ∈ degreeLE ℝ (n+2)) :
    coarsePair (L (n+1)) q.derivative = 2 * coefficient (n+2) q := by
  let a := coefficient (n+2) q
  let r := q - a • J (n+2)
  have hr : r ∈ degreeLT ℝ (n+2) := by
    have he : r = (q - a • L (n+2)) + a • L n := by
      dsimp only [r, J]
      rw [Nat.add_sub_cancel]
      module
    rw [he]
    exact (degreeLT ℝ (n+2)).add_mem (crop_low _ hq)
      ((degreeLT ℝ (n+2)).smul_mem _ (L_low (by omega)))
  have hrd : r ∈ degreeLE ℝ (n+1) := by
    change r ∈ degreeLT ℝ ((n+1)+1) at hr
    rw [degreeLT_succ_eq_degreeLE] at hr
    simpa using hr
  have hz := L_orthogonal (n+1) (derivative_low hrd)
  simp only [r, J_derivative, map_sub, map_smul, smul_eq_mul,
    L_gram, if_true] at hz
  have he : 2 * (2 * ((n+1 : ℕ) : ℝ) + 1) * (1 / (2 * ((n+1 : ℕ) : ℝ) + 1)) = 2 := by
    field_simp
  rw [he] at hz
  exact (sub_eq_zero.mp hz).trans (mul_comm a 2)

private theorem L₀ : L 0 = 1 := by
  simp [L, DegreeEdgeTraceRepair.mode, PhysicalRTk.legendre, shiftedLegendre]

private theorem L₁ : L 1 = C 2 * X - 1 := by
  norm_num [L, DegreeEdgeTraceRepair.mode, PhysicalRTk.legendre, shiftedLegendre,
    sum_range_succ, smul_eq_C_mul, ← C_neg, ← C_mul, C_ofNat]
  ring

/-- The two unit affine edge profiles use slopes +1 and -1. -/
def ramp (ε : ℝ) : ℝ[X] := (1/2 : ℝ) • L 0 + (ε/2) • L 1

private theorem ramp_eq (ε : ℝ) : ramp ε = C ((1-ε)/2) + C ε * X := by
  rw [ramp, L₀, L₁, smul_eq_C_mul, smul_eq_C_mul]
  rw [mul_one, mul_sub, ← mul_assoc, ← C_mul, show ε/2*2=ε by ring, mul_one]
  calc
    _ = (C (1/2 : ℝ) - C (ε/2)) + C ε * X := by ring
    _ = _ := by rw [← C_sub, show (1/2 : ℝ)-ε/2 = (1-ε)/2 by ring]

theorem ramp_pos : ramp 1 = X := by simp [ramp_eq]

theorem ramp_neg : ramp (-1) = 1-X := by
  norm_num [ramp_eq]
  ring

private theorem ramp_derivative (ε : ℝ) : (ramp ε).derivative = ε • L 0 := by
  simp [ramp_eq, L₀, smul_eq_C_mul]

private theorem ramp_low (ε : ℝ) (n : ℕ) : ramp ε ∈ degreeLT ℝ (n+2) :=
  (degreeLT ℝ (n+2)).add_mem ((degreeLT ℝ (n+2)).smul_mem _ (L_low (by omega)))
    ((degreeLT ℝ (n+2)).smul_mem _ (L_low (by omega)))

private theorem ramp_degree (ε : ℝ) (n : ℕ) : ramp ε ∈ degreeLE ℝ (n+2) :=
  mem_degreeLE.mpr (mem_degreeLT.mp (ramp_low ε n)).le

private theorem stripPair_L (k : ℕ) (a : ℕ → ℝ) {i : ℕ} (hi : i < k+1) :
    stripPair k a (L i) = a i / (2 * (i : ℝ) + 1) := by
  simp only [stripPair, L_gram, mul_ite, mul_zero, sum_ite_eq', mem_range, hi, if_true]
  ring

private theorem stripPair_ramp (n : ℕ) (a : ℕ → ℝ) (ε : ℝ) :
    stripPair (n+1) a (ramp ε) = a 0 / 2 + ε * a 1 / 6 := by
  simp only [stripPair, ramp, map_add, map_smul, smul_eq_mul, mul_add, sum_add_distrib]
  simp only [mul_left_comm _ (1/2 : ℝ), mul_left_comm _ (ε/2), ← mul_sum]
  change (1/2 : ℝ) * stripPair (n+1) a (L 0) + (ε/2) * stripPair (n+1) a (L 1) = _
  rw [stripPair_L _ _ (by omega), stripPair_L _ _ (by omega)]
  norm_num
  ring

private theorem stripPair_ramp_derivative (n : ℕ) (a : ℕ → ℝ) (ε : ℝ) :
    stripPair (n+1) a (ramp ε).derivative = ε * a 0 := by
  simp only [stripPair, ramp_derivative, map_smul, smul_eq_mul, mul_left_comm _ ε, ← mul_sum]
  change ε * stripPair (n+1) a (L 0) = _
  rw [stripPair_L _ _ (by omega)]
  norm_num

/-- Vertical edge pairing with the affine normal profile of slope ε. -/
theorem vertical_pair (n : ℕ) (u : Patch) (c : Fin 5) (ε : ℝ) {q : ℝ[X]}
    (hq : q ∈ degreeLE ℝ (n+2)) :
    inner ℝ (field (n+1) (cap (n+1) u)) (rotTensor c (ramp ε) q) =
      side c * coefficient (n+2) q *
        ((u.trace (n+2) (by omega)) c 0 + ε/3 * (u.trace (n+2) (by omega)) c 2) := by
  rw [tensor_pair (n+1) u c (ramp_degree ε n) hq,
    L_orthogonal _ (ramp_low ε n), stripPair_ramp, top_derivative_pair n hq,
    stripPair_ramp_derivative, top_pair (n+2) q]
  simp [Patch.trace, ramp_derivative, map_smul, L_gram]
  ring

/-- Horizontal edge pairing with the opposite sign from the physical rotation. -/
theorem horizontal_pair (n : ℕ) (u : Patch) (c : Fin 5) (ε : ℝ) {q : ℝ[X]}
    (hq : q ∈ degreeLE ℝ (n+2)) :
    inner ℝ (field (n+1) (cap (n+1) u)) (rotTensor c q (ramp ε)) =
      side c * coefficient (n+2) q *
        (-(u.trace (n+2) (by omega)) c 1 - ε/3 * (u.trace (n+2) (by omega)) c 3) := by
  rw [tensor_pair (n+1) u c hq (ramp_degree ε n),
    L_orthogonal _ (ramp_low ε n), stripPair_ramp, top_derivative_pair n hq,
    stripPair_ramp_derivative, top_pair (n+2) q]
  simp [Patch.trace, ramp_derivative, map_smul, L_gram]
  ring

/-- The two fine traces use the actual affine restrictions of the same polynomial. -/
theorem restrict_values (q : ℝ[X]) (t : ℝ) :
    ((DegreeEdgeTraceRepair.restrict q).1).eval t = q.eval (t/2) ∧
    ((DegreeEdgeTraceRepair.restrict q).2).eval t = q.eval ((1+t)/2) := by
  change (lowerHalf q).eval t = _ ∧ (upperHalf q).eval t = _
  simp only [lowerHalf, upperHalf, eval_comp, eval_mul, eval_C, eval_X, eval_add, eval_one]
  constructor <;> congr 1 <;> ring

private theorem coefficient_restrict (p : ℕ) {q : ℝ[X]} (hq : q ∈ degreeLE ℝ p) :
    coefficient p (DegreeEdgeTraceRepair.restrict q).1 = (1/2 : ℝ)^p * coefficient p q ∧
    coefficient p (DegreeEdgeTraceRepair.restrict q).2 = (1/2 : ℝ)^p * coefficient p q := by
  obtain ⟨hl, hu⟩ := DegreeEdgeTraceRepair.restrict_mem_degree hq
  obtain ⟨h₁, h₂⟩ := DegreeEdgeTraceRepair.restrict_top p hq
  simp only [coefficient_eq p hl, coefficient_eq p hu, coefficient_eq p hq, h₁, h₂,
    DegreeEdgeTraceRepair.scale]
  constructor <;> ring

/-- Scalar lifts follow trace row order, from hanging through the two vertical and two horizontal edges.
The hanging lift has a single coarse profile and two affine restrictions. -/
def edgeState (q : ℝ[X]) : Fin 5 → Reflection.State :=
  ![onCell 0 (ramp 1) q + onCell 1 (ramp (-1)) (DegreeEdgeTraceRepair.restrict q).1 +
      onCell 3 (ramp (-1)) (DegreeEdgeTraceRepair.restrict q).2,
    onCell 1 (ramp 1) q + onCell 2 (ramp (-1)) q,
    onCell 3 (ramp 1) q + onCell 4 (ramp (-1)) q,
    onCell 1 q (ramp 1) + onCell 3 q (ramp (-1)),
    onCell 2 q (ramp 1) + onCell 4 q (ramp (-1))]

/-- Measured broken curl of a scalar edge lift. -/
def edge (q : ℝ[X]) (r : Fin 5) : PatchField := Reflection.field (edgeState q r)

private theorem traceLoads_values (ρ : ℝ) (t : LocalQuotients ℝ) :
    traceLoads ρ t = ![t 0 0 + (1/3 : ℝ) * t 0 2 +
        (ρ/2) * (t 1 0 - (1/3 : ℝ) * t 1 2 + t 3 0 - (1/3 : ℝ) * t 3 2),
      t 1 0 + (1/3 : ℝ) * t 1 2 + t 2 0 - (1/3 : ℝ) * t 2 2,
      t 3 0 + (1/3 : ℝ) * t 3 2 + t 4 0 - (1/3 : ℝ) * t 4 2,
      -t 1 1 - (1/3 : ℝ) * t 1 3 - t 3 1 + (1/3 : ℝ) * t 3 3,
      -t 2 1 - (1/3 : ℝ) * t 2 3 - t 4 1 + (1/3 : ℝ) * t 4 3] := by
  funext r
  fin_cases r <;> rfl

/-- All five physical edge pairings depend only on the top tangential coefficient.
The four ordinary rows carry the fine-cell length, while the hanging row retains
the separate fine-side factors inside the normalization. -/
theorem edge_pair_coefficient (n : ℕ) (u : Patch) (r : Fin 5) {q : ℝ[X]}
    (hq : q ∈ degreeLE ℝ (n+2)) :
    inner ℝ (field (n+1) (cap (n+1) u)) (edge q r) =
      (if r = 0 then 1 else 1/2) * coefficient (n+2) q *
        traceLoads ((1/2 : ℝ)^(n+2)) (PhysicalTerminal.trace n (field (n+1) (cap (n+1) u))) r := by
  rw [PhysicalTerminal.trace_field_cap, traceLoads_values]
  obtain ⟨hl, hu⟩ := DegreeEdgeTraceRepair.restrict_mem_degree (n := n+2) hq
  obtain ⟨h₁, h₂⟩ := coefficient_restrict (n+2) hq
  generalize (1/2 : ℝ)^(n+2) = ρ at h₁ h₂ ⊢
  fin_cases r
  · simp [edge, edgeState, map_add, field_onCell, inner_add_right]
    rw [vertical_pair n u 0 1 hq, vertical_pair n u 1 (-1) hl, vertical_pair n u 3 (-1) hu, h₁, h₂]
    norm_num [side_table, Fin.ext_iff]
    ring
  all_goals
    simp [edge, edgeState, map_add, field_onCell, inner_add_right, vertical_pair,
      horizontal_pair, hq, side_table]
    ring

/-- The top native edge tests give the reported normalized rows in the actual L² metric. -/
theorem edge_pair (n : ℕ) (x : Coeff (n+1)) (r : Fin 5) :
    inner ℝ (field (n+1) x) (edge (J (n+2)) r) =
      (if r = 0 then 1 else 1/2) *
        traceLoads ((1/2 : ℝ)^(n+2)) (PhysicalTerminal.trace n (field (n+1) x)) r := by
  simpa only [cap_raw, coefficient_J, mul_one] using
    edge_pair_coefficient n (raw x) r (J_degree (n+2))

theorem edge_pair_of_low (n : ℕ) (x : Coeff (n+1)) (r : Fin 5) {q : ℝ[X]}
    (hq : q ∈ degreeLT ℝ (n+2)) : inner ℝ (field (n+1) x) (edge q r) = 0 := by
  simpa only [cap_raw, coefficient_low _ hq, mul_zero, zero_mul] using
    edge_pair_coefficient n (raw x) r (mem_degreeLE.mpr (mem_degreeLT.mp hq).le)

/-- Bilinear tent at the common fine-cell vertex. -/
def vertexState : Reflection.State :=
  onCell 1 (ramp 1) (ramp 1) + onCell 2 (ramp (-1)) (ramp 1) +
    onCell 3 (ramp 1) (ramp (-1)) + onCell 4 (ramp (-1)) (ramp (-1))

def vertex : PatchField := Reflection.field vertexState

theorem vertex_pair (n : ℕ) (x : Coeff (n+1)) : inner ℝ (field (n+1) x) vertex = 0 := by
  have hx (c : Fin 5) (ε δ : ℝ) :
      inner ℝ (field (n+1) x) (rotTensor c (ramp ε) (ramp δ)) = 0 := by
    simpa only [cap_raw, coefficient_low _ (ramp_low δ n), mul_zero, zero_mul] using
      vertical_pair n (raw x) c ε (ramp_degree δ n)
  simp [vertex, vertexState, map_add, field_onCell, inner_add_right, hx]

/-- Orthogonality to the five top physical edge tests is exactly the stated trace kernel. -/
theorem trace_zero_iff (n : ℕ) (x : Coeff (n+1)) :
    traceLoads ((1/2 : ℝ)^(n+2)) (PhysicalTerminal.trace n (field (n+1) x)) = 0 ↔
      ∀ r, inner ℝ (field (n+1) x) (edge (J (n+2)) r) = 0 := by
  constructor
  · intro h r
    rw [edge_pair, h, Pi.zero_apply, mul_zero]
  · intro h
    funext r
    have hr := h r
    rw [edge_pair] at hr
    exact (mul_eq_zero.mp hr).resolve_left (by split <;> norm_num)

private def referenceValue (d : Cell) (s t : ℝ) : Reflection.State →ₗ[ℝ] ℝ where
  toFun u :=
    let K := square d
    (u d).val ⟨K.left + K.side*s, K.bottom + K.side*t⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem referenceValue_onCell (d : Cell) (s t : ℝ) (c : Fin 5) (f g : ℝ[X]) :
    referenceValue d s t (onCell c f g) =
      if d = packetCellToSweep c then f.eval s * g.eval t else 0 := by
  by_cases hd : d = packetCellToSweep c
  · subst d
    have hn := (square (packetCellToSweep c)).side_pos.ne'
    simp [referenceValue, onCell, tensorStream, atCell, PhysicalRT0.tensor, mul_div_cancel_left₀ _ hn]
  · simp [referenceValue, onCell, hd]

private theorem reference_edges (t : ℝ) (u : Reflection.State) :
    (fun r => Reflection.edges t r u) =
      ![referenceValue 0 0 t u, referenceValue 0 t 0 u, referenceValue 0 t 1 u,
        referenceValue 1 t 0 u, referenceValue 2 t 0 u, referenceValue 2 1 t u,
        referenceValue 3 1 t u, referenceValue 3 t 1 u, referenceValue 4 t 1 u,
        referenceValue 0 1 (t/2) u-referenceValue 1 0 t u,
        referenceValue 0 1 ((1+t)/2) u-referenceValue 4 0 t u,
        referenceValue 1 1 t u-referenceValue 2 0 t u,
        referenceValue 2 t 1 u-referenceValue 3 t 0 u,
        referenceValue 3 0 t u-referenceValue 4 1 t u,
        referenceValue 1 t 1 u-referenceValue 4 t 0 u] := by
  have ht : (1+t)/2 = 1/2+t/2 := by ring
  have hc : square (0 : Cell) = ⟨0,0,1,by norm_num⟩ := rfl
  have hl : square (1 : Cell) = ⟨1,0,1/2,by norm_num⟩ := rfl
  have hr : square (2 : Cell) = ⟨3/2,0,1/2,by norm_num⟩ := rfl
  have hu : square (3 : Cell) = ⟨3/2,1/2,1/2,by norm_num⟩ := rfl
  have hv : square (4 : Cell) = ⟨1,1/2,1/2,by norm_num⟩ := rfl
  funext r
  fin_cases r <;>
    norm_num [Reflection.edges, referenceValue, hc, hl, hr, hu, hv, ht, div_eq_mul_inv, mul_comm] <;> rfl

private theorem sweep_cells :
    packetCellToSweep 0 = 0 ∧ packetCellToSweep 1 = 1 ∧ packetCellToSweep 2 = 2 ∧
      packetCellToSweep 3 = 4 ∧ packetCellToSweep 4 = 3 := by decide

set_option maxHeartbeats 750000 in
/-- Endpoint-zero tangential data give glued streams, including the common midpoint
continuation of the coarse trace. -/
theorem edgeState_glued {q : ℝ[X]} (h₀ : q.eval 0 = 0) (h₁ : q.eval 1 = 0)
    (r : Fin 5) : edgeState q r ∈ Reflection.Glued := by
  intro t _ j
  change (fun j => Reflection.edges t j (edgeState q r)) j = _
  rw [reference_edges]
  obtain ⟨hc, hl, hr, hu, hv⟩ := sweep_cells
  fin_cases r <;> fin_cases j <;>
    norm_num [edgeState, referenceValue_onCell, hc, hl, hr, hu, hv, Fin.ext_iff, ramp_pos, ramp_neg,
      fun t => (restrict_values q t).1, fun t => (restrict_values q t).2, h₀, h₁]

set_option maxHeartbeats 300000 in
theorem vertexState_glued : vertexState ∈ Reflection.Glued := by
  intro t _ j
  change (fun j => Reflection.edges t j vertexState) j = _
  rw [reference_edges]
  obtain ⟨_, hl, hr, hu, hv⟩ := sweep_cells
  fin_cases j <;> norm_num [vertexState, referenceValue_onCell, hl, hr, hu, hv, Fin.ext_iff,
    ramp_pos, ramp_neg]

private theorem curl_mem_weakKernel {u : Reflection.State} (hu : u ∈ Reflection.Glued) :
    Reflection.field u ∈ RT0Weak.weakKernel :=
  WeakSpace.gluedCurlClosure_le_weakKernel
    ((Reflection.Glued.map Reflection.field).le_topologicalClosure ⟨u,hu,rfl⟩)

private theorem rotTensor_range (n : ℕ) (c : Fin 5) {f g : ℝ[X]}
    (hf : f ∈ degreeLE ℝ (n+2)) (hg : g ∈ degreeLE ℝ (n+2)) :
    rotTensor c f g ∈ (evaluate (n+1)).range :=
  ⟨_, (rotTensor_eq_evaluate c hf hg).symm⟩

/-- Each endpoint-zero scalar edge lift supplies an actual test in the measured native space. -/
theorem edge_native (n : ℕ) (r : Fin 5) {q : ℝ[X]} (hq : q ∈ degreeLE ℝ (n+2))
    (h₀ : q.eval 0 = 0) (h₁ : q.eval 1 = 0) : edge q r ∈ nativeSpace (n+1) := by
  refine ⟨?_, curl_mem_weakKernel (edgeState_glued h₀ h₁ r)⟩
  obtain ⟨hl,hu⟩ := DegreeEdgeTraceRepair.restrict_mem_degree (n := n+2) hq
  let S := (evaluate (n+1)).range
  have hv (c : Fin 5) (ε : ℝ) {v : ℝ[X]} (h : v ∈ degreeLE ℝ (n+2)) :
      rotTensor c (ramp ε) v ∈ S := rotTensor_range n c (ramp_degree ε n) h
  have hh (c : Fin 5) (ε : ℝ) : rotTensor c q (ramp ε) ∈ S :=
    rotTensor_range n c hq (ramp_degree ε n)
  fin_cases r <;> simp [edge, edgeState, map_add, field_onCell]
  · exact S.add_mem (S.add_mem (hv 0 1 hq) (hv 1 (-1) hl)) (hv 3 (-1) hu)
  · exact S.add_mem (hv 1 1 hq) (hv 2 (-1) hq)
  · exact S.add_mem (hv 3 1 hq) (hv 4 (-1) hq)
  · exact S.add_mem (hh 1 1) (hh 3 (-1))
  · exact S.add_mem (hh 2 1) (hh 4 (-1))

theorem vertex_native (n : ℕ) : vertex ∈ nativeSpace (n+1) := by
  refine ⟨?_, curl_mem_weakKernel vertexState_glued⟩
  let S := (evaluate (n+1)).range
  have hv (c : Fin 5) (ε δ : ℝ) : rotTensor c (ramp ε) (ramp δ) ∈ S :=
    rotTensor_range n c (ramp_degree ε n) (ramp_degree δ n)
  simp [vertex, vertexState, map_add, field_onCell]
  exact S.add_mem (S.add_mem (S.add_mem (hv 1 1 1) (hv 2 (-1) 1)) (hv 3 1 (-1))) (hv 4 (-1) (-1))

private theorem onCell_glued (c : Fin 5) {f g : ℝ[X]}
    (hf₀ : f.eval 0 = 0) (hf₁ : f.eval 1 = 0) (hg₀ : g.eval 0 = 0) (hg₁ : g.eval 1 = 0) :
    onCell c f g ∈ Reflection.Glued := by
  intro t _ j
  change (fun j => Reflection.edges t j (onCell c f g)) j = _
  rw [reference_edges]
  fin_cases j <;> norm_num [referenceValue_onCell, hf₀, hf₁, hg₀, hg₁]

/-- A cell tensor of endpoint-zero polynomials has a measured curl in the native space. -/
theorem rotTensor_native (n : ℕ) (c : Fin 5) {f g : ℝ[X]}
    (hf : f ∈ degreeLE ℝ (n+2)) (hg : g ∈ degreeLE ℝ (n+2))
    (hf₀ : f.eval 0 = 0) (hf₁ : f.eval 1 = 0) (hg₀ : g.eval 0 = 0) (hg₁ : g.eval 1 = 0) :
    rotTensor c f g ∈ nativeSpace (n+1) :=
  ⟨rotTensor_range n c hf hg, curl_mem_weakKernel (onCell_glued c hf₀ hf₁ hg₀ hg₁)⟩

theorem trace_zero_of_native_orthogonal (n : ℕ) (x : Coeff (n+1))
    (h : field (n+1) x ∈ (nativeSpace (n+1))ᗮ) :
    traceLoads ((1/2 : ℝ)^(n+2)) (PhysicalTerminal.trace n (field (n+1) x)) = 0 := by
  apply (trace_zero_iff n x).2
  intro r
  obtain ⟨h₀,h₁⟩ := J_endpoints n
  exact (Submodule.mem_orthogonal' _ _).mp h _ (edge_native n r (J_degree _) h₀ h₁)

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.PhysicalStreamEdges
