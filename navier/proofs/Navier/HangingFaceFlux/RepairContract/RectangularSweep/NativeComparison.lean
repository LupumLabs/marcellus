import Mathlib.RingTheory.Polynomial.Basic
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.PhysicalComparison

/-! Squared comparison with the native optimum for the exact five-cell sweep.
The current residual and the discrepancy charged to reflection are orthogonal. -/

namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.NativeComparison

open Reflection
open FiniteComparison (minimumError)
open InnerProductSpace Set

noncomputable section

private theorem remaining_energy_le {m d s e next : ℝ}
    (hm : 0 ≤ m) (hd : 0 ≤ d) (he : 0 ≤ e) (hn : 0 ≤ next)
    (hreflect : e ^ 2 ≤ m * d ^ 2) (hnext : next ≤ s + e) :
    next ^ 2 ≤ (1 + m) * (d ^ 2 + s ^ 2) := by
  let r := Real.sqrt m
  have hr : r ^ 2 = m := Real.sq_sqrt hm
  have he' : e ≤ r * d := by
    apply (sq_le_sq₀ he (mul_nonneg (Real.sqrt_nonneg m) hd)).mp
    rwa [mul_pow, hr]
  have hsum := hnext.trans (add_le_add_right he' s)
  calc
    next ^ 2 ≤ (s + r * d) ^ 2 := (sq_le_sq₀ hn (hn.trans hsum)).mpr hsum
    _ ≤ (1 + r ^ 2) * (d ^ 2 + s ^ 2) := by
      nlinarith only [sq_nonneg (d - r * s)]
    _ = _ := by rw [hr]

section BrokenEnergy

variable {W : Cell → Type*} [∀ c, NormedAddCommGroup (W c)]

private theorem tail_split (i : Fin 4) (w : Broken W) :
    ‖tail i.castSucc w‖ ^ 2 = ‖w i.castSucc‖ ^ 2 + ‖tail i.succ w‖ ^ 2 := by
  fin_cases i <;> norm_num [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, tail, Fin.le_def] <;> rfl

private theorem tail_last (w : Broken W) :
    ‖tail (Fin.last 4) w‖ ^ 2 = ‖w (Fin.last 4)‖ ^ 2 := by
  norm_num [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, tail, Fin.le_def]
  rfl

variable [∀ c, InnerProductSpace ℝ (W c)]

private theorem cell_energy_split {c : Cell} (q r u : W c)
    (h : inner ℝ (q - r) (r - u) = 0) :
    ‖q - u‖ ^ 2 = ‖q - r‖ ^ 2 + ‖r - u‖ ^ 2 := by
  simpa only [sub_add_sub_cancel, pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real h

/-- Squared factors for the final cells beginning at each stage, in sweep order. -/
private def remainingFactor : Cell → ℝ := ![32, 16, 4, 2, 1]

private theorem remainingFactor_ge_one (i : Cell) : 1 ≤ remainingFactor i := by
  fin_cases i <;> norm_num [remainingFactor]

private theorem remainingFactor_step (i : Fin 4) :
    remainingFactor i.castSucc = remainingFactor i.succ * (1 + reflectionMultiplicity i) := by
  fin_cases i <;> norm_num [remainingFactor, reflectionMultiplicity, Matrix.cons_val_two]

private theorem reflected_comparison_sq {continuous : Submodule ℝ (Broken W)}
    {target repair : Broken W} {comparison : Cell → Broken W}
    (stationary : ∀ i, inner ℝ (target i - repair i) (repair i - comparison i i) = 0)
    (reflection : ∀ i : Fin 4, ReflectionEvidence continuous i repair
      (comparison i.castSucc) (comparison i.succ)) :
    ‖target - repair‖ ^ 2 ≤ 32 * ‖target - comparison 0‖ ^ 2 := by
  suffices bound : ∀ i : Cell, ‖tail i (target - repair)‖ ^ 2 ≤
      remainingFactor i * ‖tail i (target - comparison i)‖ ^ 2 by
    simpa [remainingFactor] using bound 0
  apply Fin.reverseInduction
  · rw [tail_last, tail_last, PiLp.sub_apply, PiLp.sub_apply,
      cell_energy_split _ _ _ (stationary (Fin.last 4))]
    simpa [remainingFactor] using
      le_add_of_nonneg_right (a := ‖target (Fin.last 4) - repair (Fin.last 4)‖ ^ 2)
        (sq_nonneg ‖repair (Fin.last 4) - comparison (Fin.last 4) (Fin.last 4)‖)
  · intro i ih
    have hm : 0 ≤ reflectionMultiplicity i := by
      fin_cases i <;> norm_num [reflectionMultiplicity]
    have htriangle : ‖tail i.succ (target - comparison i.succ)‖ ≤
        ‖tail i.succ (target - comparison i.castSucc)‖ +
        ‖tail i.succ (comparison i.succ - comparison i.castSucc)‖ := by
      have heq : target - comparison i.succ =
          (target - comparison i.castSucc) - (comparison i.succ - comparison i.castSucc) := by
        abel
      rw [heq, tail_sub]
      exact norm_sub_le _ _
    have htail := remaining_energy_le hm (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (reflection i).energy_le htriangle
    rw [tail_split i, tail_split i, PiLp.sub_apply, PiLp.sub_apply,
      cell_energy_split _ _ _ (stationary i.castSucc)]
    calc
      _ ≤ ‖target i.castSucc - repair i.castSucc‖ ^ 2 + remainingFactor i.succ *
          ((1 + reflectionMultiplicity i) * (‖repair i.castSucc - comparison i.castSucc i.castSucc‖ ^ 2 +
            ‖tail i.succ (target - comparison i.castSucc)‖ ^ 2)) :=
        add_le_add_right (ih.trans (mul_le_mul_of_nonneg_left htail
          (zero_le_one.trans (remainingFactor_ge_one _)))) _
      _ ≤ _ := by
        rw [← mul_assoc, ← remainingFactor_step i]
        conv_rhs => rw [add_assoc, mul_add]
        have h := mul_le_mul_of_nonneg_right (remainingFactor_ge_one i.castSucc)
          (sq_nonneg ‖target i.castSucc - repair i.castSucc‖)
        rw [one_mul] at h
        exact add_le_add_left h _

end BrokenEnergy

/-- The homogeneous prescribed scalar trace at each stage, including the complete
boundary of the final upper-left cell. -/
def ZeroPrescribedTrace (i : Cell) (u : Stream) : Prop :=
  Fin.lastCases (∀ t ∈ Icc (0 : ℝ) 1,
    u.val ⟨1, 1/2+t/2⟩ = 0 ∧ u.val ⟨3/2, 1/2+t/2⟩ = 0 ∧
    u.val ⟨1+t/2, 1/2⟩ = 0 ∧ u.val ⟨1+t/2, 1⟩ = 0)
    (fun j => Prescribed j u) i

private theorem zero_trace_of_glued {repair comparison : State} (hr : repair ∈ Glued)
    (hc : comparison ∈ Glued) (i : Cell) (earlier : ∀ c < i, comparison c = repair c) :
    ZeroPrescribedTrace i (repair i - comparison i) := by
  revert earlier
  refine Fin.lastCases ?_ (fun j earlier => ?_) i
  · intro earlier
    let u := repair - comparison
    have hg : u ∈ Glued := Glued.sub_mem hr hc
    have hz (c : Cell) (h : c < Fin.last 4) : u c = 0 :=
      sub_eq_zero.mpr (earlier c h).symm
    change ZeroPrescribedTrace (Fin.last 4) (u (Fin.last 4))
    simp only [ZeroPrescribedTrace, Fin.lastCases_last]
    intro t ht
    have hw := hg t ht 10
    have he := hg t ht 13
    have hs := hg t ht 14
    have hn := hg t ht 8
    change (u 0).val ⟨1, 1/2+t/2⟩ - (u 4).val ⟨1, 1/2+t/2⟩ = 0 at hw
    change (u 3).val ⟨3/2, 1/2+t/2⟩ - (u 4).val ⟨3/2, 1/2+t/2⟩ = 0 at he
    change (u 1).val ⟨1+t/2, 1/2⟩ - (u 4).val ⟨1+t/2, 1/2⟩ = 0 at hs
    rw [hz 0 (by decide)] at hw
    rw [hz 3 (by decide)] at he
    rw [hz 1 (by decide)] at hs
    simp only [Submodule.coe_zero, Pi.zero_apply, zero_sub, neg_eq_zero] at hw he hs
    exact ⟨hw, he, hs, hn⟩
  · simpa only [ZeroPrescribedTrace, Fin.lastCases_castSucc] using
      prescribed_of_glued hr hc earlier

/-- The stream space is the same on every cell, evaluated in physical coordinates. -/
abbrev cellStreams (S : Submodule ℝ Stream) : Submodule ℝ State :=
  Submodule.pi univ (fun _ => S)

/-- Exact local least-squares stationarity in the stream space with zero prescribed
trace on the receiving edges. A glued repair has the affine traces inherited from its
earlier cells and the zero exterior trace. -/
def ExactLocalSolves (S : Submodule ℝ Stream) (target : Broken V) (repair : State) : Prop :=
  ∀ (i : Cell) (u : Stream), u ∈ S → ZeroPrescribedTrace i u →
    inner ℝ (target i - field repair i) (fieldCell i u) = 0

private theorem extend_mem_cellStreams {S : Submodule ℝ Stream}
    (closed : ∀ u ∈ S, ∀ a b, reflect u a b ∈ S) (i : Fin 4) {u : Stream} (hu : u ∈ S) :
    extend i u ∈ cellStreams S := by
  intro c _
  fin_cases i <;> fin_cases c <;> first | exact hu | exact S.zero_mem | exact closed u hu _ _

/-- The actual reflection history of a glued comparator stays in the cell stream space.
Combined with stationarity, this gives the squared factor 32 for any such comparator. -/
theorem comparison_sq {S : Submodule ℝ Stream} {target : Broken V} {repair initial : State}
    (closed : ∀ u ∈ S, ∀ a b, reflect u a b ∈ S)
    (hr : repair ∈ Glued ⊓ cellStreams S) (hi : initial ∈ Glued ⊓ cellStreams S)
    (exactSolves : ExactLocalSolves S target repair) :
    ‖target - field repair‖ ^ 2 ≤ 32 * ‖target - field initial‖ ^ 2 := by
  let history : Cell → State := Fin.induction initial (fun i c => advance i repair c)
  have valid : ∀ i, history i ∈ Glued ⊓ cellStreams S ∧ ∀ c < i, history i c = repair c := by
    apply Fin.induction
    · exact ⟨hi, fun c hc => (Fin.not_lt_zero c hc).elim⟩
    · intro i ih
      change advance i repair (history i.castSucc) ∈ Glued ⊓ cellStreams S ∧ _
      have hdiff : repair i.castSucc - history i.castSucc i.castSucc ∈ S :=
        S.sub_mem (hr.2 _ (mem_univ _)) (ih.1.2 _ (mem_univ _))
      exact ⟨⟨advance_mem hr.1 ih.1.1 ih.2,
          (cellStreams S).add_mem ih.1.2 (extend_mem_cellStreams closed i hdiff)⟩,
        fun c hc => advance_agrees ih.2 c (Fin.le_castSucc_iff.mpr hc)⟩
  refine reflected_comparison_sq (continuous := PhysicalComparison.gluedCurlClosure)
    (comparison := fun i => field (history i)) ?_ ?_
  · intro i
    have hd := exactSolves i _ (S.sub_mem (hr.2 i (mem_univ i)) ((valid i).1.2 i (mem_univ i)))
      (zero_trace_of_glued hr.1 (valid i).1.1 i (valid i).2)
    simpa only [map_sub, field_apply] using hd
  · intro i
    exact reflectionEvidence hr.1 (valid i.castSucc).1.1 (valid i.castSucc).2

/-- Compare the glued sweep output with the attained native affine minimum.
The bound includes the case of zero native error. -/
theorem error_sq_le_native_minimum {S : Submodule ℝ Stream}
    [(PhysicalComparison.native (cellStreams S)).HasOrthogonalProjection]
    {a q : Broken V} {repair : State} (closed : ∀ u ∈ S, ∀ x y, reflect u x y ∈ S)
    (hr : repair ∈ Glued ⊓ cellStreams S) (exactSolves : ExactLocalSolves S (q - a) repair) :
    ‖q - (a + field repair)‖ ^ 2 ≤ 32 * minimumError (PhysicalComparison.native (cellStreams S)) a q ^ 2 := by
  let N := PhysicalComparison.native (cellStreams S)
  obtain ⟨initial, hi, hfield⟩ := Submodule.mem_map.mp (N.starProjection_apply_mem (q - a))
  have hr' : q - (a + field repair) = (q - a) - field repair := by abel
  rw [hr', minimumError, FiniteComparison.affineMinimizer_residual, ← hfield]
  exact comparison_sq closed hr hi exactSolves

private def monomialStream (i j : ℕ) : Stream :=
  ⟨fun z => z.re ^ i * z.im ^ j, by
    change ContDiff ℝ 1 (fun z : ℂ => z.re ^ i * z.im ^ j)
    exact (Complex.reCLM.contDiff.pow i).mul (Complex.imCLM.contDiff.pow j)⟩

/-- Tensor polynomials of degree at most `p` in each physical coordinate. Their
restrictions to the five squares give the local scalar spaces. -/
def tensorStreams (p : ℕ) : Submodule ℝ Stream :=
  Submodule.span ℝ (range fun ij : Fin (p + 1) × Fin (p + 1) => monomialStream ij.1 ij.2)

instance (p : ℕ) : FiniteDimensional ℝ (tensorStreams p) :=
  FiniteDimensional.span_of_finite ℝ (finite_range _)

private def axisPolynomial (a : Option ℝ) : Polynomial ℝ :=
  a.elim Polynomial.X (fun d => Polynomial.C d - Polynomial.X)

@[simp] private theorem eval_axisPolynomial (a : Option ℝ) (x : ℝ) :
    (axisPolynomial a).eval x = axis a x := by
  cases a <;> simp [axisPolynomial, axis]

private theorem axisPolynomial_pow_mem (p : ℕ) (a : Option ℝ) (i : Fin (p + 1)) :
    axisPolynomial a ^ (i : ℕ) ∈ Polynomial.degreeLT ℝ (p + 1) := by
  have hdeg : (axisPolynomial a).natDegree ≤ 1 := by
    cases a with
    | none => simp [axisPolynomial]
    | some d => simpa [axisPolynomial] using Polynomial.natDegree_sub_le (Polynomial.C d) Polynomial.X
  have hpow : (axisPolynomial a ^ (i : ℕ)).natDegree ≤ (i : ℕ) := by
    simpa only [mul_one] using Polynomial.natDegree_pow_le_of_le (i : ℕ) hdeg
  exact Polynomial.mem_degreeLT.mpr ((Polynomial.degree_le_of_natDegree_le hpow).trans_lt
    (by exact_mod_cast i.isLt))

private theorem reflect_monomial_mem (p : ℕ) (a b : Option ℝ) (ij : Fin (p + 1) × Fin (p + 1)) :
    reflect (monomialStream ij.1 ij.2) a b ∈ tensorStreams p := by
  let x := axisPolynomial a ^ (ij.1 : ℕ)
  let y := axisPolynomial b ^ (ij.2 : ℕ)
  have hx : x ∈ Polynomial.degreeLT ℝ (p + 1) := axisPolynomial_pow_mem p a ij.1
  have hy : y ∈ Polynomial.degreeLT ℝ (p + 1) := axisPolynomial_pow_mem p b ij.2
  let c := Polynomial.degreeLTEquiv ℝ (p + 1) ⟨x, hx⟩
  let d := Polynomial.degreeLTEquiv ℝ (p + 1) ⟨y, hy⟩
  have hsum : (∑ kl : Fin (p + 1) × Fin (p + 1), (c kl.1 * d kl.2) • monomialStream kl.1 kl.2) ∈
      tensorStreams p :=
    Submodule.sum_mem _ (fun kl _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self kl)))
  convert hsum using 1
  apply Subtype.ext
  funext z
  have hleft : (reflect (monomialStream ij.1 ij.2) a b).val z = x.eval z.re * y.eval z.im := by
    simp [reflect, monomialStream, chart, x, y]
  rw [hleft, Polynomial.eval_eq_sum_degreeLTEquiv hx, Polynomial.eval_eq_sum_degreeLTEquiv hy,
    Finset.sum_mul]
  simp only [c, d, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply, smul_eq_mul, monomialStream, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- Reflection preserves the tensor degree, including when one reflected coarse
polynomial is evaluated on all four children. -/
theorem reflect_mem_tensorStreams (p : ℕ) {u : Stream} (hu : u ∈ tensorStreams p)
    (a b : Option ℝ) : reflect u a b ∈ tensorStreams p := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨ij, rfl⟩ := hu
    exact reflect_monomial_mem p a b ij
  | zero => exact (tensorStreams p).zero_mem
  | add u v _ _ hu hv => exact (tensorStreams p).add_mem hu hv
  | smul r u _ hu => exact (tensorStreams p).smul_mem r hu

/-- Native homogeneous fluxes of order `k`, obtained by rotating glued
`Q_(k+1,k+1)` streams with zero exterior trace. -/
abbrev nativeTensor (k : ℕ) : Submodule ℝ (Broken V) :=
  PhysicalComparison.native (cellStreams (tensorStreams (k + 1)))

instance (k : ℕ) : (nativeTensor k).HasOrthogonalProjection := by
  let S := tensorStreams (k + 1)
  let restrict : ↥(Glued ⊓ cellStreams S) →ₗ[ℝ] (Cell → S) :=
    { toFun := fun u c => ⟨u.val c, u.property.2 c (mem_univ c)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  letI : FiniteDimensional ℝ ↥(Glued ⊓ cellStreams S) :=
    FiniteDimensional.of_injective restrict (fun _ _ h =>
      Subtype.ext (funext fun c => congrArg Subtype.val (congrFun h c)))
  change ((Glued ⊓ cellStreams S).map field).HasOrthogonalProjection
  infer_instance

/-- Given a glued tensor-polynomial repair with exact chronological local
stationarity, its squared mismatch is at most 32 times the attained native
squared mismatch. The bound covers every order, any broken L² target, and
zero native error. -/
theorem tensor_error_sq_le_native_minimum (k : ℕ) {a q : Broken V} {repair : State}
    (hr : repair ∈ Glued ⊓ cellStreams (tensorStreams (k + 1)))
    (exactSolves : ExactLocalSolves (tensorStreams (k + 1)) (q - a) repair) :
    ‖q - (a + field repair)‖ ^ 2 ≤ 32 * minimumError (nativeTensor k) a q ^ 2 :=
  error_sq_le_native_minimum (fun _ hu => reflect_mem_tensorStreams (k + 1) hu) hr exactSolves

end

end Navier.HangingFaceFlux.RepairContract.RectangularSweep.NativeComparison
