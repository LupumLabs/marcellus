import Max.Hypotheses.PolyMax.Projective.Level.Regular
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Local arcs of levels in the coefficient chart -/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Level

open Filter Topology Finset Polynomial

set_option autoImplicit false
noncomputable section

variable {n a : ℕ} {t c : Fin n → ℝ} {α : ℝ} {q : Fin (2*a+2) → ℝ}

/-- Monic polynomials of degree 2a+2 in the chart of their lower coefficients. -/
def poly (a : ℕ) (q : Fin (2*a+2) → ℝ) : ℝ[X] :=
  X ^ (2*a+2) + ∑ i : Fin (2*a+2), C (q i) * X ^ (i : ℕ)

/-- The 2a+2 moment rows in the coefficient chart. -/
def moments (t c : Fin n → ℝ) (α : ℝ) (a : ℕ) (q : Fin (2*a+2) → ℝ) : Fin (2*a+2) → ℝ :=
  fun m => ∑ j, c j * t j ^ (m : ℕ) / ((poly a q).eval (t j))^α

theorem poly_eval (q : Fin (2*a+2) → ℝ) (x : ℝ) :
    (poly a q).eval x = x ^ (2*a+2) + ∑ i : Fin (2*a+2), q i * x ^ (i : ℕ) := by
  simp [poly,eval_finsetSum]

theorem poly_monic (q : Fin (2*a+2) → ℝ) : (poly a q).Monic :=
  monic_X_pow_add (degree_sum_fin_lt q)

theorem poly_natDegree (q : Fin (2*a+2) → ℝ) : (poly a q).natDegree = 2*(a+1) := by
  rw [poly,natDegree_add_eq_left_of_degree_lt,natDegree_X_pow]
  · rfl
  · rw [degree_X_pow]
    exact degree_sum_fin_lt q

theorem poly_line (q p : Fin (2*a+2) → ℝ) (u : ℝ) :
    poly a (q + u • p) = poly a q + C u * ∑ i : Fin (2*a+2), C (p i) * X ^ (i : ℕ) := by
  simp only [poly,Pi.add_apply,Pi.smul_apply,smul_eq_mul,C_add,C_mul,add_mul,sum_add_distrib,
    mul_sum,mul_assoc,add_assoc]

theorem lower_natDegree (p : Fin (2*a+2) → ℝ) :
    (∑ i : Fin (2*a+2), C (p i) * X ^ (i : ℕ)).natDegree < 2*a+2 :=
  (natDegree_sum_le_of_forall_le (n := 2*a+1) _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (by omega)).trans_lt (by omega)

theorem lower_coeff (p : Fin (2*a+2) → ℝ) (i : Fin (2*a+2)) :
    (∑ i : Fin (2*a+2), C (p i) * X ^ (i : ℕ)).coeff i = p i := by
  simp [coeff_X_pow,Fin.val_inj]

/-- Every monic polynomial of degree 2a+2 lies in the chart. -/
theorem poly_coeff {Q : ℝ[X]} (monic : Q.Monic) (size : Q.natDegree = 2*(a+1)) :
    poly a (fun i => Q.coeff i) = Q := by
  have lead : Q.coeff (2*a+2) = 1 := by
    rw [show 2*a+2 = Q.natDegree by omega,coeff_natDegree,monic.leadingCoeff]
  conv_rhs => rw [Q.as_sum_range_C_mul_X_pow]
  rw [size,show 2*(a+1)+1 = 2*a+2+1 by ring,sum_range_succ,lead,C_1,one_mul,poly,add_comm,
    Fin.sum_univ_eq_sum_range fun i => C (Q.coeff i) * X ^ i]

private theorem growth {M x : ℝ} (bound : ∀ i, |q i| ≤ M) (one : 1 ≤ |x|)
    (large : (2*a+2) * M < |x|) : 0 < (poly a q).eval x := by
  have term (i : Fin (2*a+2)) : -(M * |x| ^ (2*a+1)) ≤ q i * x ^ (i : ℕ) := by
    refine neg_le_of_abs_le ?_
    rw [abs_mul,abs_pow]
    exact mul_le_mul (bound i) (pow_le_pow_right₀ one (by omega)) (by positivity)
      ((abs_nonneg _).trans (bound i))
  have low : -((2*a+2) * (M * |x| ^ (2*a+1))) ≤ ∑ i : Fin (2*a+2), q i * x ^ (i : ℕ) := by
    refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ => term i)
    simp
  have lead : x ^ (2*a+2) = |x| ^ (2*a+1) * |x| := by
    rw [← pow_succ,Even.pow_abs ⟨a+1,by omega⟩]
  have pos : 0 < |x| ^ (2*a+1) * (|x| - (2*a+2) * M) :=
    mul_pos (pow_pos (zero_lt_one.trans_le one) _) (sub_pos.mpr large)
  rw [poly_eval,lead]
  linarith

/-- Positivity on the whole line survives small changes of the coefficients. -/
theorem positive_near (pos : ∀ x, 0 < (poly a q).eval x) :
    ∀ᶠ p in 𝓝 q, ∀ x, 0 < (poly a p).eval x := by
  let M := ‖q‖ + 1
  let R := (2*a+2) * M + 1
  have hM : 0 ≤ M := by positivity
  have size : ∀ᶠ p in 𝓝 q, ‖p‖ < M :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const (lt_add_one ‖q‖)
  have cont : Continuous fun z : (Fin (2*a+2) → ℝ) × ℝ => (poly a z.1).eval z.2 := by
    simp only [poly_eval]
    fun_prop
  have inner : ∀ᶠ p in 𝓝 q, ∀ x ∈ Set.Icc (-R) R, 0 < (poly a p).eval x :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun x _ =>
      continuousAt_const.eventually_lt cont.continuousAt (pos x)
  filter_upwards [size,inner] with p small mid x
  rcases le_or_gt |x| R with le | gt
  · exact mid x (abs_le.mp le)
  · have nonneg : 0 ≤ (2*a+2) * M := by positivity
    exact growth (fun i => (Real.norm_eq_abs _).symm.le.trans
      ((norm_le_pi_norm p i).trans small.le)) (by linarith) (by linarith)

/-- Positive monic polynomials form an open set of the coefficient chart. -/
theorem positive_open (a : ℕ) : IsOpen {q : Fin (2*a+2) → ℝ | ∀ x, 0 < (poly a q).eval x} :=
  isOpen_iff_eventually.mpr fun _ => positive_near

/-- The moment rows are continuously differentiable where the polynomial is positive
at the nodes. -/
theorem moments_contDiffAt (pos : ∀ j, 0 < (poly a q).eval (t j)) :
    ContDiffAt ℝ 1 (moments t c α a) q := by
  refine contDiffAt_pi.mpr fun m => ContDiffAt.sum fun j _ => ?_
  refine contDiffAt_const.div (ContDiffAt.rpow_const_of_ne ?_ (pos j).ne')
    (Real.rpow_pos_of_pos (pos j) α).ne'
  simp only [poly_eval]
  fun_prop

/-- The derivative of the moment rows is the drift of the corresponding direction. -/
theorem moments_fderiv (pos : ∀ j, 0 < (poly a q).eval (t j)) (p : Fin (2*a+2) → ℝ)
    (m : Fin (2*a+2)) :
    fderiv ℝ (moments t c α a) q p m =
      drift t c α (poly a q) (∑ i : Fin (2*a+2), C (p i) * X ^ (i : ℕ)) m := by
  have diff : HasFDerivAt (moments t c α a) (fderiv ℝ (moments t c α a) q) (q + (0 : ℝ) • p) := by
    rw [zero_smul,add_zero]
    exact ((moments_contDiffAt pos).differentiableAt one_ne_zero).hasFDerivAt
  have line : HasDerivAt (fun u : ℝ => q + u • p) p 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const p).const_add q
  have row := hasDerivAt_pi.mp (diff.comp_hasDerivAt 0 line) m
  refine row.unique ?_
  have eq : (fun u : ℝ => (moments t c α a ∘ fun u : ℝ => q + u • p) u m) = fun u =>
      ∑ j, c j * t j ^ (m : ℕ) /
        ((poly a q + C u * ∑ i : Fin (2*a+2), C (p i) * X ^ (i : ℕ)).eval (t j))^α := by
    funext u
    simp only [Function.comp_apply,moments,poly_line]
  rw [eq]
  exact row_hasDerivAt pos m

/-- The moment rows are strictly differentiable where the polynomial is positive
at the nodes. -/
theorem moments_hasStrictFDerivAt (pos : ∀ j, 0 < (poly a q).eval (t j)) :
    HasStrictFDerivAt (moments t c α a) (fderiv ℝ (moments t c α a) q) q :=
  (moments_contDiffAt pos).hasStrictFDerivAt one_ne_zero

/-- Without a shared root the derivative of the moment rows is injective. -/
theorem moments_injective (h : poly a q ∈ Phase.rows t c α (a+1) (2*a+1))
    (free : Free t c α (poly a q)) (hα : α ≠ 0) :
    Function.Injective (fderiv ℝ (moments t c α a) q) := by
  refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
  have zero := regular h free hα (lower_natDegree p) fun m hm => by
    rw [← moments_fderiv (fun j => h.2.2.1 (t j)) p ⟨m,hm⟩,hp]
    rfl
  funext i
  rw [← lower_coeff p i,zero]
  rfl

private def tip (a : ℕ) : Fin (2*a+2) := ⟨2*a+1,by omega⟩

private theorem moments_single {p : Fin (2*a+2) → ℝ} {s : ℝ} :
    moments t c α a p = Pi.single (tip a) s ↔
      (∀ m < 2*a+1, ∑ j, c j * t j ^ m / ((poly a p).eval (t j))^α = 0) ∧
        top t c α a (poly a p) = s := by
  constructor
  · intro eq
    refine ⟨fun m hm => ?_,?_⟩
    · have row := congrFun eq ⟨m,by omega⟩
      rwa [Pi.single_eq_of_ne (Fin.ne_of_val_ne hm.ne)] at row
    · have row := congrFun eq (tip a)
      rwa [Pi.single_eq_same] at row
  · rintro ⟨rows,rfl⟩
    funext m
    rcases eq_or_ne m (tip a) with rfl | ne
    · rw [Pi.single_eq_same]
      rfl
    · rw [Pi.single_eq_of_ne ne]
      exact rows m (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ m.isLt) (Fin.val_ne_of_ne ne))

/-- Near a point without shared root the levels form a continuously differentiable arc
parametrized by the missing row, with tangent velocity of unit missing row. -/
theorem arc (h : poly a q ∈ Phase.rows t c α (a+1) (2*a+1))
    (free : Free t c α (poly a q)) (hα : α ≠ 0) :
    ∃ γ : ℝ → Fin (2*a+2) → ℝ, γ (top t c α a (poly a q)) = q ∧
      ContDiffAt ℝ 1 γ (top t c α a (poly a q)) ∧
      (∀ᶠ s in 𝓝 (top t c α a (poly a q)), poly a (γ s) ∈ level t c α a s) ∧
      (∀ᶠ p in 𝓝 q, poly a p ∈ Phase.rows t c α (a+1) (2*a+1) →
        p = γ (top t c α a (poly a p))) ∧
      ∃ v : Fin (2*a+2) → ℝ, HasDerivAt γ v (top t c α a (poly a q)) ∧
        Tangent t c α a (poly a q) (∑ i : Fin (2*a+2), C (v i) * X ^ (i : ℕ)) ∧
        drift t c α (poly a q) (∑ i : Fin (2*a+2), C (v i) * X ^ (i : ℕ)) (2*a+1) = 1 := by
  have pos (j) : 0 < (poly a q).eval (t j) := h.2.2.1 (t j)
  have smooth := moments_contDiffAt (c := c) (α := α) pos
  let e := (LinearEquiv.ofInjectiveEndo (fderiv ℝ (moments t c α a) q).toLinearMap
    (moments_injective h free hα)).toContinuousLinearEquiv
  have diff : HasFDerivAt (moments t c α a) (e : (Fin (2*a+2) → ℝ) →L[ℝ] (Fin (2*a+2) → ℝ)) q :=
    (smooth.differentiableAt one_ne_zero).hasFDerivAt
  have strict := smooth.hasStrictFDerivAt' diff one_ne_zero
  let G := smooth.localInverse diff one_ne_zero
  have left : ∀ᶠ p in 𝓝 q, G (moments t c α a p) = p := strict.eventually_left_inverse
  have right : ∀ᶠ y in 𝓝 (moments t c α a q), moments t c α a (G y) = y :=
    strict.eventually_right_inverse
  have image : G (moments t c α a q) = q := strict.localInverse_apply_image
  have contG : ContinuousAt G (moments t c α a q) := strict.localInverse_continuousAt
  have smoothG : ContDiffAt ℝ 1 G (moments t c α a q) := smooth.to_localInverse diff one_ne_zero
  have derivG : HasFDerivAt G (e.symm : (Fin (2*a+2) → ℝ) →L[ℝ] (Fin (2*a+2) → ℝ))
      (moments t c α a q) := strict.to_localInverse.hasFDerivAt
  have base : moments t c α a q = Pi.single (tip a) (top t c α a (poly a q)) :=
    moments_single.mpr ⟨h.2.2.2,rfl⟩
  have line : ContDiff ℝ 1 fun s : ℝ => (Pi.single (tip a) s : Fin (2*a+2) → ℝ) :=
    contDiff_single (fun _ => ℝ) 1 (tip a)
  have speed : HasDerivAt (fun s : ℝ => (Pi.single (tip a) s : Fin (2*a+2) → ℝ))
      (Pi.single (tip a) 1) (top t c α a (poly a q)) :=
    (ContinuousLinearMap.single ℝ (fun _ : Fin (2*a+2) => ℝ) (tip a)).hasDerivAt
  have near : ∀ᶠ y in 𝓝 (moments t c α a q), ∀ x, 0 < (poly a (G y)).eval x :=
    contG.eventually (by
      rw [image]
      exact positive_near h.2.2.1)
  have row (m : Fin (2*a+2)) : drift t c α (poly a q)
      (∑ i : Fin (2*a+2), C (e.symm (Pi.single (tip a) 1) i) * X ^ (i : ℕ)) m =
      (Pi.single (tip a) 1 : Fin (2*a+2) → ℝ) m := by
    rw [← moments_fderiv pos]
    exact congrFun (e.apply_symm_apply _) m
  rw [base] at right near smoothG derivG
  refine ⟨fun s => G (Pi.single (tip a) s),?_,?_,?_,?_,?_⟩
  · exact (congrArg G base).symm.trans image
  · exact smoothG.comp _ line.contDiffAt
  · filter_upwards [(line.continuous.tendsto _).eventually right,
      (line.continuous.tendsto _).eventually near] with s inv up
    obtain ⟨rows,last⟩ := moments_single.mp inv
    exact ⟨⟨poly_monic _,poly_natDegree _,up,rows⟩,last⟩
  · filter_upwards [left] with p inv mem
    rw [← moments_single.mpr ⟨mem.2.2.2,rfl⟩,inv]
  · refine ⟨_,derivG.comp_hasDerivAt _ speed,⟨lower_natDegree _,fun m hm => ?_⟩,?_⟩
    · exact (row ⟨m,by omega⟩).trans (Pi.single_eq_of_ne (Fin.ne_of_val_ne hm.ne) _)
    · exact (row (tip a)).trans (Pi.single_eq_same _ _)

end
end Max.Hypotheses.PolyMax.Projective.Moments.Level
