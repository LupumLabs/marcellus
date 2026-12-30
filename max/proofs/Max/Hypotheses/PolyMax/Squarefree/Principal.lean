import Max.Hypotheses.PolyMax.Squarefree.Complex
import Max.Hypotheses.PolyMax.Splitting.LeadingSeries
import Max.Hypotheses.PolyMax.Splitting.SingularAxis
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.InnerProductSpace.Trace

/-! # The squarefree potential of a principal field

The convention is that the field is the gradient of this potential. For a
Coulomb field with outward positive charges this is the negative of the usual
electrostatic potential, up to the irrelevant additive constant.
-/

namespace Max.Hypotheses.PolyMax

open MvPolynomial Finset Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {f H : Space → Space} {x : Space} {k : ℕ}

namespace Principal

private theorem diagonal (h : Principal f x H k) :
    ∃ p : FormalMultilinearSeries ℝ Space Space, ∀ y, Leading.term p k y = H y := by
  obtain ⟨p, hp⟩ := h.analytic 0
  have lim {j : ℕ} (hj : j ≤ k) (hz : ∀ i < j, Leading.term p i = 0) (y : Space) :
      Leading.term p j y = (0 : ℝ) ^ (k - j) • H y := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (Leading.radial hp hz y) (((ht.pow (k - j)).smul
      (tendsto_const_nhds (x := H y))).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    rw [zero_add, h.hom, smul_smul, mul_comm, ← pow_sub₀ _ ht.ne' hj]
  have zero : ∀ j < k, Leading.term p j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      funext y
      rw [lim hj.le (fun i hi => ih i hi (hi.trans hj)), zero_pow (Nat.sub_pos_of_lt hj).ne',
        zero_smul, Pi.zero_apply]
  exact ⟨p, fun y => by simpa using lim le_rfl zero y⟩

private theorem potential (h : Principal f x H k) :
    ∃ P : MvPolynomial (Fin 3) ℝ, P.IsHomogeneous (k + 1) ∧
      ∀ y : Space, eval y P = ⟪y, H y⟫ / (k + 1 : ℝ) := by
  obtain ⟨p, eq⟩ := h.diagonal
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let v (r : Fin k → Fin 3) := p k fun i => e (r i)
  refine ⟨∑ r : Fin k → Fin 3, ∑ i : Fin 3,
    C (v r i / (k + 1 : ℝ)) * ((∏ j, X (r j)) * X i), ?_, ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun r _ => IsHomogeneous.sum _ _ _ fun i _ =>
      IsHomogeneous.C_mul (IsHomogeneous.mul ?_ (isHomogeneous_X _ _)) _
    simpa using IsHomogeneous.prod univ (fun j => X (r j)) (fun _ => 1)
      (fun j _ => isHomogeneous_X ℝ _)
  intro y
  have repr : ∑ i, y i • e i = y := by
    simpa only [e, EuclideanSpace.basisFun_repr] using e.sum_repr y
  have expand : H y = ∑ r : Fin k → Fin 3, (∏ j, y (r j)) • v r := by
    rw [← eq, Leading.term]
    calc
      _ = p k (fun _ => ∑ i, y i • e i) := by rw [repr]
      _ = _ := by
        rw [(p k).map_sum (fun _ i => y i • e i)]
        exact sum_congr rfl fun r _ => (p k).map_smul_univ (fun j => y (r j)) (fun j => e (r j))
  simp only [expand, inner_sum, PiLp.inner_apply, Real.inner_apply,
    map_sum, map_mul, map_prod, eval_C, eval_X, sum_div, PiLp.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun r _ => sum_congr rfl fun i _ => by ring

private theorem partial_line (P : MvPolynomial (Fin 3) ℝ) (y : Space) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => eval (y + t • EuclideanSpace.single i (1 : ℝ) : Space) P)
      (eval y (pderiv i P)) 0 := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const (0 : ℝ) c
  | add a b ha hb => simpa [Pi.add_def] using ha.add hb
  | mul_X a j ha =>
    have d : HasDerivAt (fun t : ℝ => (y + t • EuclideanSpace.single i (1 : ℝ) : Space) j)
        (eval y (pderiv i (X j))) 0 := by
      by_cases eq : j = i
      · subst j
        simpa [PiLp.single_apply] using (hasDerivAt_id' (0 : ℝ)).const_add (y i)
      · simpa [eq, PiLp.single_apply, pderiv_X_of_ne eq]
          using hasDerivAt_const (0 : ℝ) (y j)
    simpa only [Pi.mul_def, pderiv_mul, map_mul, map_add, eval_X, zero_smul, add_zero,
      mul_comm, add_comm] using ha.mul d

private theorem line (y v : Space) : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y

private theorem grad (h : Principal f x H k) {P : MvPolynomial (Fin 3) ℝ}
    (eq : ∀ y : Space, eval y P = ⟪y, H y⟫ / (k + 1 : ℝ)) (y : Space) (i : Fin 3) :
    eval y (pderiv i P) = H y i := by
  let v : Space := EuclideanSpace.single i 1
  have d := (h.analytic _).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 (line y v)
  have a := ((line y v).inner ℝ d).div_const (k + 1 : ℝ)
  simp only [Function.comp_apply, zero_smul, add_zero, ← eq] at a
  rw [(partial_line P y i).unique a, ← h.symm, h.euler, real_inner_smul_left,
    real_inner_comm v (H y), show ⟪v, H y⟫ = H y i by simp [v, EuclideanSpace.inner_single_left]]
  exact (div_eq_iff (by positivity : (k + 1 : ℝ) ≠ 0)).mpr (by ring)

private theorem harmonic (h : Principal f x H k) {P : MvPolynomial (Fin 3) ℝ}
    (grad : ∀ (y : Space) (i : Fin 3), eval y (pderiv i P) = H y i) :
    HarmonicForm.lap P = 0 := by
  apply MvPolynomial.funext
  intro z
  let y : Space := WithLp.toLp 2 z
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [map_zero, ← h.trace y, LinearMap.trace_eq_sum_inner _ e,
    HarmonicForm.lap_apply, map_sum]
  apply sum_congr rfl
  intro i _
  have d := (h.analytic _).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 (line y (e i))
  have a := (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt 0 d
  have b := partial_line (pderiv i P) y i
  simp only [grad] at b
  simp only [zero_smul, add_zero, e, EuclideanSpace.basisFun_apply] at a
  simp only [ContinuousLinearMap.coe_coe, e, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left, map_one, one_mul]
  exact b.unique a

end Principal

/-- A homogeneous polynomial with gradient `H`, including its algebraic
Laplacian and squarefreeness over both fields. -/
structure PrincipalPotential (H : Space → Space) (k : ℕ) (P : MvPolynomial (Fin 3) ℝ) : Prop where
  homogeneous : P.IsHomogeneous (k + 1)
  value : ∀ y : Space, eval y P = ⟪y, H y⟫ / (k + 1 : ℝ)
  grad : ∀ (y : Space) (i : Fin 3), eval y (pderiv i P) = H y i
  nonzero : P ≠ 0
  harmonic : HarmonicForm.lap P = 0
  real : Squarefree P
  complex : Squarefree (HarmonicForm.lift P)

/-- The principal field is the gradient of a squarefree form of degree one higher. -/
theorem Principal.exists_potential (h : Principal f x H k) :
    ∃ P, PrincipalPotential H k P := by
  obtain ⟨P, hom, eq⟩ := h.potential
  have grad := h.grad eq
  have nz : P ≠ 0 := by
    intro zero
    obtain ⟨y, ne⟩ := h.nontrivial
    apply ne
    ext i
    simp [← grad y i, zero]
  have harm := h.harmonic grad
  exact ⟨P, hom, eq, grad, nz, harm, HarmonicForm.squarefree nz harm,
    HarmonicForm.squarefree_complex nz harm⟩

end
end Max.Hypotheses.PolyMax
