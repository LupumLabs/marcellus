import Max.Hypotheses.PolyMax.LocalSlice.Moment
import Max.Hypotheses.PolyMax.Squarefree.Family
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The leading binary forms of a transverse plane -/

namespace Max.Hypotheses.PolyMax.LocalSlice

open Polynomial Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

/-- Evaluation of the degree-`k` binary form with affine polynomial `A`. -/
def value (k : ℕ) (A : ℂ[X]) (x y : ℂ) :=
  pair k 0 0 (fun i j => x ^ i * y ^ j) A

variable {k : ℕ}

theorem value_eq (k : ℕ) (A : ℂ[X]) (x y : ℂ) :
    value k A x y = ∑ i ∈ range (k + 1), A.coeff i * (x ^ i * y ^ (k - i)) := by
  simp [value, pair_apply]

private theorem value_one {A : ℂ[X]} (ha : A.natDegree ≤ k) (x : ℂ) :
    value k A x 1 = aeval x A := by
  conv_rhs => rw [A.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le ha)]
  simp [value_eq]

private theorem value_infty (k : ℕ) (A : ℂ[X]) : value k A 1 0 = A.coeff k := by
  rw [value_eq, sum_eq_single_of_mem k (self_mem_range_succ k)]
  · simp
  intro j hj ne
  have lt : j < k := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hj)) ne
  simp [zero_pow (Nat.sub_pos_of_lt lt).ne']

private theorem chart {F : MvPolynomial (Fin 2) ℂ} (h : F.IsHomogeneous k) :
    ∃ A : ℂ[X], A.natDegree ≤ k ∧ ∀ x y : ℂ,
      value k A x y = MvPolynomial.eval ![x, y] F := by
  have degree (m : Fin 2 →₀ ℕ) (hm : m ∈ F.support) : k = m 0 + m 1 := by
    have hm' : k = m.sum (fun _ n => n) := h.degree_eq_sum_deg_support hm
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using hm'
  refine ⟨∑ m ∈ F.support, C (F.coeff m) * X ^ m 0, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro m hm
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow, degree m hm]
    omega
  intro x y
  conv_rhs => rw [F.as_sum, map_sum]
  rw [value, map_sum]
  refine sum_congr rfl fun m hm => ?_
  have d := degree m hm
  rw [C_mul', map_smul, pair_power (show m 0 ≤ k by omega), smul_eq_mul,
    MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp [d]

variable {P : MvPolynomial (Fin 3) ℝ} {H : Space → Space} {v w : Space}

private theorem component (h : PrincipalPotential H k P) (v w u : Space) :
    ∃ A : ℂ[X], A.natDegree ≤ k ∧ ∀ x y : ℂ,
      value k A x y = HarmonicForm.directional P (fun i => y * w i + x * v i) u := by
  let g (i : Fin 3) : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.X 1 * MvPolynomial.C (w i : ℂ) + MvPolynomial.X 0 * MvPolynomial.C (v i : ℂ)
  let L := MvPolynomial.eval₂Hom MvPolynomial.C g
  have hg (i : Fin 3) : (g i).IsHomogeneous 1 := by
    unfold g
    exact ((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_C _ _)).add
      ((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_C _ _))
  let f (i : Fin 3) := HarmonicForm.lift (MvPolynomial.pderiv i P)
  have hf (i : Fin 3) : (L (f i)).IsHomogeneous k := by
    have a : (f i).IsHomogeneous k := h.homogeneous.pderiv.map _
    simpa only [one_mul] using! a.eval₂ MvPolynomial.C g (MvPolynomial.isHomogeneous_C _) hg
  obtain ⟨A, ha, eq⟩ := chart (MvPolynomial.IsHomogeneous.sum univ
    (fun i => MvPolynomial.C (u i : ℂ) * L (f i)) _ (fun i _ => (hf i).C_mul _))
  refine ⟨A, ha, fun x y => ?_⟩
  have e : (MvPolynomial.eval ![x, y]).comp L =
      MvPolynomial.eval (fun i => y * w i + x * v i) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      unfold L
      rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.eval_C, MvPolynomial.eval_C]
    · intro i
      unfold L
      rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
      simp [g]
  simp only [eq, map_sum, map_mul, MvPolynomial.eval_C, HarmonicForm.directional]
  exact sum_congr rfl fun i _ => congrArg ((u i : ℂ) * ·) (DFunLike.congr_fun e (f i))

/-- In this chart the first coordinate multiplies `v`, the second multiplies `w`. -/
structure Model (H : Space → Space) (v w : Space) (k : ℕ) (A B : ℂ[X]) : Prop
    extends LeadingPair k A B where
  fst : ∀ x y : ℝ, value k A x y = ↑⟪H (x • v + y • w), v⟫
  snd : ∀ x y : ℝ, value k B x y = ↑⟪H (x • v + y • w), w⟫

theorem model (pos : 0 < k) (h : PrincipalPotential H k P)
    (plane : HarmonicForm.Transverse P v w) : ∃ A B, Model H v w k A B := by
  obtain ⟨A, ha, a⟩ := component h v w v
  obtain ⟨B, hb, b⟩ := component h v w w
  have no (x y : ℂ) (aa : value k A x y = 0) (bb : value k B x y = 0) :
      y = 0 ∧ x = 0 := plane y x (by rwa [← a]) (by rwa [← b])
  have full : A.natDegree = k ∨ B.natDegree = k := by
    by_contra! ne
    have e := no 1 0
      (by rw [value_infty, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne ha ne.1)])
      (by rw [value_infty, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne hb ne.2)])
    exact one_ne_zero e.2
  have cop : IsCoprime A B := by
    apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ A B).mpr
    intro x
    by_contra! bad
    exact one_ne_zero (no x 1 (by rw [value_one ha, bad.1]) (by rw [value_one hb, bad.2])).1
  have point (x y : ℝ) : (fun i => (y : ℂ) * w i + (x : ℂ) * v i) =
      fun i => ((x • v + y • w) i : ℂ) := by ext i; simp [add_comm]
  exact ⟨A, B, ⟨pos, ha, hb, full, cop⟩, fun x y => by rw [a, point, h.directional],
    fun x y => by rw [b, point, h.directional]⟩

end
end Max.Hypotheses.PolyMax.LocalSlice
