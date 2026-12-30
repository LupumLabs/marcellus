import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainCyclic

/-! # Choosing a signed axial eigenvalue of a generic saddle

The axial eigenvalue has the sign occurring just once. The two
opposite eigenvalues have distinct relative magnitudes k and l
on either side of one half. Either sign of the axial eigenvalue is allowed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainSpectrum

open Electrostatics GainPencil Limit Frame
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {u w v : Space} {L : Space →L[ℝ] Space} {μ k l : ℝ}

structure Shape (L : Space →L[ℝ] Space) (u w v : Space) (μ k l : ℝ) : Prop where
  axes : Axes u w v
  nz : μ ≠ 0
  pos : 0 < k
  small : k < 1/2
  large : 1/2 < l
  sum : k+l = 1
  first : L u = μ • u
  second : L w = (-μ*k) • w
  third : L v = (-μ*l) • v

private theorem fractions {b c : ℝ} (axes : Axes u w v)
    (hu : L u = μ • u) (hw : L w = b • w) (hv : L v = c • v)
    (sum : μ + b + c = 0) (sign : c < b ∧ b < 0 ∨ 0 < b ∧ b < c) :
    ∃ k l, Shape L u w v μ k l := by
  have nz : μ ≠ 0 := by rcases sign with a|a <;> intro h <;> linarith
  refine ⟨-b/μ,-c/μ,axes,nz,?_,?_,?_,?_,hu,?_,?_⟩
  · rcases sign with a|a
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  · rcases sign with a|a
    · exact (div_lt_iff₀ (show 0 < μ by linarith)).mpr (by linarith)
    · exact (div_lt_iff_of_neg (show μ < 0 by linarith)).mpr (by linarith)
  · rcases sign with a|a
    · exact (lt_div_iff₀ (show 0 < μ by linarith)).mpr (by linarith)
    · exact (lt_div_iff_of_neg (show μ < 0 by linarith)).mpr (by linarith)
  · field_simp
    linarith
  · rw [hw,show -μ * (-b/μ) = b by field_simp]
  · rw [hv,show -μ * (-c/μ) = c by field_simp]

private theorem repeat_test {D : Space →ₗ[ℝ] Space} {a : Fin 3 → ℝ}
    {E : OrthonormalBasis (Fin 3) ℝ Space} (eig : ∀ i, D (E i) = a i • E i)
    (eq : a 1 = a 0 ∨ a 1 = a 2) : test D = 0 := by
  have rel : D.comp D = (a 0+a 2) • D + (-(a 0*a 2)) • LinearMap.id := by
    refine E.toBasis.ext fun i => ?_
    change D (D (E i)) = (a 0+a 2) • D (E i) + (-(a 0*a 2)) • E i
    rw [eig,map_smul,eig]
    have val : a i = a 0 ∨ a i = a 2 := by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
      · exact .inl rfl
      · exact eq
      · exact .inr rfl
    rcases val with h|h <;> rw [h] <;> module
  exact quadratic (a := a 0+a 2) (b := -(a 0*a 2)) fun z => DFunLike.congr_fun rel z

theorem shape {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
    (reg : Nondegenerate p q x) (nz : test (linear p q x) ≠ 0) :
    ∃ u w v μ k l, Shape (linear p q x) u w v μ k l := by
  let D := (linear p q x).toLinearMap
  have sym : D.IsSymmetric := symmetric_fderiv_field reg.1.1 q
  have dim : Module.finrank ℝ Space = 3 := by simp [Space]
  let a := sym.eigenvalues dim
  let E := sym.eigenvectorBasis dim
  have eig (i : Fin 3) : D (E i) = a i • E i := sym.apply_eigenvectorBasis dim i
  have sum : a 0 + a 1 + a 2 = 0 := by
    have tr : LinearMap.trace ℝ Space D = 0 := trace_fderiv_field reg.1.1 q
    rw [sym.trace_eq_sum_eigenvalues dim,Fin.sum_univ_three] at tr
    exact tr
  have ne : ¬(a 1 = a 0 ∨ a 1 = a 2) := fun e => nz (repeat_test eig e)
  have order : Antitone a := sym.eigenvalues_antitone dim
  have ab : a 1 < a 0 := (order (by decide : (0:Fin 3) ≤ 1)).lt_of_ne (not_or.mp ne).1
  have bc : a 2 < a 1 := (order (by decide : (1:Fin 3) ≤ 2)).lt_of_ne (Ne.symm (not_or.mp ne).2)
  have mid : a 1 ≠ 0 := by
    intro e
    have z : E 1 = 0 := reg.2.1 (show D (E 1) = D 0 by rw [eig,e,zero_smul,map_zero])
    simpa [z] using E.norm_eq_one 1
  have ort := orthonormal_iff_ite.mp E.orthonormal
  rcases mid.lt_or_gt with neg|pos
  · refine ⟨E 0,E 1,E 2,a 0,fractions ?_ (eig 0) (eig 1) (eig 2) sum (.inl ⟨bc,neg⟩)⟩
    constructor <;> first | exact E.norm_eq_one _ | rw [ort,if_neg (by decide)]
  · refine ⟨E 2,E 1,E 0,a 2,fractions ?_ (eig 2) (eig 1) (eig 0) ?_ (.inr ⟨pos,ab⟩)⟩
    · constructor <;> first | exact E.norm_eq_one _ | rw [ort,if_neg (by decide)]
    · linarith

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainSpectrum
