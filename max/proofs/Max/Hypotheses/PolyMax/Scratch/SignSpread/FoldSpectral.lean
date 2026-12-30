import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldThree
import Max.Hypotheses.PolyMax.Resolution.BranchSpectrum

/-! # The physical transverse test collapses to a single operator norm

Even at higher degeneracy, a singular symmetric trace-free three-dimensional
operator has spectrum (r,0,−r) with r equal to the operator norm. Its action
on the orthogonal complement of the middle eigenvector is a scaled isometry.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldSpectral

open Electrostatics Challenge Folds EventPhysical EventZeros FoldSection

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace

abbrev Axes := OrthonormalBasis (Fin 3) ℝ Space

structure Frame (D : Space →L[ℝ] Space) (E : Axes) : Prop where
  top : D (E 0) = ‖D‖ • E 0
  mid : D (E 1) = 0
  bot : D (E 2) = -‖D‖ • E 2
  stretch : ∀ w, ⟪E 1,w⟫ = 0 → ‖D w‖ = ‖D‖ * ‖w‖

theorem frame {D : Space →L[ℝ] Space} (sym : D.toLinearMap.IsSymmetric)
    (tr : LinearMap.trace ℝ Space D.toLinearMap = 0) (bad : ¬ Function.Bijective D) :
    ∃ E, Frame D E := by
  have dim : Module.finrank ℝ Space = 3 := by simp [Space]
  let a := sym.eigenvalues dim
  let E := sym.eigenvectorBasis dim
  have eigen (i : Fin 3) : D (E i) = a i • E i := sym.apply_eigenvectorBasis dim i
  have total : a 0 + a 1 + a 2 = 0 := by
    rw [sym.trace_eq_sum_eigenvalues dim,Fin.sum_univ_three] at tr
    exact tr
  have order : Antitone a := sym.eigenvalues_antitone dim
  have l := order (show (0 : Fin 3) ≤ 1 by decide)
  have r := order (show (1 : Fin 3) ≤ 2 by decide)
  have zero : LinearMap.det D.toLinearMap = 0 := by
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot,Ne,LinearMap.ker_eq_bot]
    exact fun h => bad ⟨h,(LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp h⟩
  have z : a 0 = 0 ∨ a 1 = 0 ∨ a 2 = 0 := by
    simpa only [sym.det_eq_prod_eigenvalues dim,Fin.prod_univ_three,
      RCLike.ofReal_real_eq_id,id_eq,mul_eq_zero,or_assoc] using zero
  have m : a 1 = 0 := by rcases z with h | h | h <;> linarith
  have s : a 2 = -a 0 := by linarith
  have pos : 0 ≤ a 0 := by linarith
  have project (v : Space) (i : Fin 3) : ‖⟪E i,D v⟫‖ = |a i| * ‖⟪E i,v⟫‖ := by
    change ‖⟪E i,D.toLinearMap v⟫‖ = _
    rw [← sym (E i) v,ContinuousLinearMap.coe_coe,eigen,real_inner_smul_left,norm_mul,
      Real.norm_eq_abs (a i)]
  have law (v : Space) : ‖D v‖^2 + (a 0 * ‖⟪E 1,v⟫‖)^2 = (a 0 * ‖v‖)^2 := by
    rw [← E.sum_sq_norm_inner_right (D v),mul_pow (a 0) ‖v‖,
      ← E.sum_sq_norm_inner_right v,Fin.sum_univ_three,Fin.sum_univ_three]
    simp only [project,m,s,abs_neg,abs_zero,abs_of_nonneg pos]
    ring
  have eq : ‖D‖ = a 0 := by
    apply le_antisymm
    · refine D.opNorm_le_bound pos fun v => ?_
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (law v)
    simpa only [eigen,norm_smul,Real.norm_eq_abs,abs_of_nonneg pos,E.norm_eq_one,mul_one]
      using D.le_opNorm (E 0)
  refine ⟨E,?_,?_,?_,?_⟩
  · rw [eigen,eq]
  · rw [eigen,m,zero_smul]
  · rw [eigen,s,eq]
  intro w perp
  rw [eq,← sq_eq_sq₀ (norm_nonneg _) (by positivity)]
  simpa [perp] using law w

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n} {x : Space}

theorem at_event (z : Vanishing p q i x) :
    ∃ E, Frame (fderiv ℝ (field p (adjusted p q i x)) x) E ∧
      Critical (height p q i x) x (E 1) := by
  obtain ⟨E,h⟩ := frame (symmetric_fderiv_field z.1 (adjusted p q i x))
    (trace_fderiv_field z.1 _) ((EventZeros.singular z.1).mp z.2.2)
  refine ⟨E,h,(characterize.mp z).1,by rw [E.norm_eq_one,one_pow],?_⟩
  rw [FoldSection.shifted]
  simpa only [fderiv_field z.1] using h.mid

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldSpectral
