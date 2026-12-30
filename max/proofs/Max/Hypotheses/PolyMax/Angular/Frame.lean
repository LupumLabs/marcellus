import Max.Hypotheses.PolyMax.Angular.Mean

/-! # Angular coordinates around a unit ray -/

namespace Max.Hypotheses.PolyMax.Angular

open Complex
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section

structure Frame where
  u : Space
  v : Space
  w : Space
  nu : ‖u‖ = 1
  nv : ‖v‖ = 1
  nw : ‖w‖ = 1
  uv : ⟪u,v⟫ = 0
  uw : ⟪u,w⟫ = 0
  vw : ⟪v,w⟫ = 0

namespace Frame

def ofBasis (B : OrthonormalBasis (Fin 3) ℝ Space) : Frame where
  u := B 0
  v := B 1
  w := B 2
  nu := B.norm_eq_one _
  nv := B.norm_eq_one _
  nw := B.norm_eq_one _
  uv := B.orthonormal.inner_eq_zero (by decide)
  uw := B.orthonormal.inner_eq_zero (by decide)
  vw := B.orthonormal.inner_eq_zero (by decide)

theorem through {d : Space} (h : ‖d‖ = 1) : ∃ F : Frame, F.u = d := by
  have orth : Orthonormal ℝ (({0} : Set (Fin 3)).restrict fun _ => d) := by
    constructor
    · exact fun _ => h
    · intro i j ne
      exact (ne (Subsingleton.elim _ _)).elim
  obtain ⟨B,hB⟩ := orth.exists_orthonormalBasis_extension_of_card_eq (by simp [Space])
  exact ⟨ofBasis B,hB 0 rfl⟩

theorem through_pair (z : NullDirection) (h : ‖z.u‖ = 1) :
    ∃ F : Frame, F.u = z.u ∧ F.v = z.v := by
  let A : Fin 3 → Space := fun i => if i = 0 then z.u else z.v
  have orth : Orthonormal ℝ (({0,1} : Set (Fin 3)).restrict A) := by
    constructor
    · intro i
      dsimp [A, Set.restrict]
      split
      · exact h
      · exact z.equal_norm.symm.trans h
    · rintro ⟨i,hi⟩ ⟨j,hj⟩ ne
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact (ne rfl).elim
      · exact z.orthogonal
      · exact (real_inner_comm ..).trans z.orthogonal
      · exact (ne rfl).elim
  obtain ⟨B,hB⟩ := orth.exists_orthonormalBasis_extension_of_card_eq (by simp [Space])
  exact ⟨ofBasis B,hB 0 (by simp),hB 1 (by simp)⟩

variable (F : Frame)

theorem parseval (y : Space) :
    ⟪F.u,y⟫^2 + ⟪F.v,y⟫^2 + ⟪F.w,y⟫^2 = ‖y‖^2 := by
  let A : Fin 3 → Space := ![F.u,F.v,F.w]
  have orth : Orthonormal ℝ (Set.univ.restrict A) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i,_⟩ ⟨j,_⟩
    have t := (real_inner_comm F.u F.v).trans F.uv
    have s := (real_inner_comm F.u F.w).trans F.uw
    have r := (real_inner_comm F.v F.w).trans F.vw
    fin_cases i <;> fin_cases j <;>
      simp [Set.restrict,A,F.nu,F.nv,F.nw,F.uv,F.uw,F.vw,t,s,r]
  obtain ⟨B,hB⟩ := orth.exists_orthonormalBasis_extension_of_card_eq (by simp [Space])
  have ha (i : Fin 3) := hB i (Set.mem_univ _)
  have s := B.sum_inner_mul_inner y y
  rw [Fin.sum_univ_three, ha,ha,ha,real_inner_comm (A 0) y,
    real_inner_comm (A 1) y, real_inner_comm (A 2) y,real_inner_self_eq_norm_sq] at s
  simpa only [sq] using! s

def transverse (ζ : ℂ) := ζ.re • F.v + ζ.im • F.w

theorem transverse_norm {ζ : ℂ} (hζ : ‖ζ‖ = 1) : ‖F.transverse ζ‖ = 1 := by
  have h := congrArg (fun t : ℝ => t^2) hζ
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq, transverse]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm F.v F.w, F.vw, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    F.nv,F.nw]
  change ‖ζ‖^2 = _ at h
  rw [Complex.sq_norm,Complex.normSq_apply] at h
  nlinarith

def null (ζ : ℂ) (hζ : ‖ζ‖ = 1) : NullDirection where
  u := F.u
  v := F.transverse ζ
  orthogonal := by simp [transverse,inner_add_right,real_inner_smul_right,F.uv,F.uw]
  equal_norm := F.nu.trans (F.transverse_norm hζ).symm

def proj (ζ : ℂ) : Space →L[ℝ] ℂ :=
  ofRealCLM.comp (innerSL ℝ F.u) + I • ofRealCLM.comp (innerSL ℝ (F.transverse ζ))

theorem proj_apply (ζ : ℂ) (y : Space) :
    F.proj ζ y = (⟪F.u,y⟫ : ℂ) + I * (ζ.re * (⟪F.v,y⟫ : ℂ) + ζ.im * (⟪F.w,y⟫ : ℂ)) := by
  simp [proj,transverse,mul_add]

end Frame
end
end Max.Hypotheses.PolyMax.Angular
