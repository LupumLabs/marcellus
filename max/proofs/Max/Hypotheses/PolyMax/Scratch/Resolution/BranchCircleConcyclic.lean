import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleDichotomy
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleSpan

/-! # A balanced quadruple lies on a circle

The first site belongs to the affine span of the other three by the
force and signed inverse-cube equations. The additional zero potential
forces it onto their circumcircle. Noncollinearity of the other three
is stable on an open neighborhood of the reference configuration.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleConcyclic

open Electrostatics AffineSubspace EuclideanGeometry Set Filter Topology
open BranchCircleData BranchCircleInverse BranchCircleApproach BranchCircleBalanced
set_option autoImplicit false
noncomputable section

variable {a : Data 4} {y : Space}

def triple (a : Data 4) (i : Fin 3) := a.1 i.succ

theorem near : ∀ᶠ a in 𝓝 reference, AffineIndependent ℝ (triple a) := by
  have s : Cospherical (range p) := by
    refine ⟨BranchCircleSites.origin 0 u,3/7,?_⟩
    rintro _ ⟨i,rfl⟩
    rw [dist_eq_norm]
    exact (BranchCircleSites.ring frame).radius i
  have ai : AffineIndependent ℝ (triple reference) :=
    s.affineIndependent (by rintro _ ⟨i,rfl⟩; exact mem_range_self i.succ)
      (fun _ _ h => Fin.succ_injective _ (distinct h))
  have ct : Continuous triple := by unfold triple; fun_prop
  exact ct.continuousAt.eventually (isOpen_setOf_affineIndependent.mem_nhds ai)

theorem live (h : Balanced a y) : weight a.1 a.2 y 0 ≠ 0 :=
  div_ne_zero h.active (pow_ne_zero _ (dist_ne_zero.mpr (h.root.1 _)))

theorem plane (h : Balanced a y) : Coplanar ℝ (range a.1) := by
  let T := ({a.1 1,a.1 2,a.1 3} : Set Space)
  have eq : range a.1 = insert (a.1 0) T := by
    ext x
    simp [T,Fin.exists_fin_succ,eq_comm]
  rw [eq]
  suffices a.1 0 ∈ affineSpan ℝ T from
    (coplanar_insert_iff_of_mem_affineSpan this).mpr (coplanar_triple ..)
  let w := weight a.1 a.2 y
  have total : ∑ i, w i = 0 := h.sum
  have balance : ∑ i, w i • (a.1 i - a.1 1) = 0 := by
    calc
      _ = (∑ i, w i) • (y-a.1 1) - field a.1 a.2 y := by
        rw [Finset.sum_smul,field,← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [← smul_sub,sub_sub_sub_cancel_left]
      _ = 0 := by rw [total,zero_smul,h.root.2,sub_zero]
  rw [Fin.sum_univ_four,sub_self,smul_zero,add_zero,add_assoc,add_eq_zero_iff_eq_neg] at balance
  have h1 : a.1 1 ∈ T := by simp [T]
  rw [← vsub_right_mem_direction_iff_mem (mem_affineSpan ℝ h1) (a.1 0),
    direction_affineSpan,vsub_eq_sub,← Submodule.smul_mem_iff _ (live h)]
  change w 0 • _ ∈ _
  rw [balance]
  exact Submodule.neg_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (by simp [T]) h1))
    (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (by simp [T]) h1)))

theorem circle (h : Balanced a y) (ai : AffineIndependent ℝ (triple a)) :
    Concyclic (range a.1) := by
  let s : Affine.Simplex ℝ Space 2 := ⟨triple a,ai⟩
  let c := s.circumcenter
  let r := s.circumradius
  have dist' (i : Fin 3) : dist (a.1 i.succ) c = r := s.dist_circumcenter_eq_circumradius i
  have h1 : dist (a.1 1) c = r := dist' 0
  have h2 : dist (a.1 2) c = r := dist' 1
  have h3 : dist (a.1 3) c = r := dist' 2
  have h0 : dist (a.1 0) c = r := by
    apply (sq_eq_sq₀ dist_nonneg (h1 ▸ dist_nonneg)).mp
    apply mul_left_cancel₀ (live h)
    have eq := vanish h c
    have sum : ∑ i, weight a.1 a.2 y i = 0 := h.sum
    rw [Fin.sum_univ_four] at sum eq
    simp only [← dist_eq_norm,dist_comm c,h1,h2,h3] at eq
    linarith only [eq,congrArg (fun z => z*r^2) sum]
  refine ⟨⟨c,r,?_⟩,plane h⟩
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleConcyclic
