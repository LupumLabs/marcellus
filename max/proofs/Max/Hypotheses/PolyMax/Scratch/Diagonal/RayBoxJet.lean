import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBox

/-! # Reconstructing a first jet with the same seven rows throughout the box

The derivative error can factor through the common map D differently
at each point. A constant error vector is encoded by the difference
between the shifted and unshifted first scalar coordinate.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBoxJet

open Electrostatics RayJet RayBox RayAdjugate Finset
set_option autoImplicit false
noncomputable section

variable {M : RayBox.Box} {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space} {E : End}

def coefficients (C : Chart M) (E : End) (u : Space) : Slot → Space
  | none => u
  | some (.inl i) => basis i
  | some (.inr i) => E (basis i) - C.a i • basis i - if i = 0 then u else 0

theorem restore (C : Chart M) (E : End) (u z : Space) :
    ∑ i, eval (rows C i) z • coefficients C E u i =
      model M z + E (coord M z) + M.h • u := by
  have basis_sum (v : Space) : ∑ i, v i • basis i = v := by
    ext i
    simp [basis,Pi.single_apply]
  have map_sum (v : Space) : ∑ i, v i • E (basis i) = E v := by
    simp_rw [← _root_.map_smul,← _root_.map_sum,basis_sum]
  rw [Fintype.sum_option,Fintype.sum_sum_type]
  simp only [rows,coefficients,C.offset,C.project,add_smul,mul_smul,smul_sub,
    show ∀ i, eval ⟨(EuclideanSpace.proj i).comp M.D,M.c⟩ z = coord M z i by intro; rfl,
    sum_add_distrib,sum_sub_distrib,basis_sum,map_sum]
  simp only [smul_ite,smul_zero,sum_ite_eq',mem_univ,if_true]
  simp_rw [smul_comm (C.a _) (coord M z _)]
  abel

def remainder (M : RayBox.Box) (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (E : End) :=
  M.h⁻¹ • (field p q x - model M x - E (coord M x))

theorem fits (C : Chart M)
    (err : ∀ v, fderiv ℝ (field p q) x v = M.J v + E (M.D v)) :
    Fits (rows C) (coefficients C E (remainder M p q x E)) p q x := by
  intro z
  rw [restore,err,remainder,smul_inv_smul₀ M.pos.ne',model,model,coord,coord]
  rw [show z-M.c = z-x + (x-M.c) by abel]
  simp only [_root_.map_add]
  abel

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBoxJet
