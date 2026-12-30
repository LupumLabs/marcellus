import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentCount
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentFrame
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSpectrum

/-! # The exterior field of a long annulus

Suppress the near strengths and move the corresponding zero labels away from
the centre. The remaining ordinary Coulomb field gives exactly the exterior
slope, centre datum and linear matrix used in the Laurent test. All statements
are independent of the locations of the zero labels, subject to clearance.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusOuter

open HeightLaurentWeight HeightLaurentSum HeightLaurentCone HeightMomentFrame
open Electrostatics Conditioned BranchCone BranchChartPlane Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {p r : Fin n → Space} {q w : Fin n → ℝ} {c : Space}
  {U T β : ℝ} {D : Space →L[ℝ] Space}

structure Mask (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (U : ℝ)
    (r : Fin n → Space) (w : Fin n → ℝ) : Prop where
  off : ∀ i, c ≠ r i
  zero : ∀ i, dist c (p i) ≤ U/1024 → w i = 0
  same : ∀ i, ¬ dist c (p i) ≤ U/1024 → r i = p i ∧ w i = q i

theorem Mask.slope_eq (h : Mask p q c U r w) : exterior p q c U = slope r w c := by
  apply sum_congr rfl
  intro i _
  rw [outerWeight]
  split
  · rename_i near
    simp [h.zero i near]
  rename_i far
  rw [(h.same i far).1,(h.same i far).2]

theorem Mask.field_eq (h : Mask p q c U r w) (j : Fin 3) :
    datum p q c U j = field r w c j := by
  simp only [datum,field,weight,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul]
  apply sum_congr rfl
  intro i _
  rw [center]
  split
  · rename_i near
    simp [h.zero i near]
  rename_i far
  rw [(h.same i far).1,(h.same i far).2,HeightLaurentSecant.field,dist_eq_norm]
  ring

def unit (k : Fin 3) : Space := EuclideanSpace.single k 1

theorem Mask.linear_eq (h : Mask p q c U r w) (j k : Fin 3) :
    linear p q c U j k = fderiv ℝ (field r w) c (unit k) j := by
  rw [linear,Matrix.of_apply,fderiv_field h.off,jacobian_apply,WithLp.ofLp_sum,Finset.sum_apply]
  apply sum_congr rfl
  intro i _
  rw [coeff]
  split
  · rename_i near
    simp [h.zero i near]
  rename_i far
  have nz := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (h.off i))
  rw [(h.same i far).1] at nz
  rw [(h.same i far).1,(h.same i far).2,HeightLaurentSecant.base,dist_eq_norm]
  by_cases e : j = k <;>
    simp only [e, if_true, if_false, unit, NormedSpace.normalize, EuclideanSpace.inner_single_right,
      PiLp.single_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, conj_trivial, one_mul] <;>
    field_simp

theorem Mask.rotate (h : Mask p q c U r w) (A : Frame) :
    Mask (A ∘ p) q (A c) U (A ∘ r) w := by
  refine ⟨fun i => A.injective.ne (h.off i),?_,?_⟩
  · simpa only [Function.comp_apply,A.isometry.dist_eq] using h.zero
  simpa only [Function.comp_apply,A.isometry.dist_eq,A.injective.eq_iff] using h.same

structure Regime (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (U T β : ℝ)
    (r : Fin n → Space) (w : Fin n → ℝ) (L : ℕ) : Prop extends Mask p q c U r w where
  up : 0 < U
  tp : 0 < T
  bp : 0 < β
  tiny : 128*β ≤ 1
  price : 2^26*β*(2:ℝ)^L ≤ 1
  positive : 0 < slope r w c
  far : ∀ i, T ≤ β*dist c (r i)
  weak : interior p q c U ≤ β * slope r w c
  small : ‖field r w c‖ ≤ β * U * slope r w c

theorem Regime.rotate (h : Regime p q c U T β r w L) (A : Frame) :
    Regime (A ∘ p) q (A c) U T β (A ∘ r) w L := by
  have eq : field (A ∘ r) w (A c) = A (field r w c) := by
    simp only [field,weight,Function.comp_apply,A.isometry.dist_eq,map_sum,map_smul,map_sub]
  refine ⟨h.toMask.rotate A,h.up,h.tp,h.bp,h.tiny,h.price,?_,?_,?_,?_⟩
  · rw [slope_eq]
    exact h.positive
  · simpa only [Function.comp_apply,A.isometry.dist_eq] using h.far
  · simpa only [HeightLaurentWeight.interior,innerWeight,Function.comp_apply,A.isometry.dist_eq,
      slope_eq] using h.weak
  rw [eq,A.norm_map,slope_eq]
  exact h.small

def matrix (D : Space →L[ℝ] Space) : HeightMomentSecant.Mat :=
  Matrix.of fun j k => D (unit k) j

theorem rows (h : Mask p q c U r w) (inv : Inverse r w c axis L D) {j : Fin 3}
    (nj : j ≠ 0) (k : Fin 3) :
    ∑ l, matrix D j l * linear p q c U l k = if j = k then 1 else 0 := by
  have eq (v : Space) : ∑ l, v l • unit l = v := by
    ext j
    simp [WithLp.ofLp_sum,Finset.sum_apply,unit,Pi.single_apply]
  let v := fderiv ℝ (field r w) c (unit k)
  have app : (∑ l, matrix D j l * linear p q c U l k) = D v j := by
    conv_rhs => rw [← eq v,map_sum]
    simp only [matrix,Matrix.of_apply,h.linear_eq,WithLp.ofLp_sum,Finset.sum_apply,map_smul,
      PiLp.smul_apply,smul_eq_mul,mul_comm,v]
  rw [app,show D v = _ from inv.left _]
  simp [perp,HeightMomentFrame.axis,nj,unit]

theorem Regime.control (h : Regime p q c U T β r w L) (inv : Inverse r w c axis L D) :
    Control p q c U T β (2^L) (matrix D) := by
  refine ⟨h.toMask.slope_eq.symm ▸ h.positive,h.bp.le,h.tiny,h.price,?_,?_,?_,?_,?_,?_⟩
  · intro i far
    rw [← (h.same i far).1]
    exact h.far i
  · rw [h.toMask.slope_eq]
    exact h.weak
  · intro j
    rw [h.toMask.field_eq,h.toMask.slope_eq,← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans h.small
  · intro j _ k
    rw [matrix,Matrix.of_apply,h.toMask.slope_eq,← Real.norm_eq_abs,mul_comm]
    exact (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ _) h.positive.le).trans
      ((inv.bound (unit k)).trans_eq (by simp [unit]))
  · intro j nj
    rw [coupling,rows h.toMask inv nj,if_neg nj]
    norm_num
  exact fun j nj k _ => rows h.toMask inv nj k

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusOuter
