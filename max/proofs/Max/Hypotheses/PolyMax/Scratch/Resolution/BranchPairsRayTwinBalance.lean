import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinAxis
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinProfile

/-! # From the scalar count to the physical three-site field

Squaring preserves the charge equation because all radii and
strengths are positive. The full zero set consists of the two
points on the axis, with no excluded equatorial or exterior case.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinBalance

open Electrostatics BranchPairsRayTwinData BranchPairsRayTwinProfile BranchPairsRayTwinAxis

set_option autoImplicit false
noncomputable section


variable {A y : ℝ}

def D (y : ℝ) := Real.sqrt (1+y^2)

theorem dp (y : ℝ) : 0 < D y := Real.sqrt_pos.mpr (by positivity)

theorem square (y : ℝ) : D y ^ 2 = 1+y^2 := Real.sq_sqrt (by positivity)

theorem lengths (hi : y < A) :
    dist (atY y) (site A 0) = D y ∧ dist (atY y) (site A 1) = D y ∧
    dist (atY y) (site A 2) = A-y := by
  constructor
  · rw [← sq_eq_sq₀ dist_nonneg (dp y).le,square,BranchPairsRayTwinData.sq]
    simp [atY,site,add_comm]
  constructor
  · rw [← sq_eq_sq₀ dist_nonneg (dp y).le,square,BranchPairsRayTwinData.sq]
    simp [atY,site,add_comm]
  rw [← sq_eq_sq₀ dist_nonneg (sub_nonneg.mpr hi.le),BranchPairsRayTwinData.sq]
  simp [atY,site]
  ring

theorem off (hi : y < A) (i : Fin 3) : atY y ≠ site A i := by
  obtain ⟨a,b,c⟩ := lengths hi
  apply dist_pos.mp
  fin_cases i
  · exact a.trans_gt (dp _)
  · exact b.trans_gt (dp _)
  exact c.trans_gt (sub_pos.mpr hi)

theorem at_axis (hi : y < A) :
    field (site A) (load A) (atY y) = atY (2*y/D y^3 - load A 2/(A-y)^2) := by
  obtain ⟨a,b,c⟩ := lengths hi
  have yp := dp y
  have ap := sub_pos.mpr hi
  ext j
  simp only [field,weight,Fin.sum_univ_three,a,b,c,PiLp.add_apply,PiLp.smul_apply,
    PiLp.sub_apply,smul_eq_mul]
  fin_cases j <;> simp [site,atY,load]
  field_simp
  ring

theorem strength (h : Range A) (yp : 0 < y) (hi : y < A) :
    value A y = value A 1 ↔ 2*y/D y^3 = load A 2/(A-y)^2 := by
  have rp := dp y
  have sp := sub_pos.mpr hi
  have a := pos h 2
  have b : load A 2 ^ 2 = value A 1 := by
    rw [one]
    change ((A-1)^2/Real.sqrt 2)^2 = _
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  rw [← sq_eq_sq₀ (show 0 ≤ 2*y/D y^3 by positivity)
    (show 0 ≤ load A 2/(A-y)^2 by positivity),← b,div_pow,div_pow]
  unfold value
  rw [mul_pow,← pow_mul,show 3*2 = 2*3 from rfl,pow_mul,square]
  field_simp
  ring_nf

theorem equilibrium_iff (h : Range A) (yp : 0 < y) (hi : y < A) :
    Equilibrium (site A) (load A) (atY y) ↔ value A y = value A 1 := by
  rw [Equilibrium,and_iff_right (off hi),at_axis hi,strength h yp hi]
  constructor
  · intro eq
    exact sub_eq_zero.mp (congrArg (fun z : Space => z 0) eq)
  intro eq
  ext j
  fin_cases j <;> simp [atY,eq]

theorem all (h : Range A) :
    ∃ y ∈ Set.Ioo (0:ℝ) (1/2), 0 < turn A y ∧
      ∀ v, Equilibrium (site A) (load A) v ↔ v = atY y ∨ v = atY 1 := by
  obtain ⟨y,hy,eq,slope,only⟩ := inventory h
  refine ⟨y,hy,slope,?_⟩
  intro v
  constructor
  · intro root
    have loc := locate h root
    have e := line h root
    have dot := (equilibrium_iff h loc.yp loc.ya).mp (e ▸ root)
    exact (only _ ⟨loc.yp,loc.ya⟩ dot).imp
      (fun a => e.trans (congrArg _ a)) (fun a => e.trans (congrArg _ a))
  rintro (rfl|rfl)
  · exact (equilibrium_iff h hy.1 (by linarith [hy.2,h.lo])).mpr eq
  exact (equilibrium_iff h zero_lt_one (by linarith [h.lo])).mpr rfl

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinBalance
