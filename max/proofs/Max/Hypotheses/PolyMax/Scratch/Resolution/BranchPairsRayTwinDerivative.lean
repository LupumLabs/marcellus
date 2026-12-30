import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinBalance

/-! # The complete derivative at both equilibrium points

At the root of height 1 the relative eigenvalues, in coordinate
order, are −1−a, a, 1 for a=(3−A)/(2A). The other root is also
nondegenerate, with positive first and negative second eigenvalue.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinDerivative

open Electrostatics BranchPairsRayTwinData BranchPairsRayTwinProfile BranchPairsRayTwinBalance

set_option autoImplicit false
noncomputable section


variable {A y : ℝ}

def diagonal (a b c : ℝ) (v : Space) : Space := !₂[a*v 0,b*v 1,c*v 2]

def unit (A y : ℝ) := 2 / (D y^5 * (A-y))

def across (A y : ℝ) := A*y^2-2*A+3*y

def normal (A y : ℝ) := A*(1+y^2)

theorem positive (lo : 0 < A) (hi : y < A) : 0 < unit A y ∧ 0 < normal A y := by
  have := dp y
  have := sub_pos.mpr hi
  unfold unit normal
  constructor <;> positivity

set_option maxHeartbeats 1500000 in
theorem formula (h : Range A) (yp : 0 < y) (hi : y < A)
    (r : Equilibrium (site A) (load A) (atY y)) (v : Space) :
    fderiv ℝ (field (site A) (load A)) (atY y) v =
      unit A y • diagonal (turn A y) (across A y) (normal A y) v := by
  have eq := (strength h yp hi).mp ((equilibrium_iff h yp hi).mp r)
  have cp : load A 2 = 2*y*(A-y)^2 / D y^3 := by
    have rp := dp y
    have sp := sub_pos.mpr hi
    field_simp at eq ⊢
    linarith only [eq]
  obtain ⟨a,b,c⟩ := lengths hi
  have rp := dp y
  have sp := sub_pos.mpr hi
  rw [fderiv_field r.1,jacobian_apply,Fin.sum_univ_three,a,b,c,cp,
    show load A 0 = 1 from rfl,show load A 1 = 1 from rfl]
  ext j
  fin_cases j <;>
    simp [diagonal,unit,across,normal,turn,site,atY,PiLp.inner_apply,
      Fin.sum_univ_three,mul_comm] <;> field_simp <;> rw [square] <;> ring

theorem regular {v : Space} (h : Range A) (r : Equilibrium (site A) (load A) v) :
    Nondegenerate (site A) (load A) v := by
  obtain ⟨b,hb,bt,cover⟩ := BranchPairsRayTwinBalance.all h
  have loc := locate h r
  have a : 0 < A := by linarith [h.lo]
  have nz : turn A (v 0) ≠ 0 ∧ across A (v 0) ≠ 0 := by
    rcases (cover v).mp r with rfl|rfl
    · change turn A b ≠ 0 ∧ across A b ≠ 0
      refine ⟨bt.ne',?_⟩
      unfold across
      have sq := mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ hb.2 hb.1.le (by decide : (2:ℕ) ≠ 0)) a
      linarith only [sq,h.lo,hb.2]
    change turn A 1 ≠ 0 ∧ across A 1 ≠ 0
    unfold turn across
    constructor <;> linarith [h.lo,h.hi]
  obtain ⟨up,np⟩ := positive a loc.ya
  let L := fderiv ℝ (field (site A) (load A)) v
  have mono : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro w hw
    have eq := formula h loc.yp loc.ya (BranchPairsRayTwinAxis.line h r ▸ r) w
    rw [← BranchPairsRayTwinAxis.line h r] at eq
    have d := (smul_eq_zero.mp (eq.symm.trans hw)).resolve_left up.ne'
    ext j
    have q := congrArg (fun z : Space => z j) d
    fin_cases j <;> simpa [diagonal,nz.1,nz.2,np.ne'] using q
  exact ⟨r,mono,(LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp mono⟩

def ratio (A : ℝ) := (3-A)/(2*A)

def gain (A : ℝ) := unit A 1 * normal A 1

theorem large (h : Range A) : 0 < gain A := by
  obtain ⟨u,n⟩ := positive (by linarith [h.lo] : 0 < A) (by linarith [h.lo] : 1 < A)
  exact mul_pos u n

theorem primary (h : Range A) : Equilibrium (site A) (load A) (atY 1) :=
  (equilibrium_iff h zero_lt_one (by linarith [h.lo])).mpr rfl

theorem tuned (h : Range A) (v : Space) :
    fderiv ℝ (field (site A) (load A)) (atY 1) v =
      gain A • diagonal (-1-ratio A) (ratio A) 1 v := by
  have ap : 0 < A := by linarith [h.lo]
  rw [formula h zero_lt_one (by linarith [h.lo]) (primary h),gain,mul_smul]
  congr 1
  ext i
  fin_cases i <;> simp [diagonal,turn,across,normal,ratio] <;> field_simp <;> ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinDerivative
