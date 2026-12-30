import Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier.Cut
import Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier.Form

/-! # One real equation in lifted coordinates

Complex point parameters act on the real vector space of sphere
equations. A sphere or plane cuts the projective lift by one
homogeneous linear polynomial.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier

open Module Set MvPolynomial
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {κ : Type*} [Fintype κ] (e : OrthonormalBasis κ ℝ Space)

def pairing (r : Key κ → ℂ) : Form →ₗ[ℝ] ℂ where
  toFun h := r none * h.2.2 + r (some none) * h.1 -
    2 * ∑ k, r (some (some k)) * (⟪e k,h.2.1⟫ : ℂ)
  map_add' h v := by
    simp only [Prod.fst_add,Prod.snd_add,inner_add_right,Complex.ofReal_add,mul_add,
      Finset.sum_add_distrib]
    ring
  map_smul' t h := by
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,real_inner_smul_right,
      RingHom.id_apply,Complex.real_smul,Complex.ofReal_mul]
    simp_rw [mul_left_comm (r (some (some _))) (t : ℂ)]
    rw [← Finset.mul_sum]
    ring

@[simp] theorem pairing_site (r : Key κ → ℂ) (x : Space) :
    pairing e r (site x) = gap e r x := by
  simp [pairing,site,gap]

theorem pairing_encode (x : Space) (h : Form) :
    pairing e (encode e (x,‖x‖^2)) h = (value x h : ℂ) := by
  simp only [pairing,LinearMap.coe_mk,AddHom.coe_mk,encode,one_mul,← Complex.ofReal_mul,
    ← Complex.ofReal_sum,e.sum_inner_mul_inner,value]
  rw [real_inner_comm x]
  push_cast
  ring

/-- The lifted equation is a closed homogeneous cut. -/
theorem equation (h : Form) : Cut {r | pairing e r h = 0} := by
  constructor
  · refine ⟨X none * C (h.2.2 : ℂ) + X (some none) * C (h.1 : ℂ) -
      2 * ∑ k, X (some (some k)) * C (⟪e k,h.2.1⟫ : ℂ),?_⟩
    intro r
    simp only [map_sub,map_add,map_mul,eval_X,eval_C,map_sum,map_ofNat]
    exact Iff.rfl
  · exact isClosed_eq (by simp only [pairing,LinearMap.coe_mk,AddHom.coe_mk]; fun_prop)
      continuous_const
  intro a _ r eq
  change pairing e r h = 0 at eq
  change pairing e (a • r) h = 0
  simp only [pairing,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,
    smul_eq_mul,mul_assoc,← Finset.mul_sum] at eq ⊢
  linear_combination a * eq

theorem coordinate_mem (r : Key κ → ℂ) (s : Key κ) :
    r s ∈ LinearMap.range (pairing e r) := by
  classical
  rcases s with _ | (_ | k)
  · exact ⟨(0,0,1),by simp [pairing]⟩
  · exact ⟨(1,0,0),by simp [pairing]⟩
  refine ⟨(0,(-1/2 : ℝ) • e k,0),?_⟩
  simp [pairing,real_inner_smul_right,orthonormal_iff_ite.mp e.orthonormal,apply_ite Complex.ofReal]
  ring

end
end Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier
