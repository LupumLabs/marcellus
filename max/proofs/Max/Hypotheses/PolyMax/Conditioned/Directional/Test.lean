import Max.Hypotheses.PolyMax.Conditioned.Directional.Block
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! # The signed directional test at a regular root

Compare every projected field on a small physical ball with the slope
of the same projection at the root. In particular the large absolute
weights of nearly cancelling sources need not enter the comparison.
-/

namespace Max.Hypotheses.PolyMax.Conditioned.Directional

open Electrostatics
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n a k L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x y : Space} {r t : ℝ}

/-- The signed directional inequality in a ball of relative radius
`1/2^(a+6)`. The root's inverse derivative may be arbitrarily anisotropic. -/
structure Test (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (r : ℝ) (a k : ℕ) : Prop where
  regular : Nondegenerate p q x
  pos : 0 < r
  clear : ∀ i, r/2 ≤ dist x (p i)
  le : a ≤ k
  small : ∀ (b : Space →L[ℝ] ℝ) (y : Space), dist y x ≤ r/2^(a+6) →
    |b (field p q y)| ≤ 2^k * r * ‖b.comp (fderiv ℝ (field p q) x)‖

/-- A smaller radius used to test outwardness in the inverse derivative
coordinates. The factor three in the exponent accounts for the field
bound and the two powers of inverse radius in the Taylor error. -/
def size (r : ℝ) (k : ℕ) := r / 2^(3*k+42)

theorem size_pos (hr : 0 < r) (k : ℕ) : 0 < size r k := by unfold size; positivity

theorem size_small (hr : 0 < r) (k : ℕ) : size r k ≤ r/64 := by
  have le : (2:ℝ)^6 ≤ 2^(3*k+42) := pow_le_pow_right₀ (by norm_num) (by omega)
  exact div_le_div_of_nonneg_left hr.le (by norm_num) (by norm_num at le; exact le)

/-- Combined precision cost. Enlarging a tiny observation ball costs
132 bits per site and octave. The output loss is paid only once. -/
def cost (n a k : ℕ) := k + 132*n*a

theorem cost_add (n a k L : ℕ) : cost n (a+L) (k+L) = cost n a k + cost n L L := by
  unfold cost
  ring

namespace Test

def inverse (h : Test p q x r a k) : Space ≃L[ℝ] Space :=
  (ContinuousLinearEquiv.ofBijective (fderiv ℝ (field p q) x)
    (LinearMap.ker_eq_bot.mpr h.regular.2.1) (LinearMap.range_eq_top.mpr h.regular.2.2)).symm

theorem inverse_apply (h : Test p q x r a k) (v : Space) :
    h.inverse (fderiv ℝ (field p q) x v) = v := h.inverse.apply_symm_apply v

/-- Change from the true clearance to any comparable working radius. -/
theorem adjust (h : Test p q x r a k) (ht : 0 < t) (clear : ∀ i, t/2 ≤ dist x (p i))
    (a₀ : t ≤ (2:ℝ)^L * r) (b : r ≤ (2:ℝ)^L * t) : Test p q x t (a+L) (k+L) := by
  refine ⟨h.regular,ht,clear,Nat.add_le_add_right h.le _,fun l y hy => ?_⟩
  have hr := h.pos
  have e : t / 2^(a+L+6) ≤ r / 2^(a+6) := by
    rw [show a+L+6 = L+(a+6) by omega,pow_add]
    field_simp
    exact a₀
  refine (h.small l y (hy.trans e)).trans ?_
  rw [pow_add, mul_assoc ((2:ℝ)^k) (2^L) t]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (2:ℝ)^k)) (norm_nonneg (l.comp (fderiv ℝ (field p q) x)))

theorem unit (h : Test p q x r a k) (b : Space →L[ℝ] ℝ) (hb : ‖b‖ ≤ 1) :
    Bound p q (b.comp h.inverse.toContinuousLinearMap) x (r / 2^(a+6)) k r := by
  intro y hy
  have eq : (b.comp h.inverse.toContinuousLinearMap).comp (fderiv ℝ (field p q) x) = b := by
    ext v
    exact congrArg b (h.inverse_apply v)
  refine (h.small _ y hy).trans ?_
  have hr := h.pos
  rw [eq]
  exact mul_le_of_le_one_right (by positivity) hb

theorem grow (h : Test p q x r a k) (b : Space →L[ℝ] ℝ) (hb : ‖b‖ ≤ 1) :
    Bound p q (b.comp h.inverse.toContinuousLinearMap) x (r / 64) (k+132*n*a) r := by
  have hr := h.pos
  apply Bound.grow (by positivity) (fun i => by linarith [h.clear i]) a
  rw [div_div,mul_comm (64:ℝ),show (64:ℝ) = 2^6 by norm_num,← pow_add]
  exact h.unit b hb

private theorem small_radius (hr : 0 < r) (k : ℕ) : r/2^(k+6) ≤ r/64 := by
  have a : (2:ℝ)^6 ≤ 2^(k+6) := pow_le_pow_right₀ (by norm_num) (by omega)
  exact div_le_div_of_nonneg_left hr.le (by norm_num) (by norm_num at a; exact a)

private theorem relative {l : ℝ} (hr : 0 < r) (hl : 0 ≤ l) (hy : l ≤ 2*size r k) :
    l ≤ r/2^(k+6)/2 ∧ (2048 * l / (r/2^(k+6)))^2 * (2^k * r) ≤ l / 8 := by
  have eq : (2048 * l / (r/2^(k+6)))^2 * (2^k * r) = l * (l * 2^(3*k+34)/r) := by
    rw [pow_add, pow_add (2:ℝ) (3*k), Nat.mul_comm 3 k,pow_mul]
    field_simp
    ring
  constructor
  · have a : (2:ℝ)^(k+6+2) ≤ 2^(3*k+42) := pow_le_pow_right₀ (by norm_num) (by omega)
    refine hy.trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hr.le
      (by positivity) a) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
    rw [pow_add _ _ 2]
    field_simp
  rw [eq,show l/8 = l * (1/8) by ring]
  apply mul_le_mul_of_nonneg_left _ hl
  apply (div_le_iff₀ hr).mpr
  refine (mul_le_mul_of_nonneg_right hy (by positivity)).trans ?_
  unfold size
  rw [show 3*k+42 = 3*k+34+8 by omega,pow_add _ _ 8]
  field_simp
  norm_num

/-- Error of the true field from its linearization after normalization. -/
theorem linear (h : Test p q x r a k) (hy : dist x y ≤ 2*size r k) :
    ‖h.inverse (field p q y) - (y-x)‖ ≤ dist x y / 8 := by
  have hr := h.pos
  have eq : ‖y - x‖ = dist x y := by rw [dist_comm,dist_eq_norm]
  obtain ⟨a₁,d⟩ := relative hr dist_nonneg hy
  obtain ⟨b,hb,norm⟩ := exists_dual_vector'' ℝ (h.inverse (field p q y) - (y-x))
  let l := b.comp h.inverse.toContinuousLinearMap
  have near (z : Space) (hz : dist x z ≤ r/2^(k+6)) : ∀ i, z ≠ p i := by
    rintro i rfl
    linarith [h.clear i, small_radius hr k]
  have e := error (x := x) (analyticAt_field h.regular.1.1 q).contDiffAt l
    (by positivity : 0 < r/2^(k+6)) 2 (by decide)
    (fun z hz => field_harmonic q l (near z hz))
    (fun z hz => h.unit b hb z ((dist_comm z x).le.trans (hz.trans
      (div_le_div_of_nonneg_left hr.le (by positivity) (pow_le_pow_right₀ (by norm_num)
        (Nat.add_le_add_right h.le 6))))))
    (v := y-x) (by rwa [eq])
  have id : approx (field p q) x 2 (y-x) = fderiv ℝ (field p q) x (y-x) := by
    simp [approx,Finset.sum_range_succ,iteratedFDeriv_zero_apply,
      iteratedFDeriv_one_apply,h.regular.1.2]
  rw [add_sub_cancel,id,eq] at e
  have f := e.trans d
  change |b (h.inverse (field p q y - fderiv ℝ (field p q) x (y-x)))| ≤ _ at f
  rw [map_sub,h.inverse_apply,norm] at f
  exact (le_abs_self _).trans f

theorem exclusion (h : Test p q x r a k) (hy : dist x y ≤ 2*size r k)
    (zero : field p q y = 0) : y = x := by
  have a := h.linear hy
  rw [zero,map_zero,zero_sub,norm_neg,← dist_eq_norm,dist_comm] at a
  exact (dist_eq_zero.mp (by linarith [dist_nonneg (x := x) (y := y)] : dist x y = 0)).symm

end Test
end
end Max.Hypotheses.PolyMax.Conditioned.Directional
