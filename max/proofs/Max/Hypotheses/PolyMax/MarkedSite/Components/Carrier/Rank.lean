import Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier.Equation

/-! # A contact gives two independent real conditions

A nonzero real null form can have at most one real site in its zero set.
Consequently a complex null contact at two or more sites cannot be
projectively real. No affine spanning assumption on the array is needed.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier

open Module
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {κ : Type*} [Fintype κ] {e : OrthonormalBasis κ ℝ Space}
  {r : Key κ → ℂ} {x y : Space}

private theorem diagonal (e : OrthonormalBasis κ ℝ Space)
    {a b : ℝ} {t : κ → ℝ} (null : a*b = ∑ k, t k ^ 2)
    (hit : a * ‖x‖^2 + b - 2 * ∑ k, t k * ⟪e k,x⟫ = 0) :
    ∀ k, t k = a * ⟪e k,x⟫ := by
  have norm : ∑ k, ⟪e k,x⟫ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,← e.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm x,sq]
  have sum : ∑ k, (t k - a * ⟪e k,x⟫)^2 = 0 := by
    simp_rw [sub_sq,mul_pow,show ∀ k, 2 * t k * (a * ⟪e k,x⟫) =
      2 * a * (t k * ⟪e k,x⟫) from fun k => by ring]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      ← Finset.mul_sum,norm,← null]
    linear_combination a * hit
  intro k
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero
    ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp sum k (Finset.mem_univ k)))

private theorem nonreal (nr : r ≠ 0) (null : Null r)
    (xy : x ≠ y) (hx : gap e r x = 0) (hy : gap e r y = 0)
    {u : ℂ} (t : Key κ → ℝ) (eq : ∀ k, r k = (t k : ℂ) * u) : False := by
  have ne : u ≠ 0 := fun h => nr (by ext1 k; rw [eq,h,mul_zero]; rfl)
  have cone : t none * t (some none) = ∑ k, t (some (some k)) ^ 2 := by
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ (pow_ne_zero 2 ne)
    unfold Null at null
    simp_rw [eq,mul_pow] at null
    rw [← Finset.sum_mul] at null
    rw [Complex.ofReal_mul,Complex.ofReal_sum]
    simp_rw [Complex.ofReal_pow]
    rw [← null]
    ring
  have hit (z : Space) (hz : gap e r z = 0) :
      t none * ‖z‖^2 + t (some none) - 2 * ∑ k, t (some (some k)) * ⟪e k,z⟫ = 0 := by
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ ne
    unfold gap at hz
    simp_rw [eq,mul_assoc,mul_comm u (⟪e _,z⟫ : ℂ),← mul_assoc _ (⟪e _,z⟫ : ℂ) u] at hz
    rw [← Finset.sum_mul,Complex.ofReal_pow] at hz
    push_cast
    linear_combination hz
  have all (z) (hz : gap e r z = 0) :
      ∀ k, t (some (some k)) = t none * ⟪e k,z⟫ :=
    diagonal e (t := fun k => t (some (some k))) cone (hit _ hz)
  have hn : t none ≠ 0 := by
    intro zero
    have k (s) : t (some (some s)) = 0 := by rw [all _ hx,zero,zero_mul]
    have b : t (some none) = 0 := by simpa [zero,k] using hit x hx
    apply nr
    funext s
    rcases s with _ | (_ | i) <;> simp [eq,zero,b,k]
  have same (k) : ⟪e k,x⟫ = ⟪e k,y⟫ :=
    mul_left_cancel₀ hn (((all x hx) k).symm.trans (all y hy k))
  exact xy ((e.sum_repr' x).symm.trans (by simp_rw [same]; exact e.sum_repr' _))

/-- A contact at two different sites cuts out a real subspace of
dimension at most three in the space of equations. -/
theorem rank_le (nr : r ≠ 0) (null : Null r)
    (xy : x ≠ y) (hx : gap e r x = 0) (hy : gap e r y = 0) :
    finrank ℝ (LinearMap.ker (pairing e r)) ≤ 3 := by
  have total := (pairing e r).finrank_range_add_finrank_ker
  rw [show finrank ℝ Form = 5 by simp [Form,finrank_prod,Space]] at total
  by_contra high
  have low : finrank ℝ (LinearMap.range (pairing e r)) ≤ 1 := by omega
  obtain ⟨u,all⟩ := finrank_le_one_iff.mp low
  choose t eq using fun k => all ⟨r k,coordinate_mem e r k⟩
  exact nonreal nr null xy hx hy (u := u.val) t fun k =>
    by simpa only [Submodule.coe_smul_of_tower,Complex.real_smul] using
      congrArg Subtype.val (eq k).symm

end
end Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier
