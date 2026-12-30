import Max.Hypotheses.PolyMax.Projective.Quadratic.Bound
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! # An isolated scalar level forces two moments one power higher -/

namespace Max.Hypotheses.PolyMax.Projective.Quadratic

open Filter Topology Finset

set_option autoImplicit false
noncomputable section

variable {q : ℝ × ℝ} {f : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ}

private theorem no_open_pair {g : ℝ × ℝ → ℝ} {M : ℝ × ℝ →L[ℝ] ℝ}
    (hf : HasStrictFDerivAt f L q) (hg : HasStrictFDerivAt g M q)
    (iso : ∀ᶠ p in 𝓝 q, f p = f q → p = q) :
    ¬ Function.Surjective (L.prod M) := by
  intro surj
  have eq := (hf.prodMk hg).map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr surj)
  have near : ∀ᶠ p : ℝ × ℝ in 𝓝 (f q,g q), p.1 = f q → p.2 = g q := by
    rw [← eq,eventually_map]
    exact iso.mono fun p h e => congrArg g (h e)
  have lim : Tendsto (fun u => (f q,u)) (𝓝[>] (g q)) (𝓝 (f q,g q)) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  obtain ⟨u,h,lt⟩ := ((lim.eventually near).and self_mem_nhdsWithin).exists
  exact (show g q < u from lt).ne (h rfl).symm

private theorem stationary (hf : HasStrictFDerivAt f L q)
    (iso : ∀ᶠ p in 𝓝 q, f p = f q → p = q) : L (1,0) = 0 ∧ L (0,1) = 0 := by
  have split (x y : ℝ) : L (x,y) = x * L (1,0) + y * L (0,1) := by
    conv_lhs => rw [show (x,y) = x • ((1,0) : ℝ × ℝ) + y • ((0,1) : ℝ × ℝ) by simp]
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  constructor
  · by_contra ne
    apply no_open_pair hf hasStrictFDerivAt_snd iso
    rintro ⟨x,y⟩
    refine ⟨((x-y*L (0,1))/L (1,0),y),Prod.ext ?_ rfl⟩
    exact (split ..).trans (by rw [div_mul_cancel₀ _ ne,sub_add_cancel])
  · by_contra ne
    apply no_open_pair hf hasStrictFDerivAt_fst iso
    rintro ⟨x,y⟩
    refine ⟨(y,(x-y*L (1,0))/L (0,1)),Prod.ext ?_ rfl⟩
    exact (split ..).trans (by rw [div_mul_cancel₀ _ ne,add_sub_cancel])

def scalar (s : Finset ℝ) (c : ℝ → ℝ) (α : ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ u ∈ s, c u / value p u ^ α

private def term (q : ℝ × ℝ) (α u b : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  b • ((-α * value q u ^ (-α-1)) •
    (u • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ))

private theorem term_deriv (α u b : ℝ) (pos : 0 < value q u) :
    HasStrictFDerivAt (fun p => b / value p u ^ α) (term q α u b) q := by
  have base : HasStrictFDerivAt (fun p => value p u)
      (u • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    simpa [value,mul_comm] using
      (((hasStrictFDerivAt_fst (𝕜 := ℝ) (p := q)).const_mul u).const_add (u^2)).fun_add
        hasStrictFDerivAt_snd
  have h := (base.rpow_const (p := -α) (Or.inl pos.ne')).const_mul b
  apply h.congr_of_eventuallyEq
  have near := base.hasFDerivAt.continuousAt.eventually (lt_mem_nhds pos)
  filter_upwards [near] with p hp
  change b * value p u ^ (-α) = b / value p u ^ α
  rw [Real.rpow_neg (le_of_lt hp),div_eq_mul_inv]

theorem isolated_scalar {s : Finset ℝ} {c : ℝ → ℝ} {α : ℝ}
    (ha : 0 < α) (pos : ∀ u ∈ s, 0 < value q u)
    (iso : ∀ᶠ p in 𝓝 q, scalar s c α p = scalar s c α q → p = q) :
    q ∈ solutions s c (1+α) := by
  have der : HasStrictFDerivAt (scalar s c α) (∑ u ∈ s, term q α u (c u)) q :=
    HasStrictFDerivAt.fun_sum (fun u hu => term_deriv α u (c u) (pos u hu))
  obtain ⟨left,right⟩ := stationary der iso
  have scale (u : ℝ) (hu : u ∈ s) :
      value q u ^ (-α-1) = (value q u ^ (1+α))⁻¹ := by
    rw [show -α-1 = -(1+α) by ring,Real.rpow_neg (pos u hu).le]
  refine ⟨pos,?_,?_⟩
  · apply mul_left_cancel₀ (neg_ne_zero.mpr ha.ne')
    rw [mul_zero,← right,mul_sum,_root_.sum_apply]
    refine sum_congr rfl fun u hu => ?_
    simp [term,scale u hu,div_eq_mul_inv]
    ring
  · apply mul_left_cancel₀ (neg_ne_zero.mpr ha.ne')
    rw [mul_zero,← left,mul_sum,_root_.sum_apply]
    refine sum_congr rfl fun u hu => ?_
    simp [term,scale u hu,div_eq_mul_inv]
    ring

end
end Max.Hypotheses.PolyMax.Projective.Quadratic
