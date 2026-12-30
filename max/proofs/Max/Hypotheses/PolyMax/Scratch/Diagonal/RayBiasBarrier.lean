import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasCurve

/-! # A descending fold excludes nearby solutions above its height

The bias is the physical scalar multiplying the prescribed direction.
The result excludes other positions even at equality. It provides a
local barrier to continuation for nearby charge configurations.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasBarrier

open Electrostatics SignSpread.FoldParameter SignSpread.FoldAcceleration
open RayDipoleAxis RayDipoleCritical RayTransverse RayBiasCurve
open Filter Topology SignType

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {d : Space} {b : ℝ}

theorem peak {f : ℝ → ℝ} (c : ContinuousAt f b) (r : deriv f b = 0)
    (down : deriv (deriv f) b < 0) :
    ∀ᶠ t in 𝓝 b, f b ≤ f t → t = b := by
  have near : ∀ᶠ t in 𝓝 b, f t ≤ f b := isLocalMax_of_deriv_deriv_neg down r c
  filter_upwards [near.eventually_nhds,
    eventually_nhdsWithin_sign_eq_of_deriv_neg down r] with t up sign
  intro eq
  have mx : IsLocalMax f t := up.mono fun _ h => h.trans eq
  rw [mx.deriv_eq_zero,sign_zero,eq_comm,sign_eq_zero_iff] at sign
  exact (sub_eq_zero.mp sign).symm

theorem strict {A : X →L[ℝ] ℝ} {γ : ℝ → X}
    (chart : Chart (force p q d) (b,0) axis A γ)
    (neg : deriv (deriv (Prod.fst ∘ γ)) (A (b,0)) < 0) :
    ∀ᶠ z in 𝓝 ((b,0) : X), force p q d z = 0 → b ≤ z.1 → z = (b,0) := by
  have d0 : HasDerivAt (Prod.fst ∘ γ) 0 (A (b,0)) :=
    (hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt _ chart.speed
  have loc := peak d0.continuousAt d0.deriv neg
  filter_upwards [chart.back,A.continuous.continuousAt.eventually loc] with z back arg
  intro eq le
  have same : A z = A (b,0) := by
    apply arg
    rw [Function.comp_apply,Function.comp_apply,back eq,chart.center]
    exact le
  exact (back eq).symm.trans ((congrArg γ same).trans chart.center)

theorem barrier (off : ∀ i, (0:Space) ≠ p i) (base : field p q 0 = b • d)
    (trans : Transverse p q d 0) (null : fderiv ℝ (field p q) 0 axis = 0)
    (flat : ∀ v, fderiv ℝ (field p q) 0 v 2 = 0) (up : 0 < d 2)
    (neg : (fderiv ℝ (fderiv ℝ (field p q)) 0 axis axis) 2 < 0) :
    ∀ᶠ z in 𝓝 ((b,0) : X), force p q d z = 0 → b ≤ z.1 → z = (b,0) := by
  obtain ⟨_,_,chart⟩ := parametrized off base trans null
  apply strict chart
  exact neg_of_mul_neg_left ((height off flat chart).trans_lt neg) up.le

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasBarrier
