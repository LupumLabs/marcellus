import Max.Hypotheses.PolyMax.Offplane.Three.Lobe.Kernel

/-! # The lobe of a triangle: the charge map beyond the edge folds along the loop

Three sites s of space, not on one line, with copy p = `Disc.copy s`; write Ξ for the map to
the disc of p. The lobe (`Disc.lobe p`) is the set of parameters of the far region (weights
λ₀ > 0, λ₁ > 0, λ₂ < 0 and negative power, `Disc.far`) with ‖Ξ‖ < 1/3. The margin
(`Triangle.margin s`) is 1/9 − ‖Ξ‖², the kernel (`Triangle.kernel s ψ`) is the vector of
parameters of displacement i e^{iψ/2}, and `Triangle.beyond s` takes a parameter to its
charges 0 and 1 divided by its charge 2.

* `Lobe.margin_fderiv_ne`: for sites not on one line and a nonempty lobe, the derivative of
  the margin at the loop (`Disc.loop p ψ`) is not zero.
* `Lobe.rim`: for sites not on one line and a nonempty lobe, the lobe, `Triangle.beyond s`, the
  margin, the loop and the kernel satisfy `Rim`.

Proofs. The closure of the lobe is the set of parameters of the far region with ‖Ξ‖ ≤ 1/3
(`Disc.lobe_closure`), compact (`Disc.lobe_compact`); `Triangle.beyond s` is continuous on the
far region (`Lobe.beyond_continuousOn`) and agrees near each point of the lobe with a
homeomorphism (`Lobe.beyond_local`). The frontier of the lobe is the range of the loop
(`Disc.loop_range`), which has period 2π and a derivative that is never zero. The far region
is open, so near a point of the loop a point of the closure of the lobe has ‖Ξ‖ ≤ 1/3, that is
a nonnegative margin, and a point of positive margin is in the lobe. The margin and
`Triangle.beyond s` are twice continuously differentiable at the loop (`Lobe.margin_contDiffAt`,
`Lobe.beyond_contDiffAt`); the margin vanishes at the loop (`Lobe.map_loop`). Its derivative
along h is −2 Re(conj Ξ dΞ(h)) (`Lobe.margin_fderiv`), dΞ is onto ℂ at the loop
(`Disc.linear_injective_far`), and along h with dΞ(h) = Ξ it is −2‖Ξ‖² = −2/9. The derivative
of `Triangle.beyond s` at the loop kills the kernel (`Lobe.kernel_ker`), which is not zero
(`Triangle.kernel_ne`).
-/

namespace Max.Hypotheses.PolyMax.Offplane.Lobe

open Set Filter Topology Triangle ComplexConjugate
open scoped Real

set_option autoImplicit false
noncomputable section

variable {s : Fin 3 → Space}

/-- For sites not on one line and a nonempty lobe, the map to the disc has norm 1/3 at the loop
at ψ. -/
private theorem norm_loop (line : ¬Collinear ℝ (Set.range s))
    (ne : (Disc.lobe (Disc.copy s)).Nonempty) (ψ : ℝ) :
    ‖Disc.map (Disc.copy s) (Disc.loop (Disc.copy s) ψ)‖ = 1 / 3 :=
  (Disc.loop_mem (Disc.area_copy line) ne ψ).2

/-- For sites not on one line and a nonempty lobe, the derivative of the margin at the loop at
ψ is not zero. -/
theorem margin_fderiv_ne (line : ¬Collinear ℝ (Set.range s))
    (ne : (Disc.lobe (Disc.copy s)).Nonempty) (ψ : ℝ) :
    fderiv ℝ (margin s) (Disc.loop (Disc.copy s) ψ) ≠ 0 := by
  intro h
  have hx := loop_far line ne ψ
  have inj := Disc.linear_injective_far (Disc.area_copy line) hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
    (norm_loop line ne ψ).le
  have surj : Function.Surjective (Disc.linear (Disc.copy s) (Disc.loop (Disc.copy s) ψ)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (Disc.linear (Disc.copy s) (Disc.loop (Disc.copy s) ψ) : ℝ × ℝ →ₗ[ℝ] ℂ))
      (by simp [Complex.finrank_real_complex])).mp inj
  obtain ⟨a,ha⟩ := surj (Disc.map (Disc.copy s) (Disc.loop (Disc.copy s) ψ))
  have d := margin_fderiv line hx a
  rw [h,zero_apply,ha,Complex.conj_mul'] at d
  have n := norm_loop line ne ψ
  rw [n] at d
  norm_num at d

/-- For sites not on one line and a nonempty lobe, the lobe of the copy, the charges 0 and 1
divided by charge 2, the margin, the loop and the kernel satisfy `Rim`. -/
theorem rim (line : ¬Collinear ℝ (Set.range s)) (ne : (Disc.lobe (Disc.copy s)).Nonempty) :
    Rim (Disc.lobe (Disc.copy s)) (beyond s) (margin s) (Disc.loop (Disc.copy s))
      (kernel s) where
  opn := Disc.lobe_open (Disc.area_copy line)
  compact := Disc.lobe_compact (Disc.area_copy line)
  cont := (beyond_continuousOn line).mono fun _ hx => by
    rw [Disc.lobe_closure (Disc.area_copy line)] at hx
    exact hx.1
  loc := fun z hz => by
    obtain ⟨φ,zφ,eq⟩ := beyond_local line hz
    exact ⟨φ,zφ,fun w _ => congrFun eq w⟩
  rim := (Disc.loop_range (Disc.area_copy line) ne).symm
  period := Disc.loop_periodic
  smooth := Disc.loop_hasDerivAt (Disc.area_copy line) ne
  speed := Disc.loop_deriv_ne (Disc.area_copy line) ne
  side := fun ψ => by
    filter_upwards [(Disc.far_open (Disc.copy s)).mem_nhds (loop_far line ne ψ)] with z hz
    constructor
    · intro zc
      rw [Disc.lobe_closure (Disc.area_copy line)] at zc
      have n0 := norm_nonneg (Disc.map (Disc.copy s) z)
      have le := zc.2
      unfold margin
      nlinarith
    · intro pos
      refine ⟨hz,?_⟩
      have n0 := norm_nonneg (Disc.map (Disc.copy s) z)
      unfold margin at pos
      nlinarith
  μ2 := fun ψ => margin_contDiffAt line (loop_far line ne ψ)
  F2 := fun ψ => beyond_contDiffAt line (loop_far line ne ψ)
  zero := fun ψ => by
    rw [margin,norm_loop line ne ψ]
    norm_num
  dμ := margin_fderiv_ne line ne
  κ0 := kernel_ne line
  ker := kernel_ker line ne

end

end Max.Hypotheses.PolyMax.Offplane.Lobe
