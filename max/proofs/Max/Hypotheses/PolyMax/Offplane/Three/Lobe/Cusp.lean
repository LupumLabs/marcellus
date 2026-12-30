import Max.Hypotheses.PolyMax.Offplane.Three.Chain
import Max.Hypotheses.PolyMax.Offplane.Three.Phase
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Tangent
import Max.Hypotheses.PolyMax.Offplane.Three.Lobe.Kernel
import Max.Hypotheses.PolyMax.Offplane.Three.Lobe.Orient
import Max.Hypotheses.PolyMax.Offplane.Three.Lobe.Inside
import Max.Hypotheses.PolyMax.Offplane.Three.Lobe.Second
import Max.Hypotheses.PolyMax.Offplane.Three.Lobe.Tangent

/-!
# The lobe of a triangle: the cusps of the frontier loop

Three sites s of space, not on one line, with a nonempty lobe (`Disc.lobe (Disc.copy s)`).
Write x ψ for the frontier loop of the lobe (`Disc.loop (Disc.copy s) ψ`), κ ψ for the kernel
(`Triangle.kernel s ψ`), μ for the margin (`Triangle.margin s`) and F for the charges 0 and 1
divided by the charge 2 (`Triangle.beyond s`). A cusp is a parameter ψ at which the derivative
of μ at x ψ kills κ ψ.

* `Lobe.cusps`: [0, 2π) holds at most three cusps.
* `Lobe.sharp`: let ψ be a cusp, n a vector and b, c real numbers such that, for every
  vector v, the derivative of μ at x ψ along v is c times the product of n (`Line.dot`) with
  the derivative of F at x ψ along v. Then t ↦ μ(x ψ + t κ ψ) − c (n · F(x ψ + t κ ψ) − b) has
  a negative second derivative at 0.

Proofs. Write Π for the power at x ψ, negative there, r = √(−Π), m_jk for the moments of the
law there (`Lobe.moment`), a = 6m₁₂ − m₃₀, β = 2m₃₀ − 8m₁₂ and
B = −4m₄₀ + 36m₂₂ + 24 (m₂₁ + m₀₃) m₂₁. Write w for the vector of displacement e^{iψ/2}. At a
cusp 6m₂₁ = 4m₀₃ (`Lobe.margin_kernel`), so β ≠ 0 and the tangent of the loop is −r/(3β)
times κ ψ (`Lobe.tangent_cusp`), and G = 2β² − (2/3) B − a β is positive
(`Moment.Anti.cusp_pos` for `Lobe.anti_loop`). There the second derivative at 0 of
t ↦ μ(x ψ + t κ ψ) is (2β² − (2/3) B)/Π (`Lobe.margin_second`), the derivative of μ along w
is (2/3) a/r (`Lobe.margin_cokernel`), and κ has derivative −w/2 at ψ
(`Triangle.kernel_hasDerivAt`).

`cusps`: by `Chain.cusp`, at a cusp the function f ψ = −dμ(x ψ)(κ ψ) has derivative
f' = −G/(3βr). By `Lobe.cusp_polar`, f = −R sin E with R > 0, E continuous,
E (ψ + 2π) = E ψ + 3π and R cos E = (2/3) β/r. So f' · R cos E = (2/9) G/Π < 0 at each cusp,
and the cusps are the zeros of sin E. By `Phase.up` and `Phase.count`, E is a multiple of π
at most three times in [0, 2π).

`sharp`: dF(x ψ)(κ ψ) = 0 for every ψ (`Lobe.kernel_ker`), so by `Chain.cusp` its derivative
at a cusp, −(r/(3β)) F'' − dF(x ψ)(w)/2, is 0; here F'' is the second derivative at 0 of
t ↦ F(x ψ + t κ ψ). Taking the product with n and multiplying by c, the hypothesis gives
c (n · F'') = −(3β/(2r)) dμ(x ψ)(w) = a β/Π. By `Chain.combo` the second derivative of the
statement is (2β² − (2/3) B)/Π − a β/Π = G/Π < 0.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Lobe

open Set Filter Topology Triangle
open scoped Real

set_option autoImplicit false
noncomputable section

variable {s : Fin 3 → Space}

/-- The frontier loop of the lobe. -/
local notation "𝔛" => Disc.loop (Disc.copy s)

/-- The moment of order (j, k) at the point of parameter ψ of the frontier loop. -/
local notation "𝔪[" ψ "," j "," k "]" => moment s (Disc.loop (Disc.copy s) ψ) ψ j k

/-- The numbers at a cusp. For sites not on one line, a nonempty lobe and a parameter ψ at
which the derivative of the margin kills the kernel: 6m₂₁ = 4m₀₃; b = 2m₃₀ − 8m₁₂ is not 0;
the tangent of the frontier loop is −√(−Π)/(3b) times the kernel; and
2b² − (2/3)(−4m₄₀ + 36m₂₂ + 24(m₂₁ + m₀₃)m₂₁) − (6m₁₂ − m₃₀) b is positive. Here Π is the
power and the moments are those of the law, both at the point of parameter ψ of the loop. -/
private theorem data (line : ¬Collinear ℝ (Set.range s)) (ne : (Disc.lobe (Disc.copy s)).Nonempty)
    {ψ : ℝ} (h : fderiv ℝ (margin s) (𝔛 ψ) (kernel s ψ) = 0) :
    6 * 𝔪[ψ,2,1] - 4 * 𝔪[ψ,0,3] = 0 ∧ 2 * 𝔪[ψ,3,0] - 8 * 𝔪[ψ,1,2] ≠ 0 ∧
      deriv 𝔛 ψ = (-(Real.sqrt (-power s (𝔛 ψ)) / (3 * (2 * 𝔪[ψ,3,0] - 8 * 𝔪[ψ,1,2])))) •
        kernel s ψ ∧
      0 < 2 * (2 * 𝔪[ψ,3,0] - 8 * 𝔪[ψ,1,2]) ^ 2 -
        2 / 3 * (-4 * 𝔪[ψ,4,0] + 36 * 𝔪[ψ,2,2] + 24 * (𝔪[ψ,2,1] + 𝔪[ψ,0,3]) * 𝔪[ψ,2,1]) -
        (6 * 𝔪[ψ,1,2] - 𝔪[ψ,3,0]) * (2 * 𝔪[ψ,3,0] - 8 * 𝔪[ψ,1,2]) := by
  have r0 : 0 < Real.sqrt (-power s (𝔛 ψ)) :=
    Real.sqrt_pos.mpr (neg_pos.mpr (power_neg line (loop_far line ne ψ)))
  have a2 : 6 * 𝔪[ψ,2,1] - 4 * 𝔪[ψ,0,3] = 0 := by
    rw [margin_kernel line ne ψ] at h
    rcases div_eq_zero_iff.mp h with h | h
    · linarith
    · exact absurd h r0.ne'
  obtain ⟨b0,tan⟩ := tangent_cusp line ne a2
  refine ⟨a2,b0,tan,?_⟩
  have G := (anti_loop line ne ψ).cusp_pos
  change 0 < 2 * (6 * 𝔪[ψ,2,1] - 4 * 𝔪[ψ,0,3]) ^ 2 +
    2 * (2 * 𝔪[ψ,3,0] - 8 * 𝔪[ψ,1,2]) ^ 2 - 2 / 3 * (-4 * 𝔪[ψ,4,0] + 36 * 𝔪[ψ,2,2]) -
    16 * (𝔪[ψ,2,1] + 𝔪[ψ,0,3]) * 𝔪[ψ,2,1] +
    (𝔪[ψ,3,0] - 6 * 𝔪[ψ,1,2]) * (2 * 𝔪[ψ,3,0] - 8 * 𝔪[ψ,1,2]) at G
  rw [a2] at G
  linarith

/-- For sites not on one line and a nonempty lobe, the interval [0, 2π) holds at most three
cusps, the parameters ψ at which the derivative of the margin at the loop at ψ kills the kernel
at ψ. -/
theorem cusps (line : ¬Collinear ℝ (Set.range s)) (ne : (Disc.lobe (Disc.copy s)).Nonempty) :
    {ψ | ψ ∈ Ico 0 (2 * π) ∧ fderiv ℝ (margin s)
      (Disc.loop (Disc.copy s) ψ) (kernel s ψ) = 0}.encard ≤ 3 := by
  obtain ⟨R,E,Ec,step,pos,hs,hc⟩ := cusp_polar line ne
  have up (ψ : ℝ) (k : ℤ) (hk : E ψ = k * π) :
      (∀ᶠ t in 𝓝[>] ψ, k * π < E t) ∧ ∀ᶠ t in 𝓝[<] ψ, E t < k * π := by
    have z : fderiv ℝ (margin s) (𝔛 ψ) (kernel s ψ) = 0 := by
      rw [hs,hk,Real.sin_int_mul_pi,mul_zero]
    obtain ⟨a2,b0,tan,G⟩ := data line ne z
    have Q0 := power_neg line (loop_far line ne ψ)
    have r0 : 0 < Real.sqrt (-power s (𝔛 ψ)) := Real.sqrt_pos.mpr (neg_pos.mpr Q0)
    have rr : power s (𝔛 ψ) = -Real.sqrt (-power s (𝔛 ψ)) ^ 2 := by
      rw [Real.sq_sqrt (neg_pos.mpr Q0).le,neg_neg]
    have hx : HasDerivAt 𝔛 ((-(Real.sqrt (-power s (𝔛 ψ)) /
        (3 * (2 * 𝔪[ψ,3,0] - 8 * 𝔪[ψ,1,2])))) • kernel s ψ) ψ := by
      rw [← tan]
      exact Disc.loop_hasDerivAt (Disc.area_copy line) ne ψ
    have d := Chain.cusp (margin_contDiffAt line (loop_far line ne ψ)) hx
      (kernel_hasDerivAt s ψ)
    rw [map_smul,margin_cokernel line ne ψ,margin_second line ne ψ,a2,smul_eq_mul,
      smul_eq_mul] at d
    have cs := hc ψ
    refine Phase.up (f := fun t => -fderiv ℝ (margin s) (𝔛 t) (kernel s t)) Ec.continuousAt hk
      d.neg (Eventually.of_forall pos) (Eventually.of_forall fun t => by rw [hs]) ?_
    have Rp := pos ψ
    generalize Real.sqrt (-power s (𝔛 ψ)) = r at *
    rw [rr]
    generalize 2 * 𝔪[ψ,3,0] - 8 * 𝔪[ψ,1,2] = b at *
    generalize -4 * 𝔪[ψ,4,0] + 36 * 𝔪[ψ,2,2] + 24 * (𝔪[ψ,2,1] + 𝔪[ψ,0,3]) * 𝔪[ψ,2,1] = B at *
    generalize 6 * 𝔪[ψ,1,2] - 𝔪[ψ,3,0] = a at *
    have key : -(-(r / (3 * b)) * ((2 * 0 ^ 2 + 2 * b ^ 2 - 2 / 3 * B) / -r ^ 2) +
        -(1 / 2) * (2 / 3 * a / r)) * (R ψ * Real.cos (E ψ)) =
        -(2 / 9) * (2 * b ^ 2 - 2 / 3 * B - a * b) / r ^ 2 := by
      rw [← cs]
      field_simp
      ring
    have neg : -(2 / 9) * (2 * b ^ 2 - 2 / 3 * B - a * b) / r ^ 2 < 0 :=
      div_neg_of_neg_of_pos (by nlinarith) (pow_pos r0 2)
    rw [← key] at neg
    by_contra hn
    push Not at hn
    nlinarith
  have cnt := Phase.count Ec step up 0
  rw [zero_add] at cnt
  refine (Set.encard_le_encard ?_).trans (by simpa using cnt)
  rintro ψ ⟨hψ,z⟩
  refine ⟨hψ,?_⟩
  rw [hs] at z
  have s0 : Real.sin (E ψ) = 0 := by
    have := pos ψ
    rcases mul_eq_zero.mp z with h | h
    · linarith
    · exact h
  obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp s0
  exact ⟨k,hk.symm⟩

/-- For sites not on one line and a nonempty lobe, let ψ be a parameter at which the
derivative of the margin μ at the loop x ψ kills the kernel κ ψ, and let n be a vector and b, c
real numbers such that, along every vector, the derivative of μ at x ψ is c times the product
of n with the derivative there of F, the charges 0 and 1 divided by the charge 2. Then
t ↦ μ(x ψ + t κ ψ) − c (n · F(x ψ + t κ ψ) − b) has a negative second derivative at 0. -/
theorem sharp (line : ¬Collinear ℝ (Set.range s)) (ne : (Disc.lobe (Disc.copy s)).Nonempty)
    {ψ : ℝ} (h : fderiv ℝ (margin s) (Disc.loop (Disc.copy s) ψ) (kernel s ψ) = 0)
    (n : ℝ × ℝ) (b c : ℝ)
    (par : ∀ v, fderiv ℝ (margin s) (Disc.loop (Disc.copy s) ψ) v =
      c * Line.dot n (fderiv ℝ (beyond s) (Disc.loop (Disc.copy s) ψ) v)) :
    iteratedDeriv 2 (fun t : ℝ =>
      margin s (Disc.loop (Disc.copy s) ψ + t • kernel s ψ) -
        c * (Line.dot n (beyond s (Disc.loop (Disc.copy s) ψ + t • kernel s ψ)) -
          b)) 0 < 0 := by
  obtain ⟨a2,b0,tan,G⟩ := data line ne h
  have Q0 := power_neg line (loop_far line ne ψ)
  have r0 : 0 < Real.sqrt (-power s (𝔛 ψ)) := Real.sqrt_pos.mpr (neg_pos.mpr Q0)
  have rr : power s (𝔛 ψ) = -Real.sqrt (-power s (𝔛 ψ)) ^ 2 := by
    rw [Real.sq_sqrt (neg_pos.mpr Q0).le,neg_neg]
  have hx : HasDerivAt 𝔛 ((-(Real.sqrt (-power s (𝔛 ψ)) /
      (3 * (2 * 𝔪[ψ,3,0] - 8 * 𝔪[ψ,1,2])))) • kernel s ψ) ψ := by
    rw [← tan]
    exact Disc.loop_hasDerivAt (Disc.area_copy line) ne ψ
  have d := Chain.cusp (beyond_contDiffAt line (loop_far line ne ψ)) hx (kernel_hasDerivAt s ψ)
  have zero : (fun t => fderiv ℝ (beyond s) (𝔛 t) (kernel s t)) = fun _ => 0 :=
    funext (kernel_ker line ne)
  rw [zero] at d
  have u := (hasDerivAt_const ψ (0 : ℝ × ℝ)).unique d
  have e := Chain.combo (κ := kernel s ψ) (margin_contDiffAt line (loop_far line ne ψ))
    (beyond_contDiffAt line (loop_far line ne ψ)) (Line.dotL n) b c
  simp only [Line.dotL_apply] at e
  rw [e,margin_second line ne ψ,a2]
  have v := congrArg (fun w => c * Line.dotL n w) u
  simp only [map_zero,mul_zero,map_add,map_smul,smul_eq_mul,Line.dotL_apply] at v
  have pl := par (lift s (Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I)))
  rw [margin_cokernel line ne ψ] at pl
  generalize Line.dot n (iteratedDeriv 2 (fun t : ℝ => beyond s (𝔛 ψ + t • kernel s ψ)) 0) = D
    at v ⊢
  generalize Line.dot n (fderiv ℝ (beyond s) (𝔛 ψ)
    (lift s (Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I)))) = Y at v pl
  generalize Real.sqrt (-power s (𝔛 ψ)) = r at *
  rw [rr]
  generalize 2 * 𝔪[ψ,3,0] - 8 * 𝔪[ψ,1,2] = b' at *
  generalize -4 * 𝔪[ψ,4,0] + 36 * 𝔪[ψ,2,2] + 24 * (𝔪[ψ,2,1] + 𝔪[ψ,0,3]) * 𝔪[ψ,2,1] = B at *
  generalize 6 * 𝔪[ψ,1,2] - 𝔪[ψ,3,0] = a at *
  have h1 : c * (-(r / (3 * b')) * D) = a / (3 * r) := by
    linear_combination -v - 1 / 2 * pl
  have cD : c * D = -(a * b') / r ^ 2 := by
    have e : c * D = -(3 * b' / r) * (c * (-(r / (3 * b')) * D)) := by
      field_simp
    rw [e,h1]
    field_simp
  rw [cD]
  have eq : (2 * 0 ^ 2 + 2 * b' ^ 2 - 2 / 3 * B) / -r ^ 2 - -(a * b') / r ^ 2 =
      -(2 * b' ^ 2 - 2 / 3 * B - a * b') / r ^ 2 := by
    field_simp
    ring
  rw [eq]
  exact div_neg_of_neg_of_pos (by linarith) (pow_pos r0 2)

end

end Max.Hypotheses.PolyMax.Offplane.Lobe
