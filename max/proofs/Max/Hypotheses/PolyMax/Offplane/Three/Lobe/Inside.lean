import Max.Hypotheses.PolyMax.Offplane.Three.Lobe
import Max.Hypotheses.PolyMax.Offplane.Three.Lobe.Orient
import Max.Hypotheses.PolyMax.Offplane.Three.Lobe.Inverse
import Max.Hypotheses.PolyMax.Offplane.Three.Phase

/-! # The lobe of a triangle: orientation on the closed lobe, and the cusps in polar form

`Lobe.linear_continuousOn`: let p be three sites of the complex plane, not on one line
(`Disc.area p ≠ 0`), and a a vector of parameters. Then x ↦ `Disc.linear p x a`, the derivative
of the map to the disc along a, is continuous on the far region (`Disc.far p`).

Now let s be three sites of space, not on one line, with copy p in the complex plane
(`Disc.copy`). Write Ξ for the map to the disc of p (`Disc.map`). At a parameter x write L for
`Disc.linear p x`, and L₁ and Lᵢ for L along the vectors of displacement 1 and i
(`Triangle.lift s 1` and `Triangle.lift s Complex.I`).

* `Lobe.orient_closure`: at every parameter x of the closure of the lobe (`Disc.lobe p`),
  Im(conj L₁ Lᵢ) < 0. So Ξ reverses orientation there.
* `Lobe.cusp_polar`: for a nonempty lobe, write X ψ for the loop at ψ (`Disc.loop p ψ`), κ for
  the kernel (`Triangle.kernel s ψ`), Π for the power of X ψ and
  mⱼₖ = `Lobe.moment s (X ψ) ψ j k`. There are real functions R and E with E continuous,
  E (ψ + 2π) = E ψ + 3π and R positive, such that for every ψ the derivative at X ψ of the
  margin (`Triangle.margin`) along κ is R ψ sin (E ψ), and
  (2/3)(2m₃₀ − 8m₁₂)/√(−Π) = R ψ cos (E ψ).

Proofs. `linear_continuousOn`: the point of a parameter of the far region is no site, so Ξ is
C¹ there (`Disc.contDiffAt`), its derivative is continuous there, and on that open set the
derivative is `Disc.linear p` (`Disc.fderiv_eq`).

`orient_closure`: the lobe is not empty, since its closure is not. The closure of the lobe is
the set of parameters of the far region with ‖Ξ‖ ≤ 1/3 (`Disc.lobe_closure`), on which
J = Im(conj L₁ Lᵢ) is continuous. It is not 0 there: L is injective
(`Disc.linear_injective_far`) and `lift s 1 ≠ 0`, so L₁ ≠ 0, and J = 0 would give Lᵢ = t L₁ for
a real t, hence `lift s i = t • lift s 1`, whose displacements i and t differ. The image K of
the closed disc of radius 1/3 under `Lobe.inverse s` is preconnected, lies in the closure of
the lobe, and holds x = Ξ⁻¹ (Ξ x) and the loop at 0. At the loop at 0, `Lobe.orient` gives
J = Δ/Π with Δ > 0 (`Lobe.delta_pos`) and Π < 0. By the intermediate value theorem on K,
J < 0 at x.

`cusp_polar`: put A = (L₁ − i Lᵢ)/2 and B = (L₁ + i Lᵢ)/2. Since `lift s` is real linear, L
along `lift s z` is z A + conj z B, and |A|² − |B|² = J < 0. On the closed disc of radius 1/3,
w ↦ B − 3wA, with A and B taken at `Lobe.inverse s w`, is continuous
(`Lobe.inverse_continuousOn`) and nowhere 0 since |3wA| ≤ |A| < |B|, so it has a continuous
logarithm Λ (`Phase.log`). Fix ψ and put u = e^{iψ/2} and w = e^{iψ}/3 = u²/3. Then
X ψ = `Lobe.inverse s w` (`Lobe.loop_eq`), κ = `lift s (i u)` and Ξ = w at X ψ, so
conj Ξ · L κ = (conj(u)²/3) i (u A − conj(u) B) = −(i/3) conj(u)³ (B − 3wA), which is
−(i/3) exp (Λ w − 3iψ/2). With R ψ = (2/3) exp (Re Λ w) and E ψ = 3ψ/2 − Im Λ w this is
−(R ψ/2)(sin (E ψ) + i cos (E ψ)). The derivative of the margin along κ is
−2 Re(conj Ξ · L κ) (`Lobe.margin_fderiv`), that is R ψ sin (E ψ). By `Lobe.linear_frame` with
d₁ = 0 and d₂ = 1/√(−Π), Im(conj Ξ · L κ) = −(2m₃₀ − 8m₁₂)/(3√(−Π)), and −2 times it is
R ψ cos (E ψ). E (ψ + 2π) = E ψ + 3π because w does not change.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Lobe

open Set Filter Topology Triangle ComplexConjugate
open scoped Real

set_option autoImplicit false
noncomputable section

variable {s : Fin 3 → Space} {x : ℝ × ℝ}

/-- For sites not on one line, the point of a parameter of the far region is no site. -/
private theorem off_far {p : Fin 3 → ℂ} (line : Disc.area p ≠ 0) (hx : x ∈ Disc.far p) :
    ∀ i, Disc.point p x ≠ p i :=
  Disc.off_of_ne line fun i => by
    fin_cases i
    exacts [hx.1.ne', hx.2.1.ne', hx.2.2.1.ne]

/-- For sites p not on one line and a vector a, the derivative `Disc.linear p x a` of the map to
the disc along a is continuous in x on the far region. -/
theorem linear_continuousOn {p : Fin 3 → ℂ} (line : Disc.area p ≠ 0) (a : ℝ × ℝ) :
    ContinuousOn (fun x => Disc.linear p x a) (Disc.far p) := by
  intro x hx
  have c : ContDiffAt ℝ 1 (Disc.map p) x := Disc.contDiffAt (off_far line hx)
  have d := (c.fderiv_right (m := 0) (by norm_num)).continuousAt
  have e : (fun y => fderiv ℝ (Disc.map p) y a) =ᶠ[𝓝 x] fun y => Disc.linear p y a := by
    filter_upwards [(Disc.far_open p).mem_nhds hx] with y hy
    rw [Disc.fderiv_eq (off_far line hy)]
  exact ((d.clm_apply continuousAt_const).congr e).continuousWithinAt

/-- `lift s` is real linear: `lift s z` is Re z times `lift s 1` plus Im z times `lift s i`. -/
private theorem lift_eq (s : Fin 3 → Space) (z : ℂ) :
    lift s z = z.re • lift s 1 + z.im • lift s Complex.I := by
  ext <;> simp [lift] <;> ring

/-- A = (L₁ − i Lᵢ)/2, where L₁ and Lᵢ are the derivatives at x of the map to the disc of the
copy along `lift s 1` and `lift s i` (for sites not on one line, the vectors of displacement 1
and i). -/
private def holo (s : Fin 3 → Space) (x : ℝ × ℝ) : ℂ :=
  (Disc.linear (Disc.copy s) x (lift s 1) -
    Complex.I * Disc.linear (Disc.copy s) x (lift s Complex.I)) / 2

/-- B = (L₁ + i Lᵢ)/2, with L₁ and Lᵢ as for A. -/
private def anti (s : Fin 3 → Space) (x : ℝ × ℝ) : ℂ :=
  (Disc.linear (Disc.copy s) x (lift s 1) +
    Complex.I * Disc.linear (Disc.copy s) x (lift s Complex.I)) / 2

/-- The derivative at x of the map to the disc of the copy along `lift s z` is
z A + conj z B. -/
private theorem linear_lift (z : ℂ) :
    Disc.linear (Disc.copy s) x (lift s z) = z * holo s x + conj z * anti s x := by
  rw [lift_eq, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul, holo, anti]
  conv_rhs => rw [← Complex.re_add_im z]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  linear_combination ((z.im : ℂ) * Disc.linear (Disc.copy s) x (lift s Complex.I)) *
    Complex.I_sq

/-- At every parameter x, |A|² − |B|² = Im(conj L₁ Lᵢ). -/
private theorem norm_sub_norm :
    ‖holo s x‖ ^ 2 - ‖anti s x‖ ^ 2 = (conj (Disc.linear (Disc.copy s) x (lift s 1)) *
      Disc.linear (Disc.copy s) x (lift s Complex.I)).im := by
  rw [holo, anti, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- For sites not on one line, the closure of the lobe lies in the far region. -/
private theorem closure_far (line : ¬Collinear ℝ (Set.range s)) :
    closure (Disc.lobe (Disc.copy s)) ⊆ Disc.far (Disc.copy s) := by
  intro y hy
  rw [Disc.lobe_closure (Disc.area_copy line)] at hy
  exact hy.1

/-- For sites not on one line, Im(conj L₁ Lᵢ) is continuous on the far region. -/
private theorem jac_continuousOn (line : ¬Collinear ℝ (Set.range s)) :
    ContinuousOn (fun x => (conj (Disc.linear (Disc.copy s) x (lift s 1)) *
      Disc.linear (Disc.copy s) x (lift s Complex.I)).im) (Disc.far (Disc.copy s)) :=
  Complex.continuous_im.comp_continuousOn
    ((Complex.continuous_conj.comp_continuousOn
      (linear_continuousOn (Disc.area_copy line) _)).mul
        (linear_continuousOn (Disc.area_copy line) _))

/-- For sites not on one line and a parameter x of the closure of the lobe,
Im(conj L₁ Lᵢ) ≠ 0. -/
private theorem jac_ne (line : ¬Collinear ℝ (Set.range s))
    (hx : x ∈ closure (Disc.lobe (Disc.copy s))) :
    (conj (Disc.linear (Disc.copy s) x (lift s 1)) *
      Disc.linear (Disc.copy s) x (lift s Complex.I)).im ≠ 0 := by
  intro h
  have ar := Disc.area_copy line
  rw [Disc.lobe_closure ar] at hx
  have inj := Disc.linear_injective_far ar hx.1.1 hx.1.2.1 hx.1.2.2.1 hx.1.2.2.2 hx.2
  set L := Disc.linear (Disc.copy s) x
  have one : lift s 1 ≠ 0 := by
    intro e
    have k := shift_lift line 1
    rw [e, show shift s 0 = 0 by simp [shift, Disc.rate, Fin.sum_univ_three]] at k
    exact one_ne_zero k.symm
  have L0 : L (lift s 1) ≠ 0 := fun e => one (inj (e.trans (map_zero L).symm))
  have cL0 : conj (L (lift s 1)) ≠ 0 := (map_ne_zero _).mpr L0
  have r : (((conj (L (lift s 1)) * L (lift s Complex.I)).re : ℝ) : ℂ) =
      conj (L (lift s 1)) * L (lift s Complex.I) := Complex.ext (by simp) (by simp [h])
  have e : lift s Complex.I =
      ((conj (L (lift s 1)) * L (lift s Complex.I)).re / Complex.normSq (L (lift s 1))) •
        lift s 1 := by
    refine inj ?_
    show L _ = L _
    rw [map_smul, Complex.real_smul]
    push_cast
    rw [r, Complex.normSq_eq_conj_mul_self]
    field_simp
  have k := congrArg (shift s) e
  rw [shift_smul, shift_lift line, shift_lift line] at k
  have k' := congrArg Complex.im k
  simp at k'

/-- For sites not on one line and a parameter x of the closure of the lobe,
Im(conj L₁ Lᵢ) < 0, where L₁ and Lᵢ are the derivatives at x of the map to the disc of the copy
along `lift s 1` and `lift s i`. So the map to the disc reverses orientation at x. -/
theorem orient_closure (line : ¬Collinear ℝ (Set.range s))
    (hx : x ∈ closure (Disc.lobe (Disc.copy s))) :
    (conj (Disc.linear (Disc.copy s) x (lift s 1)) *
      Disc.linear (Disc.copy s) x (lift s Complex.I)).im < 0 := by
  have ne : (Disc.lobe (Disc.copy s)).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, closure_empty] at hx
    exact hx
  have ar := Disc.area_copy line
  have KL : inverse s '' Metric.closedBall (0 : ℂ) (1 / 3) ⊆
      closure (Disc.lobe (Disc.copy s)) := by
    rintro _ ⟨w, hw, rfl⟩
    exact inverse_mem line ne (mem_closedBall_zero_iff.mp hw)
  have Kc : IsPreconnected (inverse s '' Metric.closedBall (0 : ℂ) (1 / 3)) :=
    (convex_closedBall (0 : ℂ) (1 / 3)).isPreconnected.image _ (inverse_continuousOn line ne)
  have xK : x ∈ inverse s '' Metric.closedBall (0 : ℂ) (1 / 3) := by
    have hx' := hx
    rw [Disc.lobe_closure ar] at hx'
    exact ⟨Disc.map (Disc.copy s) x, mem_closedBall_zero_iff.mpr hx'.2, inverse_map line hx⟩
  have l0 : Disc.loop (Disc.copy s) 0 ∈ inverse s '' Metric.closedBall (0 : ℂ) (1 / 3) := by
    refine ⟨((1 / 3 : ℝ) : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I), ?_,
      (loop_eq line ne 0).symm⟩
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_of_nonneg (by norm_num)]
  have neg :
      (conj (Disc.linear (Disc.copy s) (Disc.loop (Disc.copy s) 0) (lift s 1)) *
        Disc.linear (Disc.copy s) (Disc.loop (Disc.copy s) 0) (lift s Complex.I)).im < 0 := by
    have h₀ := loop_far line ne 0
    rw [orient line h₀ (map_loop line ne 0), shift_lift line, shift_lift line]
    have Δ := delta_pos line h₀ (map_loop line ne 0)
    have Q := power_neg line h₀
    simp only [map_one, one_mul, Complex.I_im, mul_one]
    exact div_neg_of_pos_of_neg Δ Q
  by_contra hge
  push Not at hge
  have pos := lt_of_le_of_ne hge (jac_ne line hx).symm
  obtain ⟨y, hy, hy0⟩ := Kc.intermediate_value l0 xK
    ((jac_continuousOn line).mono (KL.trans (closure_far line))) ⟨neg.le, pos.le⟩
  exact jac_ne line (KL hy) hy0

/-- For sites not on one line, A is continuous on the far region. -/
private theorem holo_continuousOn (line : ¬Collinear ℝ (Set.range s)) :
    ContinuousOn (holo s) (Disc.far (Disc.copy s)) :=
  ((linear_continuousOn (Disc.area_copy line) _).sub
    (continuousOn_const.mul (linear_continuousOn (Disc.area_copy line) _))).div_const 2

/-- For sites not on one line, B is continuous on the far region. -/
private theorem anti_continuousOn (line : ¬Collinear ℝ (Set.range s)) :
    ContinuousOn (anti s) (Disc.far (Disc.copy s)) :=
  ((linear_continuousOn (Disc.area_copy line) _).add
    (continuousOn_const.mul (linear_continuousOn (Disc.area_copy line) _))).div_const 2

/-- For sites not on one line, a parameter x of the closure of the lobe and a complex w with
|w| ≤ 1/3, B − 3wA ≠ 0 at x, since |3wA| ≤ |A| < |B|. -/
private theorem gap (line : ¬Collinear ℝ (Set.range s))
    (hx : x ∈ closure (Disc.lobe (Disc.copy s))) {w : ℂ} (hw : ‖w‖ ≤ 1 / 3) :
    anti s x - 3 * w * holo s x ≠ 0 := by
  intro h
  have J := orient_closure line hx
  rw [← norm_sub_norm] at J
  have e : ‖anti s x‖ = 3 * ‖w‖ * ‖holo s x‖ := by
    rw [sub_eq_zero.mp h, norm_mul, norm_mul, Complex.norm_ofNat]
  have hA := norm_nonneg (holo s x)
  have hB : ‖anti s x‖ ≤ ‖holo s x‖ := by
    rw [e]
    nlinarith
  nlinarith [norm_nonneg (anti s x)]

/-- conj(e^{iψ}) e^{iψ} = 1 for real ψ. -/
private theorem conj_exp_mul (ψ : ℝ) :
    conj (Complex.exp (ψ * Complex.I)) * Complex.exp (ψ * Complex.I) = 1 := by
  rw [Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]
  simp

/-- For sites not on one line and a nonempty lobe, at the loop x at ψ,
Im(conj Ξ · L κ) = −(2m₃₀ − 8m₁₂)/(3√(−Π)), with κ the kernel, L the derivative of the map to
the disc at x, Π the power of x and mⱼₖ = `moment s x ψ j k`. -/
private theorem frame_im (line : ¬Collinear ℝ (Set.range s))
    (ne : (Disc.lobe (Disc.copy s)).Nonempty) (ψ : ℝ) :
    (conj (Disc.map (Disc.copy s) (Disc.loop (Disc.copy s) ψ)) *
      Disc.linear (Disc.copy s) (Disc.loop (Disc.copy s) ψ) (kernel s ψ)).im =
      -((2 * moment s (Disc.loop (Disc.copy s) ψ) ψ 3 0 -
        8 * moment s (Disc.loop (Disc.copy s) ψ) ψ 1 2) /
        (3 * Real.sqrt (-power s (Disc.loop (Disc.copy s) ψ)))) := by
  have hx := loop_far line ne ψ
  have hΞ := map_loop line ne ψ
  generalize Disc.loop (Disc.copy s) ψ = x at hx hΞ ⊢
  have r0 : Real.sqrt (-power s x) ≠ 0 :=
    (Real.sqrt_pos.mpr (neg_pos.mpr (power_neg line hx))).ne'
  have ha : shift s (kernel s ψ) = (Real.sqrt (-power s x) : ℂ) *
      Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) *
        (((0 : ℝ) : ℂ) + ((1 / Real.sqrt (-power s x) : ℝ) : ℂ) * Complex.I) := by
    rw [shift_kernel line]
    have : (Real.sqrt (-power s x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r0
    push_cast
    field_simp
    ring
  rw [linear_frame line hx hΞ ha, hΞ, map_mul, Complex.conj_ofReal,
    show ∀ (r : ℂ) (e X : ℂ), r * conj e * -(e * X) = -(r * (conj e * e) * X) from
      fun _ _ _ => by ring, conj_exp_mul, mul_one]
  generalize moment s x ψ 3 0 = m30
  generalize moment s x ψ 2 1 = m21
  generalize moment s x ψ 1 2 = m12
  generalize moment s x ψ 0 3 = m03
  simp [Complex.mul_re, Complex.mul_im]
  field_simp

/-- For sites not on one line and a nonempty lobe there are real functions R and E, with E
continuous, E (ψ + 2π) = E ψ + 3π and R ψ > 0, such that for every ψ, at the loop x at ψ, the
derivative of the margin along the kernel is R ψ sin (E ψ) and
(2/3)(2m₃₀ − 8m₁₂)/√(−Π) = R ψ cos (E ψ), where Π is the power of x and
mⱼₖ = `moment s x ψ j k`. -/
theorem cusp_polar (line : ¬Collinear ℝ (Set.range s)) (ne : (Disc.lobe (Disc.copy s)).Nonempty) :
    ∃ R E : ℝ → ℝ, Continuous E ∧ (∀ ψ, E (ψ + 2 * π) = E ψ + ((3 : ℕ) : ℝ) * π) ∧
      (∀ ψ, 0 < R ψ) ∧
      (∀ ψ, fderiv ℝ (margin s) (Disc.loop (Disc.copy s) ψ) (kernel s ψ) =
        R ψ * Real.sin (E ψ)) ∧
      ∀ ψ, 2 / 3 * (2 * moment s (Disc.loop (Disc.copy s) ψ) ψ 3 0 -
          8 * moment s (Disc.loop (Disc.copy s) ψ) ψ 1 2) /
          Real.sqrt (-power s (Disc.loop (Disc.copy s) ψ)) = R ψ * Real.cos (E ψ) := by
  have c3 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) (1 / 3) :=
    Metric.mem_closedBall_self (by norm_num)
  have gc := inverse_continuousOn line ne
  have gK : Set.MapsTo (inverse s) (Metric.closedBall (0 : ℂ) (1 / 3))
      (Disc.far (Disc.copy s)) := fun w hw =>
    closure_far line (inverse_mem line ne (mem_closedBall_zero_iff.mp hw))
  obtain ⟨Λ, Λc, hΛ⟩ := Phase.log (isCompact_closedBall (0 : ℂ) (1 / 3))
    ((convex_closedBall (0 : ℂ) (1 / 3)).starConvex c3) c3
    (g := fun w => anti s (inverse s w) - 3 * w * holo s (inverse s w))
    (((anti_continuousOn line).comp gc gK).sub ((continuousOn_const.mul continuousOn_id).mul
      ((holo_continuousOn line).comp gc gK)))
    fun w hw => gap line (inverse_mem line ne (mem_closedBall_zero_iff.mp hw))
      (mem_closedBall_zero_iff.mp hw)
  set q : ℝ → ℂ := fun ψ => ((1 / 3 : ℝ) : ℂ) * Complex.exp (ψ * Complex.I) with hq
  have qK (ψ : ℝ) : q ψ ∈ Metric.closedBall (0 : ℂ) (1 / 3) := by
    rw [mem_closedBall_zero_iff, hq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_of_nonneg (by norm_num)]
  have qc : Continuous q :=
    continuous_const.mul ((Complex.continuous_ofReal.mul continuous_const).cexp)
  have qp (ψ : ℝ) : q (ψ + 2 * π) = q ψ := by
    have e : Complex.exp (((2 * π : ℝ) : ℂ) * Complex.I) = 1 := by
      push_cast
      exact Complex.exp_two_pi_mul_I
    simp only [hq, Complex.ofReal_add, add_mul, Complex.exp_add, e, mul_one]
  have main (ψ : ℝ) : conj (Disc.map (Disc.copy s) (Disc.loop (Disc.copy s) ψ)) *
      Disc.linear (Disc.copy s) (Disc.loop (Disc.copy s) ψ) (kernel s ψ) =
      ((-(1 / 3) * Real.exp (Λ (q ψ)).re * Real.sin (3 * ψ / 2 - (Λ (q ψ)).im) : ℝ) : ℂ) +
      ((-(1 / 3) * Real.exp (Λ (q ψ)).re * Real.cos (3 * ψ / 2 - (Λ (q ψ)).im) : ℝ) : ℂ) *
        Complex.I := by
    have hN : Complex.exp (Λ (q ψ)) = anti s (Disc.loop (Disc.copy s) ψ) -
        3 * (((1 / 3 : ℝ) : ℂ) * Complex.exp (ψ * Complex.I)) *
          holo s (Disc.loop (Disc.copy s) ψ) := by
      rw [loop_eq line ne ψ]
      exact hΛ _ (qK ψ)
    obtain ⟨u, hu⟩ : ∃ u, u = Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) := ⟨_, rfl⟩
    obtain ⟨ub, hub⟩ : ∃ ub, ub = Complex.exp (-(((ψ / 2 : ℝ) : ℂ) * Complex.I)) := ⟨_, rfl⟩
    have uu : u * ub = 1 := by
      rw [hu, hub, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have cu : conj u = ub := by
      rw [hu, hub, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    have e2 : Complex.exp (ψ * Complex.I) = u * u := by
      rw [hu, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hexp : ub ^ 3 * Complex.exp (Λ (q ψ)) = (Real.exp (Λ (q ψ)).re : ℂ) *
        ((Real.cos (3 * ψ / 2 - (Λ (q ψ)).im) : ℂ) -
          (Real.sin (3 * ψ / 2 - (Λ (q ψ)).im) : ℂ) * Complex.I) := by
      rw [hub, ← Complex.exp_nat_mul, ← Complex.exp_add]
      have a : ((3 : ℕ) : ℂ) * -(((ψ / 2 : ℝ) : ℂ) * Complex.I) + Λ (q ψ) =
          (((Λ (q ψ)).re : ℝ) : ℂ) + ((-(3 * ψ / 2 - (Λ (q ψ)).im) : ℝ) : ℂ) * Complex.I := by
        conv_lhs => rw [← Complex.re_add_im (Λ (q ψ))]
        push_cast
        ring
      rw [a, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      ring
    have key : conj (Disc.map (Disc.copy s) (Disc.loop (Disc.copy s) ψ)) *
        Disc.linear (Disc.copy s) (Disc.loop (Disc.copy s) ψ) (kernel s ψ) =
        -(Complex.I / 3) * (ub ^ 3 * Complex.exp (Λ (q ψ))) := by
      rw [hN, map_loop line ne ψ, kernel, linear_lift, ← hu, e2]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, cu]
      push_cast
      linear_combination
        (-(Complex.I / 3) * holo s (Disc.loop (Disc.copy s) ψ) * ub ^ 2 * u) * uu
    rw [key, hexp]
    generalize Real.exp (Λ (q ψ)).re = ea
    generalize Real.sin (3 * ψ / 2 - (Λ (q ψ)).im) = sE
    generalize Real.cos (3 * ψ / 2 - (Λ (q ψ)).im) = cE
    push_cast
    linear_combination ((1 / 3 : ℂ) * ea * sE) * Complex.I_sq
  refine ⟨fun ψ => 2 / 3 * Real.exp (Λ (q ψ)).re, fun ψ => 3 * ψ / 2 - (Λ (q ψ)).im, ?_,
    fun ψ => ?_, fun ψ => by positivity, fun ψ => ?_, fun ψ => ?_⟩
  · exact ((continuous_const.mul continuous_id).div_const 2).sub
      (Complex.continuous_im.comp (Λc.comp_continuous qc qK))
  · beta_reduce
    rw [qp]
    push_cast
    ring
  · beta_reduce
    rw [margin_fderiv line (loop_far line ne ψ), main]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero]
    ring
  · beta_reduce
    have h := congrArg Complex.im (main ψ)
    rw [frame_im line ne ψ] at h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
      zero_add] at h
    linear_combination (-2) * h

end

end Max.Hypotheses.PolyMax.Offplane.Lobe
