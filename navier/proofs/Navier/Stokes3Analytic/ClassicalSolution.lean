import Navier.Stokes3Analytic.Field
import Navier.Stokes3Analytic.Gluing
import Navier.Stokes3Analytic.Reality

/-! Mild solutions in the analytic class at a positive radius are classical solutions.

`Spectrum.momentum_balance_of_class` and `Field.pressure_is_physical_class` take the coefficient
continuity of `g` and of `B(u, u)` on `[0, δ]` and the solenoidality of `u t` as hypotheses. A
`Solves` path supplies the last two, since it carries the solenoidality of `u t` at every time of
`[0, T]`; a forcing path in `X_ρ` supplies the first (`PathIn.continuousOn_coeff`).

For the convection there are two routes. Without solenoidality, for `0 ≤ σ`,
`‖B a b - B a' b'‖_σ ≤ ‖a - a'‖_σ H_σ(b) + ‖a'‖_σ H_σ(b - b')` (`normRho_B_sub_le`, the bilinear
estimate applied to the two terms of `B a b - B a' b' = B (a - a') b + B a' (b - b')`); trading
radius, `H_σ ≤ A_ρ / (e (ρ - σ))`, so the convection of two paths in `X_ρ` is a path in `X_σ`
for `0 ≤ σ < ρ` (`PathIn.bilinear`) and its coefficients are continuous for `ρ > 0`
(`PathIn.continuousOn_B`). At `ρ = 0` the first moment of a path in `X_0` need not be finite and
this route does not apply. With solenoidality the derivative sits on the output mode and no
moment enters, so the coefficients of `B(u, u)` are continuous for a solution at any `ρ ≥ 0`
(`Solves.continuousOn_B`, from `Mild.Admissible.continuousOn_B`).

At a positive radius the termwise operators of the momentum balance are the true derivatives of
the reconstructed fields: the second moment is summable (`summable_second`), so each partial
derivative `y ↦ Du(y) e_j` is the reconstruction of `i kappa_j z`, differentiable, and the
termwise Laplacian is `∑_j D(Du(·) e_j)(x) e_j` (`laplacian_eq_fderiv`); the termwise convection
is `∑_i u_i Du(x) e_i` (`convection_eq_fderiv`); for solenoidal `z` the components of the
termwise gradient of the reconstructed `pressure z z` are its partial derivatives
(`pressure_hasDerivAt`); a solenoidal field with `A_0` and the first moment finite has zero
divergence `∑_i (Du(x) e_i)_i` (`divergence_eq_zero`). For `0 < ν`, `0 < ρ`, a `Solves` path
and a forcing path in `X_ρ`, `Solves.classical` collects these with the reality of the velocity
and of the pressure at every interior time, and `Solves.pressure_is_physical` gives the
uniqueness of the mean-zero pressure. -/

namespace Navier.Stokes3Analytic.ClassicalSolution

open Set Filter Topology Bilinear Pressure Physical Mild Local Momentum Gluing

/-! ### Continuity of the convection -/

/-- Additivity of `B` in its first argument at one mode, under absolute summability of the two
inner sums. -/
theorem B_sub_left_of {L : Lengths} {a a' b : Coeff} {l : Mode}
    (s : Summable fun m => ‖term L a b l m‖) (s' : Summable fun m => ‖term L a' b l m‖) :
    B L a b l - B L a' b l = B L (a - a') b l := by
  rw [B, B, ← leray_sub, convolve, convolve, ← Summable.tsum_sub s.of_norm s'.of_norm]
  exact congrArg (leray L l) (tsum_congr fun m => term_sub_left L a a' b l m)

/-- Additivity of `B` in its second argument at one mode, under absolute summability of the two
inner sums. -/
theorem B_sub_right_of {L : Lengths} {a b b' : Coeff} {l : Mode}
    (s : Summable fun m => ‖term L a b l m‖) (s' : Summable fun m => ‖term L a b' l m‖) :
    B L a b l - B L a b' l = B L a (b - b') l := by
  rw [B, B, ← leray_sub, convolve, convolve, ← Summable.tsum_sub s.of_norm s'.of_norm]
  exact congrArg (leray L l) (tsum_congr fun m => term_sub_right L a b b' l m)

theorem inH_sub {σ : ℝ} {L : Lengths} {z w : Coeff} (hz : InH σ L z) (hw : InH σ L w) :
    InH σ L (z - w) :=
  (Summable.add hz hw).of_nonneg_of_le
    (fun l => mul_nonneg (mul_nonneg (weight_pos σ L l).le (norm_nonneg _)) (norm_nonneg _))
    fun l => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _)
        (mul_nonneg (weight_pos σ L l).le (norm_nonneg _))

theorem H_nonneg (σ : ℝ) (L : Lengths) (z : Coeff) : 0 ≤ H σ L z :=
  tsum_nonneg fun m => mul_nonneg (mul_nonneg (weight_pos σ L m).le (norm_nonneg _)) (norm_nonneg _)

/-- The difference of two values of `B` in `X_σ`, with no solenoidality: for `0 ≤ σ`, `a, a'` in
`X_σ` and `b, b'` with finite first moments `H_σ`, `B a b - B a' b'` is in `X_σ` and
`‖B a b - B a' b'‖_σ ≤ ‖a - a'‖_σ H_σ(b) + ‖a'‖_σ H_σ(b - b')`. -/
theorem normRho_B_sub_le {σ : ℝ} {L : Lengths} {a a' b b' : Coeff} (nonneg : 0 ≤ σ)
    (fa : InX σ L a) (fa' : InX σ L a') (hb : InH σ L b) (hb' : InH σ L b') :
    InX σ L (B L a b - B L a' b') ∧ normRho σ L (B L a b - B L a' b') ≤
      normRho σ L (a - a') * H σ L b + normRho σ L a' * H σ L (b - b') := by
  obtain ⟨s1, -, -⟩ := bilinear_estimate nonneg fa hb
  obtain ⟨s2, -, -⟩ := bilinear_estimate nonneg fa' hb
  obtain ⟨s3, -, -⟩ := bilinear_estimate nonneg fa' hb'
  obtain ⟨-, f4, b4⟩ := bilinear_estimate nonneg (fa.sub fa') hb
  obtain ⟨-, f5, b5⟩ := bilinear_estimate nonneg fa' (inH_sub hb hb')
  have split : B L a b - B L a' b' = B L (a - a') b + B L a' (b - b') := by
    funext l
    rw [Pi.sub_apply, Pi.add_apply, ← B_sub_left_of (s1 l) (s2 l),
      ← B_sub_right_of (s2 l) (s3 l)]
    abel
  rw [split]
  exact ⟨f4.add f5, (normRho_add_le f4 f5).trans (add_le_add b4 b5)⟩

/-- The convection of two paths in `X_ρ` on `[0, δ]` is a path in `X_σ` on `[0, δ]` for
`0 ≤ σ < ρ`. -/
theorem PathIn.bilinear {ρ σ δ : ℝ} {L : Lengths} {a b : ℝ → Coeff} (nonneg : 0 ≤ σ)
    (lt : σ < ρ) (pa : PathIn ρ L δ a) (pb : PathIn ρ L δ b) :
    PathIn σ L δ fun s => B L (a s) (b s) := by
  obtain ⟨Ma, hMa⟩ := isCompact_Icc.exists_bound_of_continuousOn (PathIn.continuousOn_lift pa)
  obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn (PathIn.continuousOn_lift pb)
  have ba : ∀ s ∈ Icc 0 δ, normRho ρ L (a s) ≤ Ma := fun s hs => by
    rw [← norm_lift (pa.inX hs)]
    exact hMa s hs
  have bb : ∀ s ∈ Icc 0 δ, normRho ρ L (b s) ≤ Mb := fun s hs => by
    rw [← norm_lift (pb.inX hs)]
    exact hMb s hs
  have gain : 0 < Real.exp 1 * (ρ - σ) := mul_pos (Real.exp_pos 1) (sub_pos.mpr lt)
  have member : ∀ s ∈ Icc 0 δ, InX σ L (B L (a s) (b s)) := fun s hs =>
    (bilinear_estimate nonneg (Spectrum.inX_of_le lt.le (pa.inX hs)).1
      (Spectrum.inH_of_lt lt (pb.inX hs)).1).2.1
  refine pathIn_of_lift member fun s0 hs0 => ?_
  have Ma0 : 0 ≤ Ma := (norm_nonneg _).trans (hMa s0 hs0)
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have da := tendsto_iff_dist_tendsto_zero.mp (PathIn.continuousOn_lift pa s0 hs0)
  have db := tendsto_iff_dist_tendsto_zero.mp (PathIn.continuousOn_lift pb s0 hs0)
  have limit := (da.mul_const (Mb / (Real.exp 1 * (ρ - σ)))).add
    ((db.div_const (Real.exp 1 * (ρ - σ))).const_mul Ma)
  rw [zero_mul, zero_div, mul_zero, add_zero] at limit
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ limit
  filter_upwards [self_mem_nhdsWithin] with s hs
  show dist (lift σ L (B L (a s) (b s))) (lift σ L (B L (a s0) (b s0))) ≤ _
  have fa := pa.inX hs
  have fa0 := pa.inX hs0
  have fb := pb.inX hs
  have fb0 := pb.inX hs0
  obtain ⟨-, bound⟩ := normRho_B_sub_le nonneg (Spectrum.inX_of_le lt.le fa).1
    (Spectrum.inX_of_le lt.le fa0).1 (Spectrum.inH_of_lt lt fb).1 (Spectrum.inH_of_lt lt fb0).1
  rw [dist_lift (member s hs) (member s0 hs0), dist_lift fa fa0, dist_lift fb fb0]
  refine bound.trans (add_le_add ?_ ?_)
  · exact mul_le_mul (Spectrum.inX_of_le lt.le (fa.sub fa0)).2
      ((Spectrum.inH_of_lt lt fb).2.trans (div_le_div_of_nonneg_right (bb s hs) gain.le))
      (H_nonneg σ L _) (normRho_nonneg ρ L _)
  · exact mul_le_mul ((Spectrum.inX_of_le lt.le fa0).2.trans (ba s0 hs0))
      (Spectrum.inH_of_lt lt (fb.sub fb0)).2 (H_nonneg σ L _) Ma0

/-- For `0 < ρ` the coefficients of the convection of two paths in `X_ρ` are continuous on
`[0, δ]`. -/
theorem PathIn.continuousOn_B {ρ δ : ℝ} {L : Lengths} {a b : ℝ → Coeff} (radius : 0 < ρ)
    (pa : PathIn ρ L δ a) (pb : PathIn ρ L δ b) (l : Mode) :
    ContinuousOn (fun s => B L (a s) (b s) l) (Icc 0 δ) :=
  Local.PathIn.continuousOn_coeff
    (PathIn.bilinear (half_pos radius).le (half_lt_self radius) pa pb) l

/-- For a solution in `X_ρ`, `0 ≤ ρ`, the coefficients of `B(u, u)` are continuous on `[0, T]`.
The solenoidality carried by `Solves` puts the derivative on the output mode, so no moment of
`u` enters. -/
theorem Solves.continuousOn_B {nu ρ M T : ℝ} {L : Lengths} {u0 : Coeff} {g u : ℝ → Coeff}
    (radius : 0 ≤ ρ) (sol : Solves nu ρ L M u0 g T u) (l : Mode) :
    ContinuousOn (fun s => B L (u s) (u s) l) (Icc 0 T) :=
  Admissible.continuousOn_B (A := M) (Bb := M)
    { radius := radius
      path_a := sol.1
      path_b := sol.1
      solenoidal := fun s hs => (sol.2 s hs).2.2.1
      bound_a := fun s hs => (sol.2 s hs).2.2.2.1
      bound_b := fun s hs => (sol.2 s hs).2.2.2.1 } l

/-! ### The termwise operators are the true derivatives -/

/-- At a positive radius the second moment is summable:
`|kappa l|^2 |z l| ≤ A_ρ(z) |kappa l|^2 e^{-ρ |kappa l|}`. -/
theorem summable_second {ρ : ℝ} {L : Lengths} {z : Coeff} (radius : 0 < ρ)
    (finite : InX ρ L z) : Summable fun l => ‖kappa L l‖ ^ 2 * ‖z l‖ :=
  ((Spectrum.summable_weight_inv radius L 2).mul_left (normRho ρ L z)).of_nonneg_of_le
    (fun l => by positivity) fun l =>
      (mul_le_mul_of_nonneg_left (Spectrum.norm_le_exp finite l)
        (sq_nonneg ‖kappa L l‖)).trans_eq (by ring)

/-- At a positive radius every partial derivative `y ↦ Du(y) e_j` of the reconstructed field
is differentiable, and the termwise Laplacian is the sum of the true second partial
derivatives, `Δu(x) = ∑_j D(Du(·) e_j)(x) e_j`. -/
theorem laplacian_eq_fderiv {ρ : ℝ} {L : Lengths} {z : Coeff} (radius : 0 < ρ)
    (finite : InX ρ L z) :
    (∀ j, Differentiable ℝ fun y => fderiv ℝ (field L z) y (Pi.single j 1)) ∧
      ∀ x, laplacian L z x =
        ∑ j, fderiv ℝ (fun y => fderiv ℝ (field L z) y (Pi.single j 1)) x (Pi.single j 1) := by
  have finite0 := Trace.inX_zero radius.le finite
  have moment := inH_zero radius finite
  have second := summable_second radius finite
  have finite_j : ∀ j, InX 0 L (partialCoeff L z j) := fun j =>
    inX_zero_of_le (summable_moment moment) (norm_partialCoeff_le L z j)
  have moment_j : ∀ j, InH 0 L (partialCoeff L z j) := fun j =>
    second.of_nonneg_of_le
      (fun l => mul_nonneg (mul_nonneg (weight_pos 0 L l).le (norm_nonneg _)) (norm_nonneg _))
      fun l => by
      rw [Trace.weight_zero, one_mul, sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_partialCoeff_le L z j l) (norm_nonneg _)
  have partial_eq : ∀ j, (fun y => fderiv ℝ (field L z) y (Pi.single j 1)) =
      field L (partialCoeff L z j) := fun j => funext fun y => by
    rw [gradient_eq_fderiv finite0 moment, gradient_eq_field]
  refine ⟨fun j => by rw [partial_eq]; exact differentiable_field (moment_j j), fun x => ?_⟩
  rw [(laplacian_eq_second moment second x).2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [partial_eq, gradient_eq_fderiv (finite_j j) (moment_j j)]

/-- The termwise convection is `∑_i a_i Db(x) e_i`, with the true derivative of `b`. -/
theorem convection_eq_fderiv {L : Lengths} {a b : Coeff} (finite : InX 0 L b)
    (moment : InH 0 L b) (x : Fin 3 → ℝ) :
    convection L a b x = ∑ i, field L a x i • fderiv ℝ (field L b) x (Pi.single i 1) := by
  simp only [convection, gradient_eq_fderiv finite moment]

/-- At a positive radius, for solenoidal `z`, the components of the termwise gradient of the
reconstructed pressure of `pressure z z` are its partial derivatives. -/
theorem pressure_hasDerivAt {ρ : ℝ} {L : Lengths} {z : Coeff} (radius : 0 < ρ)
    (finite : InX ρ L z) (solenoidal : Solenoidal L z) (x : Fin 3 → ℝ) (j : Fin 3) :
    HasDerivAt (fun s : ℝ => pressureField L (pressure L z z) (x + s • Pi.single j 1))
      (pressureGradient L (pressure L z z) x j) 0 := by
  have finite0 := Trace.inX_zero radius.le finite
  exact hasDerivAt_pressureField (pressure_estimate le_rfl finite0 finite0).2.1
    (convection_eq_B_sub_grad finite0 (inH_zero radius finite) solenoidal x).1 x j

/-- A solenoidal field with `A_0` and the first moment finite is divergence free at every
point, with the true derivative: `∑_i (Du(x) e_i)_i = 0`. -/
theorem divergence_eq_zero {L : Lengths} {z : Coeff} (finite : InX 0 L z) (moment : InH 0 L z)
    (solenoidal : Solenoidal L z) (x : Fin 3 → ℝ) :
    ∑ i, fderiv ℝ (field L z) x (Pi.single i 1) i = 0 := by
  simp_rw [gradient_eq_fderiv finite moment]
  have coordinate : ∀ i, HasSum
      (fun l => ((Complex.I * ((kappa L l i : ℝ) : ℂ) * wave L l x) • z l) i)
      (gradient L z i x i) := fun i => by
    have whole := gradient_hasSum moment i x
    rw [← whole.tsum_eq, tsum_coordinate whole.summable]
    exact (Summable.of_norm_bounded (summable_moment moment) fun l =>
      (PiLp.norm_apply_le _ i).trans (norm_gradient_term_le L z i l x)).hasSum
  refine (hasSum_sum (s := Finset.univ) fun i _ => coordinate i).unique ?_
  convert hasSum_zero using 1
  funext l
  simp only [PiLp.smul_apply, smul_eq_mul]
  calc ∑ i, Complex.I * ((kappa L l i : ℝ) : ℂ) * wave L l x * z l i
      = Complex.I * wave L l x * ∑ i, ((kappa L l i : ℝ) : ℂ) * z l i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [solenoidal l, mul_zero]

/-! ### Certified solutions are classical -/

/-- Every certified solution is classical. For `0 < ν`, `0 < ρ`, a real, mean-zero, solenoidal
mild solution `u` on `[0, T]` in `X_ρ`, bounded there by `M` (`Solves`), with a forcing path `g`
in `X_ρ` on `[0, T]` (`ForcingPath.path`, or `EnergyIdentity.pathIn_const` for a constant
forcing), at every `t ∈ (0, T)` and every `x`, with `p` the reconstructed `pressure (u t) (u t)`:
`∂_t u(t, x) = ν Δu - (u · ∇) u - ∇p + g`; the termwise `Δu(x)` is `∑_j D(Du(·) e_j)(x) e_j`,
the termwise `(u · ∇) u (x)` is `∑_i u_i(x) Du(x) e_i` and the components of the termwise `∇p(x)`
are the partial derivatives of `p` at `x`; `u t` is divergence free at `x`, differentiable, with
differentiable partial derivatives; `u(t, x)` and `p(x)` are real. Divergence and reality are the
pointwise reading of what `Solves` assumes of the coefficients. The statement is pointwise in
`(t, x)`: it asserts no joint continuity of the derivatives and no Fréchet derivative of `p`. -/
theorem Solves.classical {nu ρ M T : ℝ} {L : Lengths} {u0 : Coeff} {g u : ℝ → Coeff}
    (viscous : 0 < nu) (radius : 0 < ρ) (sol : Solves nu ρ L M u0 g T u)
    (forcing : PathIn ρ L T g) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : Fin 3 → ℝ) :
    HasDerivAt (fun s => field L (u s) x)
      ((nu : ℂ) • laplacian L (u t) x - convection L (u t) (u t) x -
        pressureGradient L (pressure L (u t) (u t)) x + field L (g t) x) t ∧
    laplacian L (u t) x =
      ∑ j, fderiv ℝ (fun y => fderiv ℝ (field L (u t)) y (Pi.single j 1)) x (Pi.single j 1) ∧
    convection L (u t) (u t) x =
      ∑ i, field L (u t) x i • fderiv ℝ (field L (u t)) x (Pi.single i 1) ∧
    (∀ j, HasDerivAt
      (fun s : ℝ => pressureField L (pressure L (u t) (u t)) (x + s • Pi.single j 1))
      (pressureGradient L (pressure L (u t) (u t)) x j) 0) ∧
    ∑ i, fderiv ℝ (field L (u t)) x (Pi.single i 1) i = 0 ∧
    Differentiable ℝ (field L (u t)) ∧
    (∀ j, Differentiable ℝ fun y => fderiv ℝ (field L (u t)) y (Pi.single j 1)) ∧
    (∀ i, (field L (u t) x i).im = 0) ∧ (pressureField L (pressure L (u t) (u t)) x).im = 0 := by
  have inside := Ioo_subset_Icc_self ht
  obtain ⟨real, -, solenoidal, -, -⟩ := sol.2 t inside
  have finite := sol.1.inX inside
  have finite0 := Trace.inX_zero radius.le finite
  have moment := inH_zero radius finite
  obtain ⟨partials, laplace⟩ := laplacian_eq_fderiv radius finite
  exact ⟨Spectrum.momentum_balance_of_class viscous radius sol.1 forcing
      (Local.PathIn.continuousOn_coeff forcing) (Solves.continuousOn_B radius.le sol)
      (fun s hs => (sol.2 s hs).2.2.2.2) ht solenoidal x, laplace x,
    convection_eq_fderiv finite0 moment x, pressure_hasDerivAt radius finite solenoidal x,
    divergence_eq_zero finite0 moment solenoidal x, differentiable_field moment, partials,
    fun i => Reality.field_real real finite0 x i,
    Reality.pressureField_real (Reality.pressure_isReal real real) x⟩

/-- The pressure of `Solves.classical` is the only one: under its hypotheses, a mean-zero scalar
`q` with summable gradient coefficients closes `∂_t u = ν Δu - (u · ∇) u - ∇q + g` at time `t`
and every `x` if and only if `q = pressure (u t) (u t)`. -/
theorem Solves.pressure_is_physical {nu ρ M T : ℝ} {L : Lengths} {u0 : Coeff}
    {g u : ℝ → Coeff} (viscous : 0 < nu) (radius : 0 < ρ) (sol : Solves nu ρ L M u0 g T u)
    (forcing : PathIn ρ L T g) {t : ℝ} (ht : t ∈ Ioo 0 T) {q : Scalar} (mean : q 0 = 0)
    (finite_q : InX 0 L (gradCoeff L q)) :
    (∀ x, HasDerivAt (fun s => field L (u s) x)
      ((nu : ℂ) • laplacian L (u t) x - convection L (u t) (u t) x -
        pressureGradient L q x + field L (g t) x) t) ↔ q = pressure L (u t) (u t) :=
  Field.pressure_is_physical_class viscous radius sol.1 forcing
    (Local.PathIn.continuousOn_coeff forcing) (Solves.continuousOn_B radius.le sol)
    (fun s hs => (sol.2 s hs).2.2.2.2) ht (sol.2 t (Ioo_subset_Icc_self ht)).2.2.1 mean finite_q

end Navier.Stokes3Analytic.ClassicalSolution

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.ClassicalSolution.B_sub_left_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ClassicalSolution.B_sub_left_of

/-- info: 'Navier.Stokes3Analytic.ClassicalSolution.B_sub_right_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ClassicalSolution.B_sub_right_of

/-- info: 'Navier.Stokes3Analytic.ClassicalSolution.inH_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ClassicalSolution.inH_sub

/-- info: 'Navier.Stokes3Analytic.ClassicalSolution.H_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ClassicalSolution.H_nonneg

/-- info: 'Navier.Stokes3Analytic.ClassicalSolution.normRho_B_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ClassicalSolution.normRho_B_sub_le

/-- info: 'Navier.Stokes3Analytic.ClassicalSolution.PathIn.bilinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ClassicalSolution.PathIn.bilinear

/-- info: 'Navier.Stokes3Analytic.ClassicalSolution.PathIn.continuousOn_B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ClassicalSolution.PathIn.continuousOn_B

/-- info: 'Navier.Stokes3Analytic.ClassicalSolution.Solves.continuousOn_B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ClassicalSolution.Solves.continuousOn_B

/-- info: 'Navier.Stokes3Analytic.ClassicalSolution.summable_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ClassicalSolution.summable_second

/-- info: 'Navier.Stokes3Analytic.ClassicalSolution.laplacian_eq_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ClassicalSolution.laplacian_eq_fderiv

/-- info: 'Navier.Stokes3Analytic.ClassicalSolution.convection_eq_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ClassicalSolution.convection_eq_fderiv

/-- info: 'Navier.Stokes3Analytic.ClassicalSolution.pressure_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ClassicalSolution.pressure_hasDerivAt

/-- info: 'Navier.Stokes3Analytic.ClassicalSolution.divergence_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ClassicalSolution.divergence_eq_zero

/-- info: 'Navier.Stokes3Analytic.ClassicalSolution.Solves.classical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ClassicalSolution.Solves.classical

/-- info: 'Navier.Stokes3Analytic.ClassicalSolution.Solves.pressure_is_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ClassicalSolution.Solves.pressure_is_physical
