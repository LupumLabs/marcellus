import Navier.Stokes3Analytic.Global
import Navier.Stokes3Analytic.Spectrum

/-! Uniqueness among competitors continuous into the unweighted Wiener space `X_0`.

The weights `exp (σ |κ|)` increase with the radius, so a path continuous into `X_ρ` is
continuous into `X_σ` for every `σ ≤ ρ`, and in particular into `X_0`. Ambient uniqueness
holds at every radius `ρ ≥ 0` with no bound assumed, so it holds at radius `0`: a competitor
that is merely a continuous solenoidal mild solution in `X_0` agrees with the certified
solution, whose own path descends to `X_0`. The uniqueness clauses of `Gluing.exists_through`,
`Error.exists_through_fixture_referenceC_real`, `Global.solves_halfline` and
`Global.global_from_terminal_wtrap` strengthen accordingly; the existence halves are unchanged. -/

namespace Navier.Stokes3Analytic.Uniqueness

open Set MeasureTheory Filter Topology Bilinear Mild Local Gluing Regularity Dissipation
  Continuation Moment Lattice
open scoped ENNReal

/-! ### Descending the radius -/

/-- A path continuous into `X_ρ` is continuous into `X_σ` for `σ ≤ ρ`. -/
theorem pathIn_of_le {σ ρ T : ℝ} {L : Lengths} {a : ℝ → Coeff} (le : σ ≤ ρ)
    (pa : PathIn ρ L T a) : PathIn σ L T a := by
  have member : ∀ s ∈ Icc 0 T, InX σ L (a s) := fun s hs =>
    (Spectrum.inX_of_le le (pa.inX hs)).1
  refine pathIn_of_lift member ?_
  have ca := PathIn.continuousOn_lift pa
  rw [Metric.continuousOn_iff] at ca ⊢
  intro t ht ε hε
  obtain ⟨η, hη, near⟩ := ca t ht ε hε
  refine ⟨η, hη, fun s hs hst => ?_⟩
  have close := near s hs hst
  rw [dist_lift (pa.inX hs) (pa.inX ht)] at close
  rw [dist_lift (member s hs) (member t ht)]
  exact (Spectrum.inX_of_le le ((pa.inX hs).sub (pa.inX ht))).2.trans_lt close

/-- A path continuous into `X_ρ`, `ρ ≥ 0`, is continuous into `X_0`. -/
theorem pathIn_zero {ρ T : ℝ} {L : Lengths} {a : ℝ → Coeff} (radius : 0 ≤ ρ)
    (pa : PathIn ρ L T a) : PathIn 0 L T a :=
  pathIn_of_le radius pa

/-- A solution in the `ρ`-ball of radius `M` solves in the `σ`-ball of radius `M` for `σ ≤ ρ`.
`Solves` asks nothing of the forcing, so no hypothesis on `g` is needed. -/
theorem solves_of_le {nu σ ρ M T : ℝ} {L : Lengths} {u0 : Coeff} {g u : ℝ → Coeff}
    (le : σ ≤ ρ) (sol : Solves nu ρ L M u0 g T u) : Solves nu σ L M u0 g T u := by
  refine ⟨pathIn_of_le le sol.1, fun t ht => ?_⟩
  obtain ⟨r, m, s, b, e⟩ := sol.2 t ht
  exact ⟨r, m, s, (Spectrum.inX_of_le le (sol.1.inX ht)).2.trans b, e⟩

/-! ### Uniqueness in `X_0` -/

/-- A continuous solenoidal mild solution in `X_0` agrees with a solution at radius `ρ ≥ 0`. -/
theorem unique_wiener {nu ρ M T : ℝ} {L : Lengths} {u0 : Coeff} {g u w : ℝ → Coeff}
    (viscous : 0 < nu) (radius : 0 ≤ ρ) (sol : Solves nu ρ L M u0 g T u)
    (pw : PathIn 0 L T w) (sw : ∀ s ∈ Icc 0 T, Solenoidal L (w s))
    (ew : ∀ t ∈ Icc 0 T, w t = mild nu L u0 g w t) : ∀ t ∈ Icc 0 T, w t = u t :=
  unique_ambient viscous le_rfl pw (pathIn_zero radius sol.1) sw
    (fun s hs => (sol.2 s hs).2.2.1) ew fun s hs => (sol.2 s hs).2.2.2.2

/-! ### Strengthened uniqueness clauses -/

/-- `Gluing.exists_through` with the competitor continuous into `X_0`. -/
theorem exists_through_wiener {nu ρ δ T M G K0 Jd : ℝ} {n : ℕ} {L : Lengths} {u0 : Coeff}
    {g : ℝ → Coeff} (viscous : 0 < nu) (radius : 0 ≤ ρ) (length : 0 < δ) (horizon : T = n * δ)
    (finite : InX ρ L u0) (real : IsReal u0) (mean : MeanZero u0) (solenoidal : Solenoidal L u0)
    (initial : normRho ρ L u0 ≤ K0) (source : ForcingPath ρ L T G g) (kernel : J nu δ ≤ Jd)
    (selfMap : K0 + δ * G + Jd * M ^ 2 ≤ M) (contraction : 2 * M * Jd < 1)
    (restart : ∀ k : ℕ, 0 < k → k < n → ∀ u, Solves nu ρ L M u0 g (k * δ) u →
      normRho ρ L (u (k * δ)) ≤ K0) :
    ∃ u, Solves nu ρ L M u0 g T u ∧ ∀ v, PathIn 0 L T v → (∀ s ∈ Icc 0 T, Solenoidal L (v s)) →
      (∀ t ∈ Icc 0 T, v t = mild nu L u0 g v t) → ∀ t ∈ Icc 0 T, v t = u t := by
  obtain ⟨u, sol, -⟩ := exists_through viscous radius length horizon finite real mean solenoidal
    initial source kernel selfMap contraction restart
  exact ⟨u, sol, fun _ pv sv ev => unique_wiener viscous radius sol pv sv ev⟩

/-- The real-class fixture on `[0, 1/5]`, the class of the N4 certificate, unique among
continuous solenoidal mild solutions in `X_0`. -/
theorem exists_through_fixture_referenceC_real_wiener {ρ : ℝ} {m : ℕ} {L : Lengths}
    {Λ : AddSubgroup Mode}
    {u0 : Coeff} {g v : ℝ → Coeff} {d : ℕ → ℝ → Coeff} (c : ChainC (1/20) m) (radius : 0 ≤ ρ)
    (finite : InX ρ L u0) (real : IsReal u0) (mean : MeanZero u0) (solenoidal : Solenoidal L u0)
    (initial : normRho ρ L u0 ≤ 1) (source : ForcingPath ρ L (1/5) (453/250) g)
    (start : c.time 0 = 0) (finish : c.time m = 1/5) (pv : PathIn ρ L (1/5) v)
    (sv : ∀ s ∈ Icc 0 (1/5 : ℝ), Solenoidal L (v s))
    (mv : ∀ s ∈ Icc 0 (1/5 : ℝ), MeanZero (v s)) (l0 : Lattice.Supported Λ u0)
    (lg : ∀ s ∈ Icc 0 (1/5 : ℝ), Lattice.Supported Λ (g s))
    (lv : ∀ s ∈ Icc 0 (1/5 : ℝ), Lattice.Supported Λ (v s))
    (rv : ∀ s ∈ Icc 0 (1/5 : ℝ), IsReal (v s))
    (hC : ∀ i < m, ∀ p q, p ∈ Λ → q ∈ Λ → p ≠ 0 → q ≠ 0 → Kernel.kernelReal ρ L p q ≤ c.C i)
    (cd : ∀ i < m, ∀ l,
      ContinuousOn (fun s => d i s l) (Icc (c.time i) (c.time i + (c.step i).h)))
    (fd : ∀ i < m, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h), InX ρ L (d i s))
    (reference : ∀ i < m, ∀ l, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h),
      ∀ t ∈ Icc (c.time i) (c.time i + (c.step i).h), s ≤ t →
      v t l = (heat (1/20) (t - s) L l : ℂ) • v s l +
        ∫ τ in s..t, (heat (1/20) (t - τ) L l : ℂ) • (g τ l - B L (v τ) (v τ) l + d i τ l))
    (velocity : ∀ i < m, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h),
      normRho ρ L (v s) ≤ (c.step i).V)
    (hv : ∀ i < m, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h), InH ρ L (v s))
    (damping : ∀ i < m, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h),
      H ρ L (v s) ≤ (c.step i).D)
    (residual : ∀ i < m, ∀ s ∈ Icc (c.time i) (c.time i + (c.step i).h),
      normRho ρ L (d i s) ≤ (c.step i).ε)
    (finite_v : ∀ i < m,
      ∫⁻ r in Ioc (c.time i) (c.time i + (c.step i).h), dissipation ρ L (v r) ≠ ∞)
    (check : ∀ i < m, (c.step i).V + (c.step i).b ≤ 1)
    (initial_error : normRho ρ L (u0 - v 0) ≤ (c.step 0).r) :
    ∃ u, Gluing.Solves (1/20) ρ L 2 u0 g (1/5) u ∧ ∀ w, PathIn 0 L (1/5) w →
      (∀ s ∈ Icc 0 (1/5 : ℝ), Solenoidal L (w s)) →
      (∀ t ∈ Icc 0 (1/5 : ℝ), w t = mild (1/20) L u0 g w t) →
        ∀ t ∈ Icc 0 (1/5 : ℝ), w t = u t := by
  obtain ⟨u, sol, -⟩ := Error.exists_through_fixture_referenceC_real c radius finite real mean
    solenoidal initial source start finish pv sv mv l0 lg lv rv hC cd fd reference velocity hv
    damping residual finite_v check initial_error
  exact ⟨u, sol, fun _ pw sw ew => unique_wiener (by norm_num) radius sol pw sw ew⟩

/-- `Global.solves_halfline` with the competitor continuous into `X_0` on every `[0, T]`. -/
theorem solves_halfline_wiener {nu ρ G Kinf : ℝ} {L : Lengths} {u0 : Coeff} {g : ℝ → Coeff}
    (viscous : 0 < nu) (radius : 0 ≤ ρ) (finite : InX ρ L u0) (real : IsReal u0)
    (mean : MeanZero u0) (solenoidal : Solenoidal L u0) (ceiling : 0 < Kinf)
    (initial : normRho ρ L u0 ≤ Kinf) (source : ∀ T, 0 ≤ T → ForcingPath ρ L T G g)
    (bound : ∀ T, 0 ≤ T → ∀ u, Solves nu ρ L (2 * Kinf) u0 g T u →
      ∀ t ∈ Icc 0 T, normRho ρ L (u t) ≤ Kinf) :
    ∃ u : ℝ → Coeff, (∀ T, 0 ≤ T → Solves nu ρ L Kinf u0 g T u) ∧
      ∀ T, 0 ≤ T → ∀ v, PathIn 0 L T v → (∀ s ∈ Icc 0 T, Solenoidal L (v s)) →
        (∀ t ∈ Icc 0 T, v t = mild nu L u0 g v t) → ∀ t ∈ Icc 0 T, v t = u t := by
  obtain ⟨u, solves, -⟩ := Global.solves_halfline viscous radius finite real mean solenoidal
    ceiling initial source bound
  exact ⟨u, solves, fun T hT _ pv sv ev => unique_wiener viscous radius (solves T hT) pv sv ev⟩

/-- `Global.global_from_terminal_wtrap` with the competitor continuous into `X_0`
on every `[0, T]`. -/
theorem global_from_terminal_wtrap_wiener {Λ : AddSubgroup Mode} {nu ρ k0 r K Kinf G FW : ℝ}
    {L : Lengths} {uT g0 : Coeff} (viscous : 0 < nu) (radius : 0 ≤ ρ) (positive : 0 < k0)
    (gap : ∀ l ∈ Λ, l ≠ 0 → k0 ≤ ‖kappa L l‖)
    (finite : InX ρ L uT) (real : IsReal uT) (mean : MeanZero uT) (solenoidal : Solenoidal L uT)
    (support : Supported Λ uT)
    (gfinite : InX ρ L g0) (greal : IsReal g0) (gmean : MeanZero g0)
    (gsolenoidal : Solenoidal L g0) (gsupport : Supported Λ g0)
    (forcingA : normRho ρ L g0 ≤ G) (forcingW : W ρ L g0 ≤ FW)
    (terminalA : normRho ρ L uT ≤ K) (terminalW : W ρ L uT ≤ r)
    (r_pos : 0 < r) (viscousMargin : r < nu) (trap : FW ≤ k0 ^ 2 * r * (nu - r))
    (ceiling0 : K ≤ Kinf) (ceilingForce : G ≤ (nu - r) * k0 ^ 2 * Kinf)
    (ceiling_pos : 0 < Kinf) :
    ∃ u : ℝ → Coeff, (∀ T, 0 ≤ T → Solves nu ρ L Kinf uT (fun _ => g0) T u) ∧
      (∀ t, 0 ≤ t → W ρ L (u t) ≤ r) ∧
      ∀ T, 0 ≤ T → ∀ v, PathIn 0 L T v → (∀ s ∈ Icc 0 T, Solenoidal L (v s)) →
        (∀ t ∈ Icc 0 T, v t = mild nu L uT (fun _ => g0) v t) → ∀ t ∈ Icc 0 T, v t = u t := by
  obtain ⟨u, solves, wbound, -⟩ := Global.global_from_terminal_wtrap viscous radius positive gap
    finite real mean solenoidal support gfinite greal gmean gsolenoidal gsupport forcingA
    forcingW terminalA terminalW r_pos viscousMargin trap ceiling0 ceilingForce ceiling_pos
  exact ⟨u, solves, wbound,
    fun T hT _ pv sv ev => unique_wiener viscous radius (solves T hT) pv sv ev⟩

end Navier.Stokes3Analytic.Uniqueness

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.Uniqueness.pathIn_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Uniqueness.pathIn_of_le

/-- info: 'Navier.Stokes3Analytic.Uniqueness.pathIn_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Uniqueness.pathIn_zero

/-- info: 'Navier.Stokes3Analytic.Uniqueness.solves_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Uniqueness.solves_of_le

/-- info: 'Navier.Stokes3Analytic.Uniqueness.unique_wiener' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Uniqueness.unique_wiener

/-- info: 'Navier.Stokes3Analytic.Uniqueness.exists_through_wiener' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Uniqueness.exists_through_wiener

/-- info: 'Navier.Stokes3Analytic.Uniqueness.exists_through_fixture_referenceC_real_wiener' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Uniqueness.exists_through_fixture_referenceC_real_wiener

/-- info: 'Navier.Stokes3Analytic.Uniqueness.solves_halfline_wiener' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Uniqueness.solves_halfline_wiener

/-- info: 'Navier.Stokes3Analytic.Uniqueness.global_from_terminal_wtrap_wiener' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Uniqueness.global_from_terminal_wtrap_wiener
