import Navier.Stokes3Analytic.TailBarrier

/-! Theorem G gives the energy trap around a finite steady centre.

On every partial solution from the datum `u_T` the energy leg `EnergyIdentity.energy_trap`
keeps `√E(u - z) ≤ δ`, the conversion `TailBarrier.normRho_lowPart_le` turns it into
`A_σ(P_N (u - z)) ≤ x`, and `TailBarrier.tail_barrier_energy` keeps `A_σ(u - z) < R` and
`A_σ(Q_N (u - z)) < R - x`; hence the a priori bound `A_σ(u) ≤ S + R` whatever the ball the
partial solution was built in (`trap_bounds`). `Global.solves_halfline` turns this uniform
bound into one half-line solution in the ball of radius `S + R`, unique on every `[0, T]` among
continuous solenoidal mild paths (`global_trap`). The step of `Global.step_constants` is uniform
because the bound is. -/

namespace Navier.Stokes3Analytic.CentreTrap

open Set Bilinear Mild Local Gluing Energy EnergyIdentity Lattice TailBarrier

/-- The a priori bounds of Theorem G on one partial solution from `u_T`: the energy trap, the
tail below `R - x` and the class bound `A_σ(u) ≤ S + R` on `[0, T]`. -/
theorem trap_bounds {nu σ M T α ε δ S R N x d E : ℝ} {L : Lengths} {Λ : AddSubgroup Mode}
    {s0 : Finset Mode} {uT g0 z : Coeff} {u : ℝ → Coeff} (viscous : 0 < nu) (radius : 0 < σ)
    (cutoff : 0 < N) (gfinite : InX σ L g0) (support : Supported Λ uT)
    (gsupport : Supported Λ g0) (zsupport : Supported Λ z) (hz : FiniteSupport s0 z)
    (szl : Solenoidal L z) (rz : IsReal z) (mz : MeanZero z) (coercive : Coercive nu L Λ z α)
    (rate : 0 < α) (resid : Real.sqrt (energy (residual nu L g0 z)) ≤ ε)
    (centre : normRho σ L z ≤ S) (positive : 0 < δ) (conversion : lowConst σ L Λ N * δ ≤ x)
    (initialTail : normRho σ L (highPart L N (uT - z)) ≤ d)
    (tail : residualTail nu σ L N (residual nu L g0 z) ≤ E) (R0 : 0 < R)
    (gate : x + d + E + tailJ nu N * (2 * S * R + R ^ 2) < R)
    (entrance : Real.sqrt (energy (uT - z)) ≤ δ) (energyGate : ε ≤ α * δ)
    (sol : Solves nu σ L M uT (fun _ => g0) T u) :
    ∀ t ∈ Icc 0 T, Real.sqrt (energy (u t - z)) ≤ δ ∧
      normRho σ L (highPart L N (u t - z)) < R - x ∧ normRho σ L (u t) ≤ S + R := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have start : u 0 = uT := by rw [(sol.2 0 ⟨le_rfl, hT⟩).2.2.2.2, mild_zero]
  have energyBound := energy_trap viscous radius gfinite sol support gsupport zsupport hz szl rz
    mz coercive rate resid positive energyGate le_rfl (by rw [start]; exact entrance)
  obtain ⟨close, high⟩ := tail_barrier_energy viscous radius.le cutoff gfinite hz szl mz sol
    support gsupport zsupport le_rfl centre R0 energyBound conversion
    (by rw [start]; exact initialTail) tail gate t ht
  have zX : InX σ L z := FiniteSupport.inX hz
  have split : normRho σ L (u t) ≤ normRho σ L z + normRho σ L (u t - z) := by
    have := normRho_add_le zX ((sol.1.inX ht).sub zX)
    rwa [add_sub_cancel] at this
  exact ⟨energyBound t ht, by linarith, by linarith⟩

/-- Theorem G, the global trap around a finite centre. On a lattice `Λ`, for a real mean-zero
solenoidal datum `u_T` and forcing `g` in `X_σ`, `σ > 0`, and a finite real mean-zero solenoidal
centre `z` with `Q_z ≥ α E` (`0 < α`), `√E(r_z) ≤ ε ≤ α δ`, `A_σ(z) ≤ S`, the entrance
`√E(u_T - z) ≤ δ`, `C_N δ ≤ x`, `A_σ(Q_N (u_T - z)) ≤ d`, the residual tail `≤ E` and the gate
`x + d + E + J (2 S R + R²) < R`, `R > 0`: one mild path solves on every `[0, T]` in the ball of
radius `S + R`, with `√E(u t - z) ≤ δ`, `A_σ(Q_N (u t - z)) < R - x` and `A_σ(u t) ≤ S + R` for
all `t ≥ 0`, and it is unique on every `[0, T]` among continuous solenoidal mild paths. -/
theorem global_trap {nu σ α ε δ S R N x d E : ℝ} {L : Lengths} {Λ : AddSubgroup Mode}
    {s0 : Finset Mode} {uT g0 z : Coeff} (viscous : 0 < nu) (radius : 0 < σ) (cutoff : 0 < N)
    (finite : InX σ L uT) (real : IsReal uT) (mean : MeanZero uT) (solenoidal : Solenoidal L uT)
    (support : Supported Λ uT) (gfinite : InX σ L g0) (greal : IsReal g0) (gmean : MeanZero g0)
    (gsolenoidal : Solenoidal L g0) (gsupport : Supported Λ g0) (zsupport : Supported Λ z)
    (hz : FiniteSupport s0 z) (szl : Solenoidal L z) (rz : IsReal z) (mz : MeanZero z)
    (coercive : Coercive nu L Λ z α) (rate : 0 < α)
    (resid : Real.sqrt (energy (residual nu L g0 z)) ≤ ε) (centre : normRho σ L z ≤ S)
    (positive : 0 < δ) (conversion : lowConst σ L Λ N * δ ≤ x)
    (initialTail : normRho σ L (highPart L N (uT - z)) ≤ d)
    (tail : residualTail nu σ L N (residual nu L g0 z) ≤ E) (R0 : 0 < R)
    (gate : x + d + E + tailJ nu N * (2 * S * R + R ^ 2) < R)
    (entrance : Real.sqrt (energy (uT - z)) ≤ δ) (energyGate : ε ≤ α * δ) :
    ∃ u : ℝ → Coeff, (∀ T, 0 ≤ T → Solves nu σ L (S + R) uT (fun _ => g0) T u) ∧
      (∀ t, 0 ≤ t → Real.sqrt (energy (u t - z)) ≤ δ ∧
        normRho σ L (highPart L N (u t - z)) < R - x ∧ normRho σ L (u t) ≤ S + R) ∧
      ∀ T, 0 ≤ T → ∀ v, PathIn σ L T v → (∀ s ∈ Icc 0 T, Solenoidal L (v s)) →
        (∀ t ∈ Icc 0 T, v t = mild nu L uT (fun _ => g0) v t) → ∀ t ∈ Icc 0 T, v t = u t := by
  have zX : InX σ L z := FiniteSupport.inX hz
  have S0 : 0 ≤ S := (normRho_nonneg σ L z).trans centre
  have E0 : 0 ≤ E := (tsum_nonneg fun l => div_nonneg (term_nonneg σ L _ l)
    (by positivity)).trans tail
  have J0 : 0 ≤ tailJ nu N * (2 * S * R + R ^ 2) := by unfold tailJ; positivity
  have wX : InX σ L (uT - z) := finite.sub zX
  have low : normRho σ L (lowPart L N (uT - z)) ≤ x :=
    (normRho_lowPart_le (support.sub zsupport) (Local.MeanZero.sub mean mz)
      (inE_of_inX radius.le wX)).trans
      ((mul_le_mul_of_nonneg_left entrance (Real.sqrt_nonneg _)).trans conversion)
  have initial : normRho σ L uT ≤ S + R := by
    have := normRho_add_le zX wX
    rw [add_sub_cancel, normRho_split (N := N) wX] at this
    linarith
  have bounds := fun {M T : ℝ} {v : ℝ → Coeff} (sol : Solves nu σ L M uT (fun _ => g0) T v) =>
    trap_bounds viscous radius cutoff gfinite support gsupport zsupport hz szl rz mz coercive rate
      resid centre positive conversion initialTail tail R0 gate entrance energyGate sol
  obtain ⟨u, solves, unique⟩ := Global.solves_halfline viscous radius.le finite real mean
    solenoidal (by linarith) initial
    (fun _ _ => ForcingPath.const gfinite greal gmean gsolenoidal le_rfl)
    fun _ _ v sol t ht => (bounds sol t ht).2.2
  exact ⟨u, solves, fun t ht => bounds (solves t ht) t ⟨ht, le_rfl⟩, unique⟩

end Navier.Stokes3Analytic.CentreTrap

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.CentreTrap.trap_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.CentreTrap.trap_bounds

/-- info: 'Navier.Stokes3Analytic.CentreTrap.global_trap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.CentreTrap.global_trap
