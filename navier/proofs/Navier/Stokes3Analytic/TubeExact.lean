import Navier.Stokes3Analytic.TubeReplaySound

/-! The tube of Theorem M′ at the exact radius, on partial solutions.

The barrier of `TubeBarrier` needs the solution at a radius `ρ > σ` (`base_tail` differentiates the
tail at `σ` through its second moment, finite only below the solution's radius) and on the whole
span `[0, T]` of the reference. Here the solution lives at `ρ ≥ σ > 0` and on `[0, T']`,
`T' ≤ T`, as the continuation restart needs.

Exact radius: at every `σ' ∈ (0, σ)` the barrier runs with the constants of `σ` (`S`, `Hb`, the
low bound `X`, `η`, the guard `R`, the start), each an upper bound for its `σ'` counterpart since
the weights `exp(σ |kappa|)` grow with the radius (`Spectrum.inX_of_le`, `inH_of_le`); the
envelope `W` does not depend on `σ'`, so `A_σ'(Q_L e) ≤ W`, and `normRho_le_of_lt` passes
`σ' ↑ σ` on the finite partial sums. The strict guard at `σ` is direct, not a limit:
`A_σ(e) = A_σ(P_L e) + A_σ(Q_L e) ≤ X + W < R` (`tube_barrier_exact`). The low bound at `σ` is
`lowPart_of_energy`, which needs only `σ ≤ ρ`; it serves at `σ'` through
`A_σ'(P_L e) ≤ A_σ(P_L e) ≤ X`, so `X = C(L, σ) D` stays at `σ` and no monotonicity of `lowConst`
is used, nor of the source of `UpperSlope`, which is the same function at every `σ'`.

Truncation: a cell `[a, b]` with `a ≤ T'` clips to `[a, min b T'] ⊆ [0, T']` (`Cell.clip`), the
reference restricts (`Reference.mono`) and so do the upper solutions (`UpperSlope.mono`); the node
inductions of the energy envelope (`moving_envelope_upto`) and of the barrier
(`tube_barrier_upto`) run over the nodes `τ c ≤ T'`.

`tube_production_upto`: on the production design of `tube_production_datum`, a solution on
`[0, T']` at the radius `1/50` itself, `T' ≤ C h`, satisfies the tube bounds at every time of a
cell up to `T'`, and at `T' = C h` the end values the handoff reads. -/

namespace Navier.Stokes3Analytic.TubeExact

open Set Filter Topology Bilinear Energy EnergyIdentity Mild Local Gluing Lattice TailBarrier
  TubeEnergy BaseTail TubeBarrier

/-! ### The radius -/

/-- `H_σ' ≤ H_σ` for `σ' ≤ σ`. -/
theorem inH_of_le {σ' σ : ℝ} {L : Lengths} {z : Coeff} (le : σ' ≤ σ) (finite : InH σ L z) :
    InH σ' L z ∧ H σ' L z ≤ H σ L z := by
  have term : ∀ l, weight σ' L l * ‖kappa L l‖ * ‖z l‖ ≤ weight σ L l * ‖kappa L l‖ * ‖z l‖ :=
    fun l => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right le (norm_nonneg _))) (norm_nonneg _)) (norm_nonneg _)
  have member : InH σ' L z := finite.of_nonneg_of_le
    (fun l => mul_nonneg (mul_nonneg (weight_pos σ' L l).le (norm_nonneg _)) (norm_nonneg _)) term
  exact ⟨member, member.tsum_le_tsum term finite⟩

/-- The limit in the radius: `A_σ'(w) ≤ B` for every `σ' ∈ (a, σ)` gives `A_σ(w) ≤ B` for
`w ∈ X_σ`. Each finite partial sum is continuous in the radius and at most `A_σ'(w)`. -/
theorem normRho_le_of_lt {a σ B : ℝ} {L : Lengths} {w : Coeff} (hw : InX σ L w) (ha : a < σ)
    (bound : ∀ σ' ∈ Ioo a σ, normRho σ' L w ≤ B) : normRho σ L w ≤ B := by
  refine hw.tsum_le_of_sum_le fun s => ?_
  have cont : Continuous fun r : ℝ => ∑ l ∈ s, weight r L l * ‖w l‖ :=
    continuous_finsetSum _ fun l _ => by unfold weight; fun_prop
  have lim : Tendsto (fun r : ℝ => ∑ l ∈ s, weight r L l * ‖w l‖) (𝓝[<] σ)
      (𝓝 (∑ l ∈ s, weight σ L l * ‖w l‖)) := (cont.tendsto σ).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsLT ha] with r hr
  exact ((Spectrum.inX_of_le hr.2.le hw).1.sum_le_tsum s fun l _ => term_nonneg r L w l).trans
    (bound r hr)

/-! ### Restriction -/

/-- An upper solution stays one on a subinterval and for a smaller source. -/
theorem _root_.Navier.Stokes3Analytic.TubeBarrier.UpperSlope.mono {W f g : ℝ → ℝ} {a b a' b' : ℝ} (h : UpperSlope W f a b) (ha : a ≤ a')
    (hb : b' ≤ b) (le : ∀ x ∈ Ico a' b', g x ≤ f x) : UpperSlope W g a' b' :=
  fun x hx q hq => h x ⟨ha.trans hx.1, hx.2.trans_le hb⟩ q (hq.trans_le (le x hx))

/-- A reference on `[0, T]` is one on `[0, T']`, `T' ≤ T`. -/
theorem _root_.Navier.Stokes3Analytic.TubeEnergy.Reference.mono {L : Lengths} {s0 : Finset Mode} {T T' : ℝ} {v : ℝ → Coeff}
    (ref : Reference L s0 T v) (le : T' ≤ T) : Reference L s0 T' v := by
  have sub : Icc 0 T' ⊆ Icc 0 T := Icc_subset_Icc_right le
  exact ⟨ref.finite, fun l => (ref.continuous l).mono sub, fun r hr => ref.solenoidal r (sub hr),
    fun r hr => ref.real r (sub hr), fun r hr => ref.mean r (sub hr)⟩

/-- A cell `[a, b]` starting by `T'` clips to `[a, min b T'] ⊆ [0, T']`. -/
theorem _root_.Navier.Stokes3Analytic.TubeEnergy.Cell.clip {s0 : Finset Mode} {T T' a b : ℝ} {v dv : ℝ → Coeff}
    (cell : Cell s0 T v dv a b) (ha : a ≤ T') : Cell s0 T' v dv a (min b T') where
  start := cell.start
  order := le_min cell.order ha
  stop := min_le_right _ _
  finite := cell.finite
  continuous l := (cell.continuous l).mono (Icc_subset_Icc_right (min_le_left _ _))
  deriv l r hr := cell.deriv l r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩

/-! ### The energy envelope on a partial solution -/

variable {Λ : AddSubgroup Mode}

/-- `moving_envelope` on a partial solution: with `Solves` on `[0, T']`, `T' ≤ T`, the node bounds
hold at every node `τ c ≤ T'` and the envelope at every time `t ≤ T'` of a cell. -/
theorem moving_envelope_upto {nu ρ M T T' : ℝ} {n : ℕ} {L : Lengths} {s0 : Finset Mode}
    {u0 g0 : Coeff} {u v : ℝ → Coeff} {dv : ℕ → ℝ → Coeff} {τ α ε D : ℕ → ℝ}
    (viscous : 0 < nu) (radius : 0 < ρ) (gfinite : InX ρ L g0)
    (sol : Solves nu ρ L M u0 (fun _ => g0) T' u) (hT : T' ≤ T) (support : Supported Λ u0)
    (gsupport : Supported Λ g0) (ref : Reference L s0 T v)
    (cells : ∀ c < n, Cell s0 T v (dv c) (τ c) (τ (c + 1)))
    (vsupport : ∀ r ∈ Icc 0 T, Supported Λ (v r))
    (coercive : ∀ c < n, ∀ r ∈ Icc (τ c) (τ (c + 1)), Coercive nu L Λ (v r) (α c))
    (rate : ∀ c < n, 0 < α c)
    (resid : ∀ c < n, ∀ r ∈ Icc (τ c) (τ (c + 1)),
      Real.sqrt (energy (strongDefect nu L g0 (dv c r) (v r))) ≤ ε c)
    (start : Real.sqrt (energy (u (τ 0) - v (τ 0))) ≤ D 0)
    (step : ∀ c < n, ε c / α c + (D c - ε c / α c) * Real.exp (-(α c * (τ (c + 1) - τ c))) ≤
      D (c + 1)) :
    (∀ c ≤ n, τ c ≤ T' → Real.sqrt (energy (u (τ c) - v (τ c))) ≤ D c) ∧
      ∀ c < n, ∀ t ∈ Icc (τ c) (τ (c + 1)), t ≤ T' → Real.sqrt (energy (u t - v t)) ≤
        ε c / α c + (D c - ε c / α c) * Real.exp (-(α c * (t - τ c))) := by
  have ref' := ref.mono hT
  have decay : ∀ c < n, τ c ≤ T' → ∀ t ∈ Icc (τ c) (τ (c + 1)), t ≤ T' →
      Real.sqrt (energy (u t - v t)) ≤ ε c / α c +
        (Real.sqrt (energy (u (τ c) - v (τ c))) - ε c / α c) * Real.exp (-(α c * (t - τ c))) := by
    intro c hc hτ t ht htT
    have sub : Icc (τ c) (min (τ (c + 1)) T') ⊆ Icc (τ c) (τ (c + 1)) :=
      Icc_subset_Icc_right (min_le_left _ _)
    exact moving_decay viscous radius gfinite sol support gsupport ref' ((cells c hc).clip hτ)
      (fun r hr => vsupport r ((cells c hc).sub (sub hr))) (fun r hr => coercive c hc r (sub hr))
      (rate c hc) (fun r hr => resid c hc r (sub hr)) t ⟨ht.1, le_min ht.2 htT⟩
  have lift : ∀ c < n, τ c ≤ T' → Real.sqrt (energy (u (τ c) - v (τ c))) ≤ D c →
      ∀ t ∈ Icc (τ c) (τ (c + 1)), t ≤ T' → Real.sqrt (energy (u t - v t)) ≤
        ε c / α c + (D c - ε c / α c) * Real.exp (-(α c * (t - τ c))) :=
    fun c hc hτ node t ht htT => (decay c hc hτ t ht htT).trans (by
      have := mul_le_mul_of_nonneg_right (sub_le_sub_right node (ε c / α c))
        (Real.exp_pos (-(α c * (t - τ c)))).le
      linarith)
  have nodes : ∀ c ≤ n, τ c ≤ T' → Real.sqrt (energy (u (τ c) - v (τ c))) ≤ D c := by
    intro c
    induction c with
    | zero => exact fun _ _ => start
    | succ c ih =>
      intro hc hτ
      have hc' : c < n := hc
      have order := (cells c hc').order
      exact (lift c hc' (order.trans hτ) (ih hc'.le (order.trans hτ)) (τ (c + 1))
        ⟨order, le_rfl⟩ hτ).trans (step c hc')
  exact ⟨nodes, fun c hc t ht htT =>
    lift c hc (ht.1.trans htT) (nodes c hc.le (ht.1.trans htT)) t ht htT⟩

/-! ### First contact at the exact radius -/

/-- First contact on one cell at the exact radius and on a partial solution: the hypotheses of
`tube_barrier` at `0 < σ ≤ ρ`, with `Solves` on `[0, T']`, `a ≤ T' ≤ T`, give its conclusions at
every `t ≤ T'` of the cell. -/
theorem tube_barrier_exact {nu ρ σ M T T' a b S Hb R Lc : ℝ} {L : Lengths} {s0 : Finset Mode}
    {u0 g0 : Coeff} {u v dv : ℝ → Coeff} {X η W : ℝ → ℝ} (viscous : 0 < nu) (pos : 0 < σ)
    (le : σ ≤ ρ) (gfinite : InX ρ L g0) (sol : Solves nu ρ L M u0 (fun _ => g0) T' u)
    (hT : T' ≤ T) (ref : Reference L s0 T v) (cell : Cell s0 T v dv a b) (ha : a ≤ T')
    (hS : ∀ x ∈ Ico a b, normRho σ L (v x) ≤ S) (hH : ∀ x ∈ Ico a b, H σ L (v x) ≤ Hb)
    (hX : ∀ x ∈ Icc a b, x ≤ T' → normRho σ L (lowPart L Lc (u x - v x)) ≤ X x)
    (hη : ∀ x ∈ Ico a b, normRho σ L (highPart L Lc (strongDefect nu L g0 (dv x) (v x))) ≤ η x)
    (cut : (S + R) / (2 * nu) ≤ Lc) (cW : ContinuousOn W (Icc a b))
    (upper : UpperSlope W (fun x => -(nu * Lc ^ 2 - S * Lc - Hb) * W x +
      ((S * Lc + Hb) * X x + Lc * R ^ 2 + η x)) a b)
    (start : normRho σ L (highPart L Lc (u a - v a)) ≤ W a)
    (guard : ∀ t ∈ Icc a b, X t + W t < R) :
    ∀ t ∈ Icc a b, t ≤ T' → normRho σ L (u t - v t) < R ∧
      normRho σ L (highPart L Lc (u t - v t)) ≤ W t := by
  have clip := cell.clip ha
  have ref' := ref.mono hT
  have sub : Icc a (min b T') ⊆ Icc a b := Icc_subset_Icc_right (min_le_left _ _)
  have subo : Ico a (min b T') ⊆ Ico a b := Ico_subset_Ico_right (min_le_left _ _)
  have inσ : ∀ x ∈ Icc a (min b T'), InX σ L (u x - v x) := fun x hx =>
    (Spectrum.inX_of_le le ((sol.1.inX (clip.sub hx)).sub (FiniteSupport.inX (ref.finite x)))).1
  have dσ : ∀ x, InX σ L (strongDefect nu L g0 (dv x) (v x)) := fun x =>
    (FiniteSupport.inX (cell.finite x)).add
      (inX_residual pos.le (Spectrum.inX_of_le le gfinite).1 (ref.finite x))
  have below : ∀ σ' ∈ Ioo 0 σ, ∀ t ∈ Icc a (min b T'),
      normRho σ' L (highPart L Lc (u t - v t)) ≤ W t := by
    intro σ' hσ' t ht
    have le' : σ' ≤ σ := hσ'.2.le
    exact (tube_barrier (X := X) (η := η) viscous hσ'.1.le (hσ'.2.trans_le le) gfinite sol ref'
      clip (fun x hx => (Spectrum.inX_of_le le' (FiniteSupport.inX (ref.finite x))).2.trans
        (hS x (subo hx)))
      (fun x hx => (inH_of_le le' (FiniteSupport.summable (ref.finite x) _)).2.trans
        (hH x (subo hx)))
      (fun x hx => (Spectrum.inX_of_le le' (inX_lowPart (inσ x hx))).2.trans
        (hX x (sub hx) (hx.2.trans (min_le_right _ _))))
      (fun x hx => (Spectrum.inX_of_le le' (inX_highPart (dσ x))).2.trans (hη x (subo hx)))
      cut (cW.mono sub) (upper.mono le_rfl (min_le_left _ _) fun _ _ => le_rfl)
      ((Spectrum.inX_of_le le' (inX_highPart (inσ a ⟨le_rfl, clip.order⟩))).2.trans start)
      (fun t ht => guard t (sub ht)) t ht).2
  intro t ht htT
  have ht' : t ∈ Icc a (min b T') := ⟨ht.1, le_min ht.2 htT⟩
  have high := normRho_le_of_lt (inX_highPart (inσ t ht')) pos fun σ' hσ' => below σ' hσ' t ht'
  have split := normRho_split (N := Lc) (inσ t ht')
  exact ⟨by linarith [hX t ht htT, guard t ht], high⟩

/-- `tube_barrier_energy` at the exact radius and on a partial solution: `0 < σ ≤ ρ`, `Solves` on
`[0, T']`, `T' ≤ T`, the energy envelope at every `x ≤ T'` of a cell, and the hypotheses of
`tube_barrier_energy` otherwise; the conclusions hold at every `t ≤ T'` of a cell. -/
theorem tube_barrier_upto {nu ρ σ M T T' Lc d₀ : ℝ} {n : ℕ} {L : Lengths} {s0 : Finset Mode}
    {u0 g0 : Coeff} {u v : ℝ → Coeff} {dv : ℕ → ℝ → Coeff} {τ S Hb R : ℕ → ℝ}
    {D η W : ℕ → ℝ → ℝ} (viscous : 0 < nu) (pos : 0 < σ) (le : σ ≤ ρ) (gfinite : InX ρ L g0)
    (sol : Solves nu ρ L M u0 (fun _ => g0) T' u) (hT : T' ≤ T) (support : Supported Λ u0)
    (gsupport : Supported Λ g0) (ref : Reference L s0 T v)
    (cells : ∀ c < n, Cell s0 T v (dv c) (τ c) (τ (c + 1)))
    (vsupport : ∀ c < n, ∀ x ∈ Icc (τ c) (τ (c + 1)), Supported Λ (v x))
    (energyBound : ∀ c < n, ∀ x ∈ Icc (τ c) (τ (c + 1)), x ≤ T' →
      Real.sqrt (energy (u x - v x)) ≤ D c x)
    (hS : ∀ c < n, ∀ x ∈ Ico (τ c) (τ (c + 1)), normRho σ L (v x) ≤ S c)
    (hH : ∀ c < n, ∀ x ∈ Ico (τ c) (τ (c + 1)), H σ L (v x) ≤ Hb c)
    (hη : ∀ c < n, ∀ x ∈ Ico (τ c) (τ (c + 1)),
      normRho σ L (highPart L Lc (strongDefect nu L g0 (dv c x) (v x))) ≤ η c x)
    (cut : ∀ c < n, (S c + R c) / (2 * nu) ≤ Lc)
    (cW : ∀ c < n, ContinuousOn (W c) (Icc (τ c) (τ (c + 1))))
    (upper : ∀ c < n, UpperSlope (W c) (fun x => -(nu * Lc ^ 2 - S c * Lc - Hb c) * W c x +
      ((S c * Lc + Hb c) * (lowConst σ L Λ Lc * D c x) + Lc * R c ^ 2 + η c x))
        (τ c) (τ (c + 1)))
    (start : normRho σ L (highPart L Lc (u (τ 0) - v (τ 0))) ≤ d₀) (init : d₀ ≤ W 0 (τ 0))
    (jump : ∀ c, c + 1 < n → W c (τ (c + 1)) ≤ W (c + 1) (τ (c + 1)))
    (guard : ∀ c < n, ∀ t ∈ Icc (τ c) (τ (c + 1)), lowConst σ L Λ Lc * D c t + W c t < R c) :
    ∀ c < n, ∀ t ∈ Icc (τ c) (τ (c + 1)), t ≤ T' → normRho σ L (u t - v t) < R c ∧
      normRho σ L (highPart L Lc (u t - v t)) ≤ W c t := by
  have ref' := ref.mono hT
  have one : ∀ c < n, τ c ≤ T' →
      normRho σ L (highPart L Lc (u (τ c) - v (τ c))) ≤ W c (τ c) →
      ∀ t ∈ Icc (τ c) (τ (c + 1)), t ≤ T' → normRho σ L (u t - v t) < R c ∧
        normRho σ L (highPart L Lc (u t - v t)) ≤ W c t := fun c hc hτ node =>
    tube_barrier_exact (X := fun x => lowConst σ L Λ Lc * D c x) viscous pos le gfinite sol hT ref
      (cells c hc) hτ (hS c hc) (hH c hc)
      (fun x hx hxT => lowPart_of_energy viscous pos.le le sol support gsupport ref'
        (vsupport c hc x hx) ⟨(cells c hc).start.trans hx.1, hxT⟩ (energyBound c hc x hx hxT))
      (hη c hc) (cut c hc) (cW c hc) (upper c hc) node (guard c hc)
  have nodes : ∀ c < n, τ c ≤ T' →
      normRho σ L (highPart L Lc (u (τ c) - v (τ c))) ≤ W c (τ c) := by
    intro c
    induction c with
    | zero => exact fun _ _ => start.trans init
    | succ c ih =>
      intro hc hτ
      have hc' : c < n := by omega
      have order := (cells c hc').order
      exact ((one c hc' (order.trans hτ) (ih hc' (order.trans hτ)) (τ (c + 1)) ⟨order, le_rfl⟩
        hτ).2).trans (jump c hc)
  exact fun c hc t ht htT => one c hc (ht.1.trans htT) (nodes c hc (ht.1.trans htT)) t ht htT

end Navier.Stokes3Analytic.TubeExact

namespace Navier.Stokes3Analytic.BernsteinDefect

open Set Bilinear Energy EnergyIdentity Mild Local Gluing Lattice TailBarrier TubeEnergy
  TubeRecords TubeBarrier TubeExact BRecord

/-- The tube on the production design for a solution on `[0, T']`, `T' ≤ C h`, at the radius
`1/50` itself: the premises of `tube_production_datum` with `sol` at `ρ = 1/50` on `[0, T']`. The
two tube bounds hold at every time `t ≤ T'` of a cell; at `T' = C h` so do the end values
`√E(u b - v b) ≤ D(b)` and `A_σ(Q_68 (u b - v b)) ≤ W(b)`, `b = C h`. -/
theorem tube_production_upto {M T' : ℝ} {u0 g0 : Coeff} {u : ℝ → Coeff} {R : BRecord}
    {F : Frame} (hF : buildFrame R = some F) (h_defect : checkAll F = true)
    (h_bounds : checkBounds F (11 / 10) (176 / 5) = true)
    (h_anchors : checkAnchors F (decayAnchors.map Prod.fst) = true)
    (h_decay : decayVerdicts R = true)
    (h_conv : checkConversion 68 105414 82 = true) (h_tube : checkTube R (propagate R 82) = true)
    (h_datum : g0 = viscous (1 / 20) fixtureLengths (R.control 0 0))
    (h_start : u0 = R.curve 0)
    (sol : Solves (1 / 20) (1 / 50) fixtureLengths M u0 (fun _ => g0) T' u) (hT : T' ≤ R.span)
    (support : Supported fixtureLattice u0) (gsupport : Supported fixtureLattice g0)
    (vsupport : ∀ r ∈ Icc 0 R.span, Supported fixtureLattice (R.curve r))
    (hNv : ∀ r < R.R, ‖kappa fixtureLengths (toMode (R.row r))‖ ≤ 32) :
    (∀ c < R.cells, ∀ t ∈ Icc (R.τ c) (R.τ (c + 1)), t ≤ T' →
      normRho (1 / 50) fixtureLengths (u t - R.curve t) < 7 / 500 ∧
        normRho (1 / 50) fixtureLengths (highPart fixtureLengths 68 (u t - R.curve t)) ≤
          (propagate R 82).tubeW R c t) ∧
    (T' = R.span → Real.sqrt (energy (u (R.τ R.cells) - R.curve (R.τ R.cells))) ≤
      (propagate R 82).d R.cells / Real.sqrt 30) ∧
    (T' = R.span → 0 < R.cells → normRho (1 / 50) fixtureLengths
      (highPart fixtureLengths 68 (u (R.τ R.cells) - R.curve (R.τ R.cells))) ≤
        (propagate R 82).w R.cells) := by
  obtain ⟨hh, hrow, hsol, hpos⟩ := frame_record hF h_defect
  have span0 : 0 ≤ R.span := by simp only [BRecord.span]; positivity
  have τ0 : ∀ c, 0 ≤ R.τ c := fun c => by simp only [BRecord.τ]; positivity
  have hb : R.τ R.cells = R.span := by simp [BRecord.τ, BRecord.span]
  rcases lt_or_ge T' 0 with neg | T0
  · exact ⟨fun c _ t ht htT => absurd ((τ0 c).trans (ht.1.trans htT)) (not_le.mpr neg),
      fun e => absurd (e ▸ span0) (not_le.mpr neg),
      fun e => absurd (e ▸ span0) (not_le.mpr neg)⟩
  have ref := R.curve_reference hh hsol
  have cells := fun c (hc : c < R.cells) => R.curve_cell hh hc
  have gfinite : InX (1 / 50) fixtureLengths g0 := by
    rw [h_datum]
    refine FiniteSupport.inX (s := R.s0) fun m hm => ?_
    rw [viscous, show R.control 0 0 m = 0 from R.sfield_finite _ m hm, smul_zero]
  have u0e : u (R.τ 0) - R.curve (R.τ 0) = 0 := by
    have : R.τ 0 = 0 := by simp [BRecord.τ]
    rw [this, (sol.2 0 ⟨le_rfl, T0⟩).2.2.2.2, mild_zero, h_start, sub_self]
  obtain ⟨hd, hw, Cq⟩ := propagate_start R 82
  have hconv := conversion_spec (show checkConversion 68 105414 (propagate R 82).Cq = true by
    rw [Cq]; exact h_conv)
  rw [show ((68 : ℕ) : ℝ) = 68 by norm_num] at hconv
  obtain ⟨step, cW, upper, init, jump, guard, last⟩ := tube_spec h_tube hh hconv
  set D : ℕ → ℝ := fun c => (propagate R 82).d c / Real.sqrt 30 with D_def
  have hspec := checkAll_spec hF h_defect
  have env := moving_envelope_upto (Λ := fixtureLattice) (α := fun _ => 1 / 4)
    (ε := fun c => (R.epsC c : ℝ) / Real.sqrt 30) (D := D) (by norm_num) (by norm_num) gfinite sol
    hT support gsupport ref cells vsupport (coercive_curve hF h_defect h_anchors h_decay)
    (fun _ _ => by norm_num)
    (fun c hc r hr => R.energy_defect_le hh (hsol c hc) hrow hpos hc h_datum (hspec c hc) hr)
    (by rw [u0e]; simp [D_def, hd, energy]) step
  have bounds : ∀ c < R.cells, ∀ t ∈ Icc (R.τ c) (R.τ (c + 1)),
      normRho (1 / 50) fixtureLengths (R.curve t) ≤ 11 / 10 ∧
        H (1 / 50) fixtureLengths (R.curve t) ≤ 176 / 5 := fun c hc t ht => by
    have := bounds_spec hF h_bounds c hc t ht
    push_cast at this
    exact this
  have tube := tube_barrier_upto (Λ := fixtureLattice) (S := fun _ => 11 / 10)
    (Hb := fun _ => 176 / 5) (R := fun _ => 7 / 500) (η := fun _ _ => 0)
    (D := envelope R (fun _ => 1 / 4) D) (W := (propagate R 82).tubeW R) (Lc := 68)
    (d₀ := ((propagate R 82).w 0 : ℝ)) (by norm_num) (by norm_num) le_rfl gfinite sol hT support
    gsupport ref cells (fun c hc x hx => vsupport x ((cells c hc).sub hx)) env.2
    (fun c hc x hx => (bounds c hc x (Ico_subset_Icc_self hx)).1)
    (fun c hc x hx => (bounds c hc x (Ico_subset_Icc_self hx)).2)
    (fun c hc x hx => by
      rw [R.defect_highPart_zero hh (hsol c hc) hrow hpos hc h_datum hNv
        (by norm_num : (2 : ℝ) * 32 ≤ 68) (Ico_subset_Icc_self hx), normRho_zero])
    (fun _ _ => by norm_num) cW (fun c hc => by simpa only [add_zero] using upper c hc)
    (by
      rw [u0e, hw, show highPart fixtureLengths 68 0 = 0 from funext fun l => by simp [highPart],
        normRho_zero]; simp)
    init jump guard
  refine ⟨tube, fun e => env.1 _ le_rfl (by rw [hb, e]), fun e hC => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, R.cells = c + 1 := ⟨R.cells - 1, by omega⟩
  have order := (cells c (by omega)).order
  have t := (tube c (by omega) (R.τ (c + 1)) ⟨order, le_rfl⟩ (by rw [← hc, hb, e])).2
  rw [hc]
  exact t.trans (last c (by omega))

end Navier.Stokes3Analytic.BernsteinDefect

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.TubeExact.inH_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeExact.inH_of_le

/-- info: 'Navier.Stokes3Analytic.TubeExact.normRho_le_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeExact.normRho_le_of_lt

/-- info: 'Navier.Stokes3Analytic.TubeBarrier.UpperSlope.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeBarrier.UpperSlope.mono

/-- info: 'Navier.Stokes3Analytic.TubeEnergy.Reference.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeEnergy.Reference.mono

/-- info: 'Navier.Stokes3Analytic.TubeEnergy.Cell.clip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeEnergy.Cell.clip

/-- info: 'Navier.Stokes3Analytic.TubeExact.moving_envelope_upto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeExact.moving_envelope_upto

/-- info: 'Navier.Stokes3Analytic.TubeExact.tube_barrier_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeExact.tube_barrier_exact

/-- info: 'Navier.Stokes3Analytic.TubeExact.tube_barrier_upto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeExact.tube_barrier_upto

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.tube_production_upto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.tube_production_upto
