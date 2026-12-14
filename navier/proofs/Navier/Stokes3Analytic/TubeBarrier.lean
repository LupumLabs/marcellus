import Navier.Stokes3Analytic.BaseTail
import Navier.Stokes3Analytic.Global

/-! The first-contact barrier for the tube of Theorem M′.

`e = u - v`, `y = A_σ(Q_L e)`, `λ = ν L² - S L - H`. The base envelope `W` is data: continuous on
the cell and an upper solution of `W' ≥ -λ W + (S L + H) X + L R² + η` in the lower right Dini
sense (`UpperSlope`; `upperSlope_of_deriv` for a closed form with a right derivative). The guard
is the strict bound `X + W < R` on the whole closed cell, with `X ≥ A_σ(P_L e)`. Before
the first time `t_*` with `A_σ(e) ≥ R`, `base_tail` and the upper solution give
`slope (y - W) < -λ (y - W) + ε`, so `Global.trap_of_slope` (one-sided Lipschitz constant
`max 0 (-λ)`) keeps `y ≤ W` on `[a, t_*]` (`compare_slope`); then `A_σ(e t_*) ≤ X + W < R`
contradicts contact (`tube_barrier`). The start needs no separate strictness: `y a ≤ W a` and
the guard at `a` give `A_σ(e a) < R`. Across cells (`tube_barrier_cells`) the envelopes may jump
upwards at the nodes, `W_c(τ_(c+1)) ≤ W_(c+1)(τ_(c+1))`, and the guard is rechecked on every cell
with its own `R_c`; `tube_barrier_energy` takes `X_c = C(L, σ) D_c` from an energy envelope
`√E(e) ≤ D_c` (`lowPart_of_energy`). The continuity of the tail along the path is
`continuousOn_normRho_comp`. -/

namespace Navier.Stokes3Analytic.TubeBarrier

open Set Filter Topology Bilinear Energy EnergyIdentity Mild Local Gluing Lattice TailBarrier
  TubeEnergy BaseTail

/-! ### Continuity along the path -/

/-- The reverse triangle inequality of the weighted norm. -/
theorem abs_normRho_sub_le {σ : ℝ} {L : Lengths} {z w : Coeff} (hz : InX σ L z)
    (hw : InX σ L w) : |normRho σ L z - normRho σ L w| ≤ normRho σ L (z - w) := by
  rw [← norm_lift hz, ← norm_lift hw, ← dist_lift hz hw, dist_eq_norm]
  exact abs_norm_sub_norm_le _ _

theorem highPart_sub (L : Lengths) (N : ℝ) (z w : Coeff) :
    highPart L N (z - w) = highPart L N z - highPart L N w := by
  funext l
  simp only [highPart, Pi.sub_apply]
  split_ifs <;> simp

theorem normRho_highPart_le {σ : ℝ} {L : Lengths} {N : ℝ} {z : Coeff} (hz : InX σ L z) :
    normRho σ L (highPart L N z) ≤ normRho σ L z :=
  Summable.tsum_le_tsum (fun l => mul_le_mul_of_nonneg_left (norm_highPart_le L N z l)
    (weight_pos σ L l).le) (inX_highPart hz) hz

/-- A map `c` with `|A_σ(c z) - A_σ(c w)| ≤ A_ρ(z - w)` on `X_ρ` is continuous along a path
in `X_ρ`. -/
theorem continuousOn_normRho_comp {ρ σ T : ℝ} {L : Lengths} {w : ℝ → Coeff} {c : Coeff → Coeff}
    (pw : PathIn ρ L T w)
    (hc : ∀ z z', InX ρ L z → InX ρ L z' →
      |normRho σ L (c z) - normRho σ L (c z')| ≤ normRho ρ L (z - z')) :
    ContinuousOn (fun t => normRho σ L (c (w t))) (Icc 0 T) := by
  intro t0 ht0
  have lim := PathIn.continuousOn_lift pw t0 ht0
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero] at lim ⊢
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ lim
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.dist_eq, dist_lift (pw.inX ht) (pw.inX ht0)]
  exact hc _ _ (pw.inX ht) (pw.inX ht0)

/-- `A_σ(w)` and `A_σ(Q_N w)` are continuous along a path in `X_ρ`, `σ ≤ ρ`. -/
theorem continuousOn_tail {ρ σ T N : ℝ} {L : Lengths} {w : ℝ → Coeff} (pw : PathIn ρ L T w)
    (le : σ ≤ ρ) :
    ContinuousOn (fun t => normRho σ L (w t)) (Icc 0 T) ∧
      ContinuousOn (fun t => normRho σ L (highPart L N (w t))) (Icc 0 T) := by
  refine ⟨continuousOn_normRho_comp (c := id) pw fun z z' hz hz' => ?_,
    continuousOn_normRho_comp pw fun z z' hz hz' => ?_⟩
  · have fz := (Spectrum.inX_of_le le hz).1
    have fz' := (Spectrum.inX_of_le le hz').1
    exact (abs_normRho_sub_le fz fz').trans (Spectrum.inX_of_le le (hz.sub hz')).2
  · have fz := (Spectrum.inX_of_le le hz).1
    have fz' := (Spectrum.inX_of_le le hz').1
    refine (abs_normRho_sub_le (inX_highPart fz) (inX_highPart fz')).trans ?_
    rw [← highPart_sub]
    exact (normRho_highPart_le (fz.sub fz')).trans (Spectrum.inX_of_le le (hz.sub hz')).2

/-! ### Upper solutions and scalar comparison -/

/-- `W` is an upper solution of `W' ≥ f` on `[a, b)`: at every `x` its lower right Dini
derivative is at least `f x`. -/
def UpperSlope (W f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ x ∈ Ico a b, ∀ q, q < f x → ∀ᶠ z in 𝓝[>] x, q < slope W x z

/-- A right derivative `W' ≥ f` makes `W` an upper solution. -/
theorem upperSlope_of_deriv {W W' f : ℝ → ℝ} {a b : ℝ}
    (deriv : ∀ x ∈ Ico a b, HasDerivWithinAt W (W' x) (Ici x) x)
    (above : ∀ x ∈ Ico a b, f x ≤ W' x) : UpperSlope W f a b := by
  intro x hx q hq
  have t := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)).mp
    ((deriv x hx).mono Ioi_subset_Ici_self)
  exact t.eventually (Ioi_mem_nhds (hq.trans_le (above x hx)))

/-- Scalar comparison: `y`, `W` continuous on `[a, c]`, `D⁺ y < -k y + F` in the eventual form,
`D₊ W ≥ -k W + F` and `y a ≤ W a` give `y ≤ W` on `[a, c]`. -/
theorem compare_slope {a c k : ℝ} {y W F : ℝ → ℝ}
    (cy : ContinuousOn y (Icc a c)) (cW : ContinuousOn W (Icc a c))
    (sy : ∀ x ∈ Ico a c, ∀ q, -k * y x + F x < q → ∀ᶠ z in 𝓝[>] x, slope y x z < q)
    (sW : UpperSlope W (fun x => -k * W x + F x) a c) (start : y a ≤ W a) :
    ∀ t ∈ Icc a c, y t ≤ W t := by
  have top : a + (c - a) = c := by ring
  have cD : ContinuousOn (fun t => y t - W t) (Icc a (a + (c - a))) := by
    rw [top]; exact cy.sub cW
  have trap := Global.trap_of_slope (P := fun d => -k * d) (R := fun t => y t - W t) (r := 0)
    (c := 1) (Lip := max 0 (-k)) (t₀ := a) (h := c - a) one_pos (le_max_left _ _) cD
    (show y a - W a ≤ 0 by linarith) (fun x hx _ q hq => ?_) (by simp) (fun d hd => ?_)
  · intro t ht
    have := trap t (by rw [top]; exact ht)
    linarith
  · rw [top] at hx
    have e1 := sy x hx (-k * y x + F x + (q - -k * (y x - W x)) / 2) (by linarith)
    have e2 := sW x hx (-k * W x + F x - (q - -k * (y x - W x)) / 2) (by linarith)
    refine (e1.and e2).frequently.mono fun z hz => ?_
    have eq : slope (fun t => y t - W t) x z = slope y x z - slope W x z := by
      simp only [slope_def_field]; ring
    rw [eq]
    linarith [hz.1, hz.2]
  · show -k * d ≤ -k * 0 + max 0 (-k) * (d - 0)
    have := mul_le_mul_of_nonneg_right (le_max_right 0 (-k)) hd.1
    linarith

/-! ### First contact on one cell -/

/-- The first-contact barrier on one cell. Under the bounds of `base_tail` on `[a, b)` with the
guard `R` in place of the bound on `A_σ(e)`, `A_σ(P_L e) ≤ X` on `[a, b]`, an upper solution `W`
of `W' ≥ -λ W + (S L + H) X + L R² + η` continuous on `[a, b]`, `y a ≤ W a` and the guard
`X + W < R` on `[a, b]`: `A_σ(e) < R` and `y ≤ W` on `[a, b]`. -/
theorem tube_barrier {nu ρ σ M T a b S Hb R Lc : ℝ} {L : Lengths} {s0 : Finset Mode}
    {u0 g0 : Coeff} {u v dv : ℝ → Coeff} {X η W : ℝ → ℝ} (viscous : 0 < nu) (nonneg : 0 ≤ σ)
    (lt : σ < ρ) (gfinite : InX ρ L g0) (sol : Solves nu ρ L M u0 (fun _ => g0) T u)
    (ref : Reference L s0 T v) (cell : Cell s0 T v dv a b)
    (hS : ∀ x ∈ Ico a b, normRho σ L (v x) ≤ S) (hH : ∀ x ∈ Ico a b, H σ L (v x) ≤ Hb)
    (hX : ∀ x ∈ Icc a b, normRho σ L (lowPart L Lc (u x - v x)) ≤ X x)
    (hη : ∀ x ∈ Ico a b, normRho σ L (highPart L Lc (strongDefect nu L g0 (dv x) (v x))) ≤ η x)
    (cut : (S + R) / (2 * nu) ≤ Lc) (cW : ContinuousOn W (Icc a b))
    (upper : UpperSlope W (fun x => -(nu * Lc ^ 2 - S * Lc - Hb) * W x +
      ((S * Lc + Hb) * X x + Lc * R ^ 2 + η x)) a b)
    (start : normRho σ L (highPart L Lc (u a - v a)) ≤ W a)
    (guard : ∀ t ∈ Icc a b, X t + W t < R) :
    ∀ t ∈ Icc a b, normRho σ L (u t - v t) < R ∧
      normRho σ L (highPart L Lc (u t - v t)) ≤ W t := by
  have pe : PathIn ρ L T (u - v) := PathIn.sub sol.1 ref.pathIn
  obtain ⟨cA, cy⟩ := continuousOn_tail (N := Lc) pe lt.le
  have cA' : ContinuousOn (fun t => normRho σ L (u t - v t)) (Icc a b) := cA.mono cell.sub
  have cy' : ContinuousOn (fun t => normRho σ L (highPart L Lc (u t - v t))) (Icc a b) :=
    cy.mono cell.sub
  have compare : ∀ t ∈ Icc a b, (∀ x ∈ Ico a t, normRho σ L (u x - v x) ≤ R) →
      normRho σ L (highPart L Lc (u t - v t)) ≤ W t := by
    intro t ht before
    have sub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    refine compare_slope (k := nu * Lc ^ 2 - S * Lc - Hb)
      (F := fun x => (S * Lc + Hb) * X x + Lc * R ^ 2 + η x) (cy'.mono sub) (cW.mono sub)
      (fun x hx q hq => ?_) (fun x hx q hq => upper x ⟨hx.1, hx.2.trans_le ht.2⟩ q hq) start
      t ⟨ht.1, le_rfl⟩
    have hxb : x ∈ Ico a b := ⟨hx.1, hx.2.trans_le ht.2⟩
    exact base_tail viscous nonneg lt gfinite sol ref cell hxb (hS x hxb) (hH x hxb)
      (before x hx) (hX x (Ico_subset_Icc_self hxb)) (hη x hxb) cut q (by linarith)
  have split : ∀ t ∈ Icc a b, normRho σ L (u t - v t) =
      normRho σ L (lowPart L Lc (u t - v t)) + normRho σ L (highPart L Lc (u t - v t)) :=
    fun t ht => normRho_split (Spectrum.inX_of_le lt.le (pe.inX (cell.sub ht))).1
  have strict : ∀ t ∈ Icc a b, normRho σ L (u t - v t) < R := by
    by_contra contact
    push Not at contact
    set K := Icc a b ∩ (fun t => normRho σ L (u t - v t)) ⁻¹' Ici R with K_def
    have closed : IsClosed K := cA'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have compact : IsCompact K := isCompact_Icc.of_isClosed_subset closed inter_subset_left
    obtain ⟨t₀, ht₀, above⟩ := contact
    obtain ⟨t, ⟨ht, touch⟩, least⟩ := compact.exists_isLeast ⟨t₀, ht₀, above⟩
    have before : ∀ x ∈ Ico a t, normRho σ L (u x - v x) ≤ R := fun x hx => by
      by_contra over
      have : t ≤ x := least ⟨⟨hx.1, hx.2.le.trans ht.2⟩, (not_le.mp over).le⟩
      exact absurd hx.2 (not_lt.mpr this)
    have yt := compare t ht before
    have : R ≤ normRho σ L (u t - v t) := touch
    linarith [split t ht, hX t ht, guard t ht]
  exact fun t ht => ⟨strict t ht,
    compare t ht fun x hx => (strict x ⟨hx.1, hx.2.le.trans ht.2⟩).le⟩

/-! ### Across the cells -/

/-- The first-contact barrier across `n` cells `[τ c, τ (c + 1)]`, with per-cell bounds `S c`,
`H c`, guards `R c`, low bounds `X c`, defect tails `η c` and envelopes `W c`, a common cutoff
`L`, upward jumps `W c (τ (c + 1)) ≤ W (c + 1) (τ (c + 1))` at the nodes, the guard on every
closed cell and `y (τ 0) ≤ d₀ ≤ W 0 (τ 0)`: on every cell `A_σ(e) < R c` and `y ≤ W c`. -/
theorem tube_barrier_cells {nu ρ σ M T Lc d₀ : ℝ} {n : ℕ} {L : Lengths} {s0 : Finset Mode}
    {u0 g0 : Coeff} {u v : ℝ → Coeff} {dv : ℕ → ℝ → Coeff} {τ S Hb R : ℕ → ℝ}
    {X η W : ℕ → ℝ → ℝ} (viscous : 0 < nu) (nonneg : 0 ≤ σ) (lt : σ < ρ)
    (gfinite : InX ρ L g0) (sol : Solves nu ρ L M u0 (fun _ => g0) T u)
    (ref : Reference L s0 T v) (cells : ∀ c < n, Cell s0 T v (dv c) (τ c) (τ (c + 1)))
    (hS : ∀ c < n, ∀ x ∈ Ico (τ c) (τ (c + 1)), normRho σ L (v x) ≤ S c)
    (hH : ∀ c < n, ∀ x ∈ Ico (τ c) (τ (c + 1)), H σ L (v x) ≤ Hb c)
    (hX : ∀ c < n, ∀ x ∈ Icc (τ c) (τ (c + 1)),
      normRho σ L (lowPart L Lc (u x - v x)) ≤ X c x)
    (hη : ∀ c < n, ∀ x ∈ Ico (τ c) (τ (c + 1)),
      normRho σ L (highPart L Lc (strongDefect nu L g0 (dv c x) (v x))) ≤ η c x)
    (cut : ∀ c < n, (S c + R c) / (2 * nu) ≤ Lc)
    (cW : ∀ c < n, ContinuousOn (W c) (Icc (τ c) (τ (c + 1))))
    (upper : ∀ c < n, UpperSlope (W c) (fun x => -(nu * Lc ^ 2 - S c * Lc - Hb c) * W c x +
      ((S c * Lc + Hb c) * X c x + Lc * R c ^ 2 + η c x)) (τ c) (τ (c + 1)))
    (start : normRho σ L (highPart L Lc (u (τ 0) - v (τ 0))) ≤ d₀) (init : d₀ ≤ W 0 (τ 0))
    (jump : ∀ c, c + 1 < n → W c (τ (c + 1)) ≤ W (c + 1) (τ (c + 1)))
    (guard : ∀ c < n, ∀ t ∈ Icc (τ c) (τ (c + 1)), X c t + W c t < R c) :
    ∀ c < n, ∀ t ∈ Icc (τ c) (τ (c + 1)), normRho σ L (u t - v t) < R c ∧
      normRho σ L (highPart L Lc (u t - v t)) ≤ W c t := by
  have one : ∀ c < n, normRho σ L (highPart L Lc (u (τ c) - v (τ c))) ≤ W c (τ c) →
      ∀ t ∈ Icc (τ c) (τ (c + 1)), normRho σ L (u t - v t) < R c ∧
        normRho σ L (highPart L Lc (u t - v t)) ≤ W c t := fun c hc node =>
    tube_barrier viscous nonneg lt gfinite sol ref (cells c hc) (hS c hc) (hH c hc) (hX c hc)
      (hη c hc) (cut c hc) (cW c hc) (upper c hc) node (guard c hc)
  have nodes : ∀ c < n, normRho σ L (highPart L Lc (u (τ c) - v (τ c))) ≤ W c (τ c) := by
    intro c
    induction c with
    | zero => exact fun _ => start.trans init
    | succ c ih =>
      intro hc
      have hc' : c < n := by omega
      exact ((one c hc' (ih hc') (τ (c + 1)) ⟨(cells c hc').order, le_rfl⟩).2).trans
        (jump c hc)
  exact fun c hc => one c hc (nodes c hc)

/-! ### The low part from energy -/

/-- `A_σ(P_L e t) ≤ C(L, σ) D` from `√E(e t) ≤ D`, for `Λ`-supported data, forcing and
reference. The radius `σ` may equal the solution's `ρ`. -/
theorem lowPart_of_energy {nu ρ σ M T D Lc t : ℝ} {L : Lengths} {Λ : AddSubgroup Mode}
    {s0 : Finset Mode} {u0 g0 : Coeff} {u v : ℝ → Coeff} (viscous : 0 < nu) (nonneg : 0 ≤ σ)
    (le : σ ≤ ρ) (sol : Solves nu ρ L M u0 (fun _ => g0) T u) (support : Supported Λ u0)
    (gsupport : Supported Λ g0) (ref : Reference L s0 T v) (vsupport : Supported Λ (v t))
    (ht : t ∈ Icc 0 T) (energyBound : Real.sqrt (energy (u t - v t)) ≤ D) :
    normRho σ L (lowPart L Lc (u t - v t)) ≤ lowConst σ L Λ Lc * D := by
  have radius : 0 ≤ ρ := nonneg.trans le
  have su := solves_supported viscous radius sol support fun _ _ => gsupport
  refine (normRho_lowPart_le ((su t ht).sub vsupport)
    (Local.MeanZero.sub (sol.2 t ht).2.1 (ref.mean t ht))
    (inE_of_inX radius ((sol.1.inX ht).sub (FiniteSupport.inX (ref.finite t))))).trans ?_
  exact mul_le_mul_of_nonneg_left energyBound (Real.sqrt_nonneg _)

/-- `tube_barrier_cells` with the low part from an energy envelope: `√E(e) ≤ D c` on cell `c`
and the guard `C(L, σ) D c + W c < R c`. -/
theorem tube_barrier_energy {nu ρ σ M T Lc d₀ : ℝ} {n : ℕ} {L : Lengths}
    {Λ : AddSubgroup Mode} {s0 : Finset Mode} {u0 g0 : Coeff} {u v : ℝ → Coeff}
    {dv : ℕ → ℝ → Coeff} {τ S Hb R : ℕ → ℝ} {D η W : ℕ → ℝ → ℝ} (viscous : 0 < nu)
    (nonneg : 0 ≤ σ) (lt : σ < ρ) (gfinite : InX ρ L g0)
    (sol : Solves nu ρ L M u0 (fun _ => g0) T u) (support : Supported Λ u0)
    (gsupport : Supported Λ g0) (ref : Reference L s0 T v)
    (cells : ∀ c < n, Cell s0 T v (dv c) (τ c) (τ (c + 1)))
    (vsupport : ∀ c < n, ∀ x ∈ Icc (τ c) (τ (c + 1)), Supported Λ (v x))
    (energyBound : ∀ c < n, ∀ x ∈ Icc (τ c) (τ (c + 1)), Real.sqrt (energy (u x - v x)) ≤ D c x)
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
    ∀ c < n, ∀ t ∈ Icc (τ c) (τ (c + 1)), normRho σ L (u t - v t) < R c ∧
      normRho σ L (highPart L Lc (u t - v t)) ≤ W c t :=
  tube_barrier_cells (X := fun c x => lowConst σ L Λ Lc * D c x) viscous nonneg lt gfinite sol
    ref cells hS hH (fun c hc x hx => lowPart_of_energy viscous nonneg lt.le sol support gsupport
      ref (vsupport c hc x hx) ((cells c hc).sub hx) (energyBound c hc x hx))
    hη cut cW upper start init jump guard

end Navier.Stokes3Analytic.TubeBarrier

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.TubeBarrier.abs_normRho_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeBarrier.abs_normRho_sub_le

/-- info: 'Navier.Stokes3Analytic.TubeBarrier.highPart_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeBarrier.highPart_sub

/-- info: 'Navier.Stokes3Analytic.TubeBarrier.normRho_highPart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeBarrier.normRho_highPart_le

/-- info: 'Navier.Stokes3Analytic.TubeBarrier.continuousOn_normRho_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeBarrier.continuousOn_normRho_comp

/-- info: 'Navier.Stokes3Analytic.TubeBarrier.continuousOn_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeBarrier.continuousOn_tail

/-- info: 'Navier.Stokes3Analytic.TubeBarrier.upperSlope_of_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeBarrier.upperSlope_of_deriv

/-- info: 'Navier.Stokes3Analytic.TubeBarrier.compare_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeBarrier.compare_slope

/-- info: 'Navier.Stokes3Analytic.TubeBarrier.tube_barrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeBarrier.tube_barrier

/-- info: 'Navier.Stokes3Analytic.TubeBarrier.tube_barrier_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeBarrier.tube_barrier_cells

/-- info: 'Navier.Stokes3Analytic.TubeBarrier.lowPart_of_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeBarrier.lowPart_of_energy

/-- info: 'Navier.Stokes3Analytic.TubeBarrier.tube_barrier_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeBarrier.tube_barrier_energy
