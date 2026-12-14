import Navier.Semantics.DriftSharpNative
import Navier.Semantics.DriftRows

/-! The certified sharp main bound in the drift port.

`sharp_main_le` in the native quantities of `DriftShearNative` is `sharp_native_shear_le`, the
tie recorded at the end of `DriftSharpNative`. Read through the phase profiles of a strain
element it is a `MainBound` of share `d (1 + θ)` and coefficient
`2 (k + r) + d (1 + 1 / θ) ν q⁴ h²` on the poloidal kinetic energy (`mainBound_of_sharp`). The
shear is an `L2` class: its shape is read on any `G` equal to it almost everywhere, and the two
integrability premises of `sharp_main_le` follow from `g ∈ L2`.

Over a cell the main bound must hold at almost every time with words fixed for the cell.
`SharpRows` are those words and their rows: the norm, element and tail rows of the pencil, the
layer scale `δ₁` and amplitude `S₁` at the cell's right endpoint with `inside`, `amplitude`,
`penalty` and `remote`, the curvature and main words, and the supplied rows of `DriftRows` with
`K` the sharp main word. A time slice (`SharpSlice`) asks the shear to be self-similar over the
whole depth, `G (1 - δ x / h) = S γ (x)` for `x ∈ [0, h / δ]`, at `0 < δ ≤ δ₁` and
`|S| δ ≤ |S₁| δ₁`. Each of the four layer rows grows with `δ` and `|S| δ`, so the rows at `δ₁`
give them at the slice; the remote functional is `α² S² δ² ∫_L^{h / δ} x γ²` by the change of
depth, at most `α² S₁² δ₁² T` under the profile premise `∫_L^X x γ² ≤ T` (`SharpProfile`). No
row needs a lower bound on `δ`: the layer coefficients cancel in the near part. -/

namespace Navier.Semantics.DriftSharpPort

open Set Filter MeasureTheory FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceCellCertificate
open FreeSurfaceModeFamily FreeSurfaceModeStateSpace FreeSurfaceModeTraction
open FreeSurfaceModeCrosswind DriftLoad DriftShearNative DriftShearForm DriftPort DriftRows
open DriftRelaxation DriftGalerkin DefiniteCertificate DriftSharp DriftSharpNative
open FreeSurfaceHilbertTimeRegularization (timeMeasure)

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-! ### The tie to the native production -/

/-- `sharp_main_le` in the native quantities: the shape of `native_shear_le` at `e1 = d`, with
`2 (k + r)` in place of the moment term `α² M / (2 e1 ν)`. -/
theorem sharp_native_shear_le {ρ μ ν α q h θ δ L S a b lam k astar c2 C r d : ℝ} {N : ℕ}
    {γ g : ℝ → ℝ} (P : Fin 2 → Profile)
    (depth : 0 < h) (wave : 0 < q) (density : 0 < ρ) (viscosity : 0 < μ)
    (kinematic : ν = μ / ρ) (split : 0 < θ) (layer : 0 < δ) (hN : 0 < N) (hL : 0 < L)
    (inside : δ * L ≤ h) (shape : ∀ x ∈ Icc 0 L, g (1 - δ / h * x) = S * γ x)
    (hγ : ContinuousOn γ (Icc 0 L)) (hC : ∫ x in (0 : ℝ)..L, x * γ x ^ 2 ≤ C)
    (hg : IntervalIntegrable g volume 0 1)
    (remote_integrable : IntervalIntegrable (fun s => (1 - s) * g s ^ 2) volume 0 (1 - δ / h * L))
    (remote : α ^ 2 * h ^ 2 * ∫ s in (0 : ℝ)..(1 - δ / h * L), (1 - s) * g s ^ 2 ≤ r ^ 2)
    (hr : 0 < r) (amplitude : |α * S| * δ ≤ a) (penalty : b * δ ^ 2 ≤ d * ν)
    (hstar : 0 < astar) (hnorm : a ^ 2 * C ≤ 4 * astar ^ 2) (hc2 : width N L ^ 2 / 6 ≤ c2)
    (finite : PencilBound γ N L a b lam) (tail : TailRow lam k astar b c2) :
    |nativeShear ρ α q g P| ≤ d * (1 + θ) * ∑ i, nativeDissipation μ q h (P i) +
      (2 * (k + r) + d * (1 + 1 / θ) * ν * q ^ 4 * h ^ 2) * ∑ i, nativeKinetic ρ q h (P i) :=
  sharp_main_le P depth wave density viscosity kinematic split layer hN hL inside shape hγ hC
    hg remote_integrable remote hr amplitude penalty hstar hnorm hc2 finite tail

/-! ### A shear class and its representative -/

private theorem unit_interval {f : ℝ → ℝ} (hf : Integrable f unitMeasure) :
    IntervalIntegrable f volume 0 1 := by
  have h : IntegrableOn f (Icc 0 1) volume := hf
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (h.mono_set Ioc_subset_Icc_self)

private theorem shear_integrable {g : L2} {G : ℝ → ℝ} (ae : (g : ℝ → ℝ) =ᵐ[unitMeasure] G) :
    IntervalIntegrable G volume 0 1 :=
  unit_interval (((Lp.memLp g).integrable one_le_two).congr ae)

private theorem moment_integrable {g : L2} {G : ℝ → ℝ} (ae : (g : ℝ → ℝ) =ᵐ[unitMeasure] G)
    {s0 : ℝ} (hs0 : s0 ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun s => (1 - s) * G s ^ 2) volume 0 s0 := by
  have square : Integrable (fun s => G s ^ 2) unitMeasure := by
    refine (Lp.memLp g).integrable_sq.congr ?_
    filter_upwards [ae] with s hs
    rw [hs]
  have part := (unit_interval square).mono_set
    (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le zero_le_one]; exact hs0))
  exact part.continuousOn_mul (continuousOn_const.sub continuousOn_id)

/-- The production reads the shear only almost everywhere. -/
theorem nativeShear_congr {ρ α q : ℝ} {g G : ℝ → ℝ} (ae : g =ᵐ[unitMeasure] G)
    (P : Fin 2 → Profile) : nativeShear ρ α q g P = nativeShear ρ α q G P := by
  unfold nativeShear
  congr 1
  apply intervalIntegral.integral_congr_ae
  have pointwise : ∀ᵐ s ∂(MeasureTheory.volume : Measure ℝ), s ∈ Icc (0 : ℝ) 1 → g s = G s :=
    (ae_restrict_iff' measurableSet_Icc).mp ae
  filter_upwards [pointwise] with s hs member
  rw [uIoc_of_le zero_le_one] at member
  rw [hs (Ioc_subset_Icc_self member)]

/-! ### The sharp main bound -/

section Main

variable (p : Point) (k : Frequency)

/-- A main bound stays one at a larger share and a larger coefficient. -/
theorem mainBound_mono {g : L2} {ε κ ε' κ' : ℝ} (main : MainBound p k g ε κ) (share : ε ≤ ε')
    (rate : κ ≤ κ') : MainBound p k g ε' κ' := by
  intro v
  have bound := main v
  have dissipation := mul_le_mul_of_nonneg_right share (sq_nonneg ‖poloidalV p k v‖)
  have kinetic := mul_le_mul_of_nonneg_right rate
    (by positivity : 0 ≤ ‖poloidalH p k (inclusion p k v)‖ ^ 2 / 2)
  linarith

/-- **The certified sharp main bound.** At one time, with the shear `g` equal almost everywhere
to `G`, the hypotheses of `sharp_main_le` at the point and the pencil discharged by an accepted
certificate give the main bound of share `d (1 + θ)` and coefficient
`2 (k + r) + d (1 + 1 / θ) ν q⁴ h²`, `ν = kinematic p`, `q = waveNumber k`, `h` the depth. -/
theorem mainBound_of_sharp {θ δ L S a b lam kRelax astar c2 C r d : ℝ} {N : ℕ} {γ G : ℝ → ℝ}
    {g : L2} (ae : (g : ℝ → ℝ) =ᵐ[unitMeasure] G) (split : 0 < θ) (layer : 0 < δ) (hN : 0 < N)
    (hL : 0 < L) (inside : δ * L ≤ p.1.depth)
    (shape : ∀ x ∈ Icc 0 L, G (1 - δ / p.1.depth * x) = S * γ x)
    (hγ : ContinuousOn γ (Icc 0 L)) (hC : ∫ x in (0 : ℝ)..L, x * γ x ^ 2 ≤ C)
    (remote : windWave k ^ 2 * p.1.depth ^ 2 *
      ∫ s in (0 : ℝ)..(1 - δ / p.1.depth * L), (1 - s) * G s ^ 2 ≤ r ^ 2)
    (hr : 0 < r) (amplitude : |windWave k * S| * δ ≤ a) (penalty : b * δ ^ 2 ≤ d * kinematic p)
    (hstar : 0 < astar) (hnorm : a ^ 2 * C ≤ 4 * astar ^ 2) (hc2 : width N L ^ 2 / 6 ≤ c2)
    (cert : Certificate)
    (hbox : cert.Encloses ((lam : ℂ) • massMatrix N L -
      ((a : ℂ) • shearMatrix γ N L - (b : ℂ) • stiffnessMatrix N L)))
    (hcheck : cert.Checks (N + 1)) (tail : TailRow lam kRelax astar b c2) :
    MainBound p k g (d * (1 + θ))
      (2 * (kRelax + r) + d * (1 + 1 / θ) * kinematic p * waveNumber k ^ 4 * p.1.depth ^ 2) := by
  have depth := p.2.depth
  have s0 : 1 - δ / p.1.depth * L ∈ Icc (0 : ℝ) 1 := by
    have far : 0 ≤ δ / p.1.depth * L := by positivity
    refine ⟨?_, by linarith⟩
    rw [div_mul_eq_mul_div, sub_nonneg, div_le_one depth]
    exact inside
  intro v
  unfold formShear
  rw [poloidalV_norm_sq, poloidalH_norm_sq, nativeShear_congr ae]
  exact sharp_native_shear_le (phaseProfile p k v) depth (waveNumber_pos k) p.2.density
    p.2.viscosity rfl split layer hN hL inside shape hγ hC (shear_integrable ae)
    (moment_integrable ae s0) remote hr amplitude penalty hstar hnorm hc2
    (pencilBound_of_certificate cert hbox hcheck) tail

end Main

/-! ### The remote functional of a self-similar shear -/

/-- Over the whole depth `G (1 - δ x / h) = S γ (x)` makes the remote functional
`α² S² δ² ∫_L^{h / δ} x γ²`: below the layer the depth `1 - s` is `δ x / h`. -/
theorem remote_of_shape {α h δ L S T : ℝ} {γ G : ℝ → ℝ} (depth : 0 < h) (layer : 0 < δ)
    (hL : 0 ≤ L) (inside : δ * L ≤ h)
    (shape : ∀ x ∈ Icc 0 (h / δ), G (1 - δ / h * x) = S * γ x)
    (far : ∫ x in L..(h / δ), x * γ x ^ 2 ≤ T) :
    α ^ 2 * h ^ 2 * ∫ s in (0 : ℝ)..(1 - δ / h * L), (1 - s) * G s ^ 2 ≤
      α ^ 2 * S ^ 2 * δ ^ 2 * T := by
  set κ := δ / h with hκ
  have κ0 : 0 < κ := div_pos layer depth
  have bottom : L ≤ h / δ := by rw [le_div_iff₀ layer]; linarith
  have change := intervalIntegral.integral_comp_sub_mul (fun s => (1 - s) * G s ^ 2) κ0.ne' 1
    (a := L) (b := h / δ)
  have top : 1 - κ * (h / δ) = 0 := by
    rw [hκ]
    field_simp
    ring
  rw [top, smul_eq_mul] at change
  have inner : ∫ x in L..(h / δ), (1 - (1 - κ * x)) * G (1 - κ * x) ^ 2 =
      κ * S ^ 2 * ∫ x in L..(h / δ), x * γ x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le bottom] at hx
    simp only
    rw [hκ, shape x ⟨hL.trans hx.1, hx.2⟩]
    ring
  have whole : ∫ s in (0 : ℝ)..(1 - κ * L), (1 - s) * G s ^ 2 =
      κ ^ 2 * S ^ 2 * ∫ x in L..(h / δ), x * γ x ^ 2 := by
    have := change.symm.trans inner
    field_simp at this ⊢
    linarith
  rw [whole]
  have scale : α ^ 2 * h ^ 2 * (κ ^ 2 * S ^ 2 * ∫ x in L..(h / δ), x * γ x ^ 2) =
      α ^ 2 * S ^ 2 * δ ^ 2 * ∫ x in L..(h / δ), x * γ x ^ 2 := by
    rw [hκ]
    field_simp
  rw [scale]
  exact mul_le_mul_of_nonneg_left far (by positivity)

/-! ### The rows of a sharp cell -/

/-- The kernel rows of one drift cell on the sharp route, at the point `p` and the mode `k`.
The pencil `a G - b K ≤ λ M` on `N` hats of `[0, L]` is carried by a certificate; its words are
the norm word `a*` with `a² C ≤ 4 a*²`, the element word `c² ≥ (L / N)² / 6` and the tail row
`TailRow λ k a* b c²` (`kRelax` the relaxation rate `k`). The layer rows are read at the cell's
right endpoint, at the layer scale `δ₁` and amplitude `S₁`: `inside`, `amplitude`, `penalty`
(`b δ₁² ≤ d ν` multiplied by `ρ`) and `remote` with the tail word `T` of the profile. The
curvature row bounds `d (1 + 1 / θ) ν q⁴ h² / 2` by `kCurve`, `main` makes `K` the sharp main
word, and `supplied` holds the rows of `SuppliedRows` at share `d (1 + θ)`. -/
structure SharpRows (p : Point) (k : Frequency) (N : ℕ)
    (L C T a b lam kRelax astar c2 r d θ δ₁ S₁ kCurve e2 K D Tw J Cw s kJet kLift kSurface kSmall
      κ g : ℝ) : Prop where
  elements : 0 < N
  length : 0 < L
  ratio : 0 < θ
  normWord : 0 < astar
  norm : a ^ 2 * C ≤ 4 * astar ^ 2
  element : L ^ 2 ≤ 6 * (N : ℝ) ^ 2 * c2
  tail : TailRow lam kRelax astar b c2
  inside : δ₁ * L ≤ p.1.depth
  amplitude : |windWave k * S₁| * δ₁ ≤ a
  penalty : p.1.density * b * δ₁ ^ 2 ≤ d * p.1.viscosity
  remoteWord : 0 < r
  remote : windWave k ^ 2 * S₁ ^ 2 * δ₁ ^ 2 * T ≤ r ^ 2
  curvature : d * (θ + 1) * p.1.viscosity * waveSquare k ^ 2 * p.1.depth ^ 2 ≤
    2 * θ * p.1.density * kCurve
  main : 2 * (kRelax + r + kCurve) ≤ K
  supplied : SuppliedRows p k (d * (1 + θ)) e2 K D Tw J Cw s kJet kLift kSurface kSmall κ g

/-- The premises on the shape `γ` of one cell: continuous on the layer `[0, L]`, the layer
moment `∫_0^L x γ² ≤ C` and every remote moment `∫_L^X x γ² ≤ T`. -/
structure SharpProfile (γ : ℝ → ℝ) (L C T : ℝ) : Prop where
  continuous : ContinuousOn γ (Icc 0 L)
  near : ∫ x in (0 : ℝ)..L, x * γ x ^ 2 ≤ C
  far : ∀ X, L ≤ X → ∫ x in L..X, x * γ x ^ 2 ≤ T

/-- One time of a sharp cell: the shear class `g` is almost everywhere a function `G`
self-similar over the whole depth, `G (1 - δ x / h) = S γ (x)` for `x ∈ [0, h / δ]`, at a layer
scale `0 < δ ≤ δ₁` and amplitude `|S| δ ≤ |S₁| δ₁` of the right endpoint. -/
def SharpSlice (p : Point) (g : L2) (γ : ℝ → ℝ) (δ₁ S₁ : ℝ) : Prop :=
  ∃ (G : ℝ → ℝ) (δ S : ℝ), (g : ℝ → ℝ) =ᵐ[unitMeasure] G ∧ 0 < δ ∧ δ ≤ δ₁ ∧
    |S| * δ ≤ |S₁| * δ₁ ∧ ∀ x ∈ Icc 0 (p.1.depth / δ), G (1 - δ / p.1.depth * x) = S * γ x

section Cell

variable (p : Point) (k : Frequency)
variable {N : ℕ} {L C T a b lam kRelax astar c2 r d θ δ₁ S₁ kCurve e2 K D Tw J Cw s kJet kLift
  kSurface kSmall κ g : ℝ}

/-- The element row gives the element word of `sharp_main_le`. -/
theorem SharpRows.width_le
    (rows : SharpRows p k N L C T a b lam kRelax astar c2 r d θ δ₁ S₁ kCurve e2 K D Tw J Cw s kJet
      kLift kSurface kSmall κ g) : width N L ^ 2 / 6 ≤ c2 := by
  have n : (0 : ℝ) < N := by exact_mod_cast rows.elements
  rw [width, div_pow, div_div, div_le_iff₀ (by positivity)]
  linarith [rows.element]

/-- **The sharp main bound of a slice.** The rows, the profile premises and an accepted
certificate of the pencil box give the main bound of share `d (1 + θ)` and coefficient `K` at
every slice. -/
theorem sharp_mainBound_of_rows {γ : ℝ → ℝ}
    (rows : SharpRows p k N L C T a b lam kRelax astar c2 r d θ δ₁ S₁ kCurve e2 K D Tw J Cw s kJet
      kLift kSurface kSmall κ g)
    (profile : SharpProfile γ L C T) (cert : Certificate)
    (hbox : cert.Encloses ((lam : ℂ) • massMatrix N L -
      ((a : ℂ) • shearMatrix γ N L - (b : ℂ) • stiffnessMatrix N L)))
    (hcheck : cert.Checks (N + 1)) {f : L2} (slice : SharpSlice p f γ δ₁ S₁) :
    MainBound p k f (d * (1 + θ)) K := by
  obtain ⟨G, δ, S, ae, layer, below, scaled, shape⟩ := slice
  have depth := p.2.depth
  have hL := rows.length
  have c2pos : 0 < c2 := by
    have n : (0 : ℝ) < N := by exact_mod_cast rows.elements
    nlinarith [rows.element, sq_pos_of_pos hL]
  have b0 : 0 < b := lt_of_le_of_lt (mul_nonneg rows.normWord.le c2pos.le) rows.tail.gap
  have inside : δ * L ≤ p.1.depth :=
    (mul_le_mul_of_nonneg_right below hL.le).trans rows.inside
  have bottom : L ≤ p.1.depth / δ := by rw [le_div_iff₀ layer]; linarith
  have amplitude : |windWave k * S| * δ ≤ a := by
    rw [abs_mul, mul_assoc]
    calc |windWave k| * (|S| * δ) ≤ |windWave k| * (|S₁| * δ₁) :=
          mul_le_mul_of_nonneg_left scaled (abs_nonneg _)
      _ = |windWave k * S₁| * δ₁ := by rw [abs_mul, mul_assoc]
      _ ≤ a := rows.amplitude
  have penalty : b * δ ^ 2 ≤ d * kinematic p := by
    have square : δ ^ 2 ≤ δ₁ ^ 2 := pow_le_pow_left₀ layer.le below 2
    have row : b * δ₁ ^ 2 ≤ d * kinematic p := by
      unfold kinematic
      rw [mul_div_assoc', le_div_iff₀ p.2.density]
      linarith [rows.penalty]
    exact (mul_le_mul_of_nonneg_left square b0.le).trans row
  have tailWord : 0 ≤ T := by simpa using profile.far L le_rfl
  have remote : windWave k ^ 2 * p.1.depth ^ 2 *
      ∫ s in (0 : ℝ)..(1 - δ / p.1.depth * L), (1 - s) * G s ^ 2 ≤ r ^ 2 := by
    refine (remote_of_shape depth layer hL.le inside shape (profile.far _ bottom)).trans ?_
    have amplitudes : S ^ 2 * δ ^ 2 ≤ S₁ ^ 2 * δ₁ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) scaled 2
      rw [mul_pow, mul_pow, sq_abs, sq_abs] at this
      exact this
    have larger : windWave k ^ 2 * S ^ 2 * δ ^ 2 * T ≤ windWave k ^ 2 * S₁ ^ 2 * δ₁ ^ 2 * T := by
      have := mul_le_mul_of_nonneg_left amplitudes (sq_nonneg (windWave k))
      nlinarith [mul_le_mul_of_nonneg_right this tailWord]
    exact larger.trans rows.remote
  have main := mainBound_of_sharp p k ae rows.ratio layer rows.elements hL inside
    (fun x hx => shape x ⟨hx.1, hx.2.trans bottom⟩) profile.continuous profile.near remote
    rows.remoteWord amplitude penalty rows.normWord rows.norm (rows.width_le p k) cert hbox
    hcheck rows.tail
  refine mainBound_mono p k main le_rfl ?_
  have curve := curvature_le_of_check p k rows.ratio rows.curvature
  linarith [rows.main]

/-- **The sharp cell.** The rows, the profile premises, an accepted certificate of the pencil
box and a slice at almost every time of the cell `[t0, t1]` give, with the kernel and surface
premises of `supplied_cellPort_of_checks`, the checked cell of share `d (1 + θ) + e2` at the
rate word `κ` and growth word `g`. -/
theorem sharp_cellPort_of_checks {t0 t1 : ℝ} {γ : ℝ → ℝ} {c : ℝ → DriftCoefficients}
    (duration : t1 - t0 = D)
    (rows : SharpRows p k N L C T a b lam kRelax astar c2 r d θ δ₁ S₁ kCurve e2 K D Tw J Cw s kJet
      kLift kSurface kSmall κ g)
    (profile : SharpProfile γ L C T) (cert : Certificate)
    (hbox : cert.Encloses ((lam : ℂ) • massMatrix N L -
      ((a : ℂ) • shearMatrix γ N L - (b : ℂ) • stiffnessMatrix N L)))
    (hcheck : cert.Checks (N + 1))
    (slices : ∀ᵐ t ∂timeMeasure t0 t1, SharpSlice p (shear (c t)) γ δ₁ S₁)
    (jetWord : ∀ᵐ t ∂timeMeasure t0 t1, ‖jetKernel p k (jet (c t))‖ ≤ J)
    (liftWord : ∀ᵐ t ∂timeMeasure t0 t1, liftNorm p k (lift (c t)) ≤ Cw)
    (surfaceWord : ∀ᵐ t ∂timeMeasure t0 t1, |surface (c t)| ≤ s) :
    CellPort p k c t0 t1 (d * (1 + θ) + e2) κ g :=
  supplied_cellPort_of_checks p k duration rows.supplied
    (by
      filter_upwards [slices] with t slice
      exact sharp_mainBound_of_rows p k rows profile cert hbox hcheck slice)
    jetWord liftWord surfaceWord

end Cell

end

end Navier.Semantics.DriftSharpPort

/-! Axiom pins. -/

/-- info: 'Navier.Semantics.DriftSharpPort.sharp_native_shear_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpPort.sharp_native_shear_le

/-- info: 'Navier.Semantics.DriftSharpPort.nativeShear_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpPort.nativeShear_congr

/-- info: 'Navier.Semantics.DriftSharpPort.mainBound_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpPort.mainBound_mono

/-- info: 'Navier.Semantics.DriftSharpPort.mainBound_of_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpPort.mainBound_of_sharp

/-- info: 'Navier.Semantics.DriftSharpPort.remote_of_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpPort.remote_of_shape

/-- info: 'Navier.Semantics.DriftSharpPort.SharpRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpPort.SharpRows

/-- info: 'Navier.Semantics.DriftSharpPort.SharpProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpPort.SharpProfile

/-- info: 'Navier.Semantics.DriftSharpPort.SharpSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpPort.SharpSlice

/-- info: 'Navier.Semantics.DriftSharpPort.SharpRows.width_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpPort.SharpRows.width_le

/-- info: 'Navier.Semantics.DriftSharpPort.sharp_mainBound_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpPort.sharp_mainBound_of_rows

/-- info: 'Navier.Semantics.DriftSharpPort.sharp_cellPort_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpPort.sharp_cellPort_of_checks
