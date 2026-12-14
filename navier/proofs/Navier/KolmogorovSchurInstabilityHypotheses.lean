import Mathlib

/-!
# Kolmogorov Schur Continued-Fraction Instability & Gronwall-Free Dissipation Hypotheses

Mechanizes the highest-leverage constructive results and counterexamples on bypassing
the IVP Gronwall wall:

- **H1 (Meshalkin-Sinai Schur Continued-Fraction Characteristic Function)**:
  Exact antitone Schur recursion `g_n(lam) = (lam + nu * d_n + c_n * g_{n+1}(lam))^{-1}`
  for the planar Kolmogorov characteristic model at `nu = 1/10`, rigorous two-sided rational
  enclosure propagation, kernel-checked depth-2 `(1/4, 1/2)` and depth-5
  `(276943/10^6, 276944/10^6)` rational interval sign-change certificates, and a conditional
  strict-monotonicity uniqueness theorem (`F'(lam) > 1` on `[0, infinity)`) enclosing a unique
  real scalar characteristic root in `(276943/10^6, 276944/10^6)` for any differentiable Schur
  tail satisfying `g_1(lam) = (lam + 1/2 + (13/340) * g_2(lam))^{-1}`,
  `|g_2'(lam)| <= (lam + 17/10)^{-2}`, and the depth-5 endpoint recurrence (the infinite-dimensional
  operator-to-eigenmode correspondence is external to this scalar module).
- **H2 (Gronwall-Free Period-`2 * pi` Taylor-Green Dissipation Window)**:
  In period-`2 * pi` torus normalization (`[0, 2 * pi]^3`, Laplacian eigenvalue `|k|^2 = 3`,
  dimensionless viscosity `nu` and time `T`), exact `intervalIntegral` derivation of the two-sided
  dissipation enclosure
  `6 nu (T - (1 + 3 nu) T^2 + (1 + 3 nu)^2 T^3 / 3) <= D(T) / E_0 <= 1 - (1 - (1 + 3 nu) T)^2`
  without tangent propagation, instantiated at period-`2 * pi` dimensionless `nu = 1/100, T = 1/10`
  to `[2701609 / 500000000, 195391 / 1000000]`.
- **H3 (Sharp Refutations: Periodic Energy Dissipation Vanishing, Energy-Only Enstrophy, & Dissipative Adjoint)**:
  Energy identity proving identically vanishing dissipation `Omega = 0` under periodic energy
  `E(T) = E(0)` and `E' + 2 nu Omega <= 0`; single-mode unit-energy shear family with exact
  `intervalIntegral` `L^2` energy `1` and enstrophy `n^2 -> infinity`; and `diag(2, 1/2)^N`
  refuting uniform primal/adjoint exponential sensitivity across all outputs.
-/

namespace Navier.KolmogorovSchurInstabilityHypotheses

open scoped BigOperators Matrix

/-! ## H1: Meshalkin-Sinai Schur Continued-Fraction Instability for Planar Kolmogorov Flow -/

/-- Transverse harmonic Laplacian eigenvalue `d_n = 1 + 4 n^2` for streamwise wavenumber `1`. -/
def kolmDiag (n : ℕ) : ℚ := 1 + 4 * (n : ℚ) ^ 2

/-- Inviscid vorticity coupling weight `w_n = (d_n - 4) / d_n = (4 n^2 - 3) / (4 n^2 + 1)`. -/
def kolmWeight (n : ℕ) : ℚ := (kolmDiag n - 4) / kolmDiag n

/-- Positive adjacent-mode Schur coupling `c_n = (1 / 4) * w_n * w_{n+1}` for `n >= 1`. -/
def kolmCoupling (n : ℕ) : ℚ := (1 / 4 : ℚ) * kolmWeight n * kolmWeight (n + 1)

theorem kolmDiag_pos (n : ℕ) : (0 : ℚ) < kolmDiag n := by
  unfold kolmDiag
  positivity

theorem kolmWeight_pos {n : ℕ} (hn : 1 ≤ n) : (0 : ℚ) < kolmWeight n := by
  unfold kolmWeight kolmDiag
  have h1 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hnum : (0 : ℚ) < 1 + 4 * (n : ℚ) ^ 2 - 4 := by nlinarith
  have hden : (0 : ℚ) < 1 + 4 * (n : ℚ) ^ 2 := by positivity
  exact div_pos hnum hden

theorem kolmCoupling_pos {n : ℕ} (hn : 1 ≤ n) : (0 : ℚ) < kolmCoupling n := by
  unfold kolmCoupling
  have h1 := kolmWeight_pos hn
  have h2 := kolmWeight_pos (Nat.le_succ_of_le hn)
  positivity

/-- Real-valued Schur continued-fraction step at mode `n`. -/
noncomputable def schurStep (lam ν : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (lam + ν * (kolmDiag n : ℝ) + (kolmCoupling n : ℝ) * x)⁻¹

/-- Order-reversing (antitone) property of `schurStep` on `[0, infinity)` for `n >= 1`. -/
theorem schurStep_antitone {lam ν x y : ℝ} {n : ℕ}
    (hlam : 0 ≤ lam) (hν : 0 < ν) (hn : 1 ≤ n) (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 < schurStep lam ν n y ∧ schurStep lam ν n y ≤ schurStep lam ν n x := by
  unfold schurStep
  have hd : (0 : ℝ) < (kolmDiag n : ℝ) := by exact_mod_cast kolmDiag_pos n
  have hc : (0 : ℝ) < (kolmCoupling n : ℝ) := by exact_mod_cast kolmCoupling_pos hn
  have hden_x : 0 < lam + ν * (kolmDiag n : ℝ) + (kolmCoupling n : ℝ) * x := by
    have : 0 ≤ (kolmCoupling n : ℝ) * x := mul_nonneg (le_of_lt hc) hx
    nlinarith
  have hden_le :
      lam + ν * (kolmDiag n : ℝ) + (kolmCoupling n : ℝ) * x ≤
        lam + ν * (kolmDiag n : ℝ) + (kolmCoupling n : ℝ) * y := by
    have := mul_le_mul_of_nonneg_left hxy (le_of_lt hc)
    linarith
  have hden_y : 0 < lam + ν * (kolmDiag n : ℝ) + (kolmCoupling n : ℝ) * y :=
    lt_of_lt_of_le hden_x hden_le
  exact ⟨inv_pos.mpr hden_y, inv_anti₀ hden_x hden_le⟩

/-- Backward rational interval propagator from mode `n` down to mode `1` for `nu = 1/10`. -/
def schurPropagate (lam : ℚ) : ℕ → ℚ × ℚ → ℚ × ℚ
  | 0, iv => iv
  | k + 1, (lo, hi) =>
    let n := k + 1
    let diag := lam + kolmDiag n / 10
    let c := kolmCoupling n
    let nextLo := (diag + c * hi)⁻¹
    let nextHi := (diag + c * lo)⁻¹
    schurPropagate lam k (nextLo, nextHi)

/-- Rational interval candidate for the tail resolvent `g_1(lam)` at `nu = 1/10`.
Certified as a valid two-sided enclosure `lo <= g 1 <= hi` ONLY on the domain `lam >= 0` with
positive `depth = m + 1` for a tail sequence `g` satisfying `0 <= g (m + 1) <= (lam + d_{m+1}/10)^{-1}`
and the Schur recurrence `g n = schurStep lam (1/10) n (g (n + 1))` for `1 <= n <= m`
(see `schurPropagate_sound` / `kolmCharInterval_sound`); outside `lam >= 0`, endpoints can invert. -/
def schurInterval (lam : ℚ) (depth : ℕ) : ℚ × ℚ :=
  match depth with
  | 0 => (0, (lam + kolmDiag 0 / 10)⁻¹)
  | m + 1 =>
    let initHi := (lam + kolmDiag (m + 1) / 10)⁻¹
    schurPropagate lam m (0, initHi)

/-- Rational interval candidate for the scalar characteristic function
`F(lam) = lam + 1/10 - (3/10) * g_1(lam)`.
Certified as a valid two-sided enclosure ONLY on `lam >= 0` with `depth = m + 1` under the tail
bound and Schur recurrence hypotheses of `kolmCharInterval_sound`. -/
def kolmCharInterval (lam : ℚ) (depth : ℕ) : ℚ × ℚ :=
  let (lo, hi) := schurInterval lam depth
  (lam + 1 / 10 - (3 / 10) * hi, lam + 1 / 10 - (3 / 10) * lo)

/-- Soundness of backward rational interval propagation for any exact Schur tail sequence `g`. -/
theorem schurPropagate_sound (lam : ℚ) (hlam : 0 ≤ lam) (g : ℕ → ℝ) :
    ∀ (k : ℕ) (lo hi : ℚ),
      0 ≤ lo →
      (lo : ℝ) ≤ g (k + 1) →
      g (k + 1) ≤ (hi : ℝ) →
      (∀ n, 1 ≤ n → n ≤ k → g n = schurStep (lam : ℝ) (1 / 10) n (g (n + 1))) →
      ((schurPropagate lam k (lo, hi)).1 : ℝ) ≤ g 1 ∧
      g 1 ≤ ((schurPropagate lam k (lo, hi)).2 : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro lo hi _ hlo hhi _
    simpa [schurPropagate] using And.intro hlo hhi
  | succ k ih =>
    intro lo hi hlo0 hlo hhi hrec
    have hlam_r : (0 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
    have hlo0_r : (0 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo0
    have hhi0_r : (0 : ℝ) ≤ (hi : ℝ) := le_trans hlo0_r (le_trans hlo hhi)
    have hn1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hstep_g : g (k + 1) = schurStep (lam : ℝ) (1 / 10) (k + 1) (g (k + 2)) :=
      hrec (k + 1) hn1 (le_refl (k + 1))
    have hanti_hi := schurStep_antitone hlam_r (by norm_num : (0 : ℝ) < 1 / 10) hn1
      (le_trans hlo0_r hlo) hhi
    have hanti_lo := schurStep_antitone hlam_r (by norm_num : (0 : ℝ) < 1 / 10) hn1
      hlo0_r hlo
    set nextLo : ℚ := (lam + kolmDiag (k + 1) / 10 + kolmCoupling (k + 1) * hi)⁻¹
    set nextHi : ℚ := (lam + kolmDiag (k + 1) / 10 + kolmCoupling (k + 1) * lo)⁻¹
    have hcast_lo : (nextLo : ℝ) = schurStep (lam : ℝ) (1 / 10) (k + 1) (hi : ℝ) := by
      dsimp only [nextLo, schurStep]
      push_cast
      ring_nf
    have hcast_hi : (nextHi : ℝ) = schurStep (lam : ℝ) (1 / 10) (k + 1) (lo : ℝ) := by
      dsimp only [nextHi, schurStep]
      push_cast
      ring_nf
    have hnextLo_nonneg : (0 : ℚ) ≤ nextLo := by
      have hpos_r : (0 : ℝ) < (nextLo : ℝ) := by
        rw [hcast_lo]; exact hanti_hi.1
      exact_mod_cast le_of_lt hpos_r
    have hnext_lo_le : (nextLo : ℝ) ≤ g (k + 1) := by
      rw [hcast_lo, hstep_g]; exact hanti_hi.2
    have hnext_hi_ge : g (k + 1) ≤ (nextHi : ℝ) := by
      rw [hcast_hi, hstep_g]; exact hanti_lo.2
    simpa [schurPropagate, nextLo, nextHi] using
      ih nextLo nextHi hnextLo_nonneg hnext_lo_le hnext_hi_ge
        (fun n hn1' hnk => hrec n hn1' (Nat.le_succ_of_le hnk))

/-- End-to-end soundness of `kolmCharInterval`: for any exact Schur tail `g` with `0 <= g N <= (lam + d_N / 10)^{-1}`,
the characteristic value `F(lam) = lam + 1/10 - (3/10) * g 1` lies inside `kolmCharInterval lam N`. -/
theorem kolmCharInterval_sound {lam : ℚ} (hlam : 0 ≤ lam) {m : ℕ} (g : ℕ → ℝ)
    (hg_nonneg : 0 ≤ g (m + 1))
    (hg_upper : g (m + 1) ≤ ((lam + kolmDiag (m + 1) / 10)⁻¹ : ℚ))
    (hrec : ∀ n, 1 ≤ n → n ≤ m → g n = schurStep (lam : ℝ) (1 / 10) n (g (n + 1))) :
    ((kolmCharInterval lam (m + 1)).1 : ℝ) ≤ (lam : ℝ) + 1 / 10 - (3 / 10) * g 1 ∧
    (lam : ℝ) + 1 / 10 - (3 / 10) * g 1 ≤ ((kolmCharInterval lam (m + 1)).2 : ℝ) := by
  have hprop := schurPropagate_sound lam hlam g m 0 (lam + kolmDiag (m + 1) / 10)⁻¹
    (le_refl 0) (by simpa using hg_nonneg) hg_upper hrec
  unfold kolmCharInterval schurInterval
  dsimp only
  push_cast
  constructor <;> linarith [hprop.1, hprop.2]

/-- Kernel-checked depth-2 rational interval sign change for the scalar Schur characteristic
function: upper endpoint `< 0` at `1/4` and lower endpoint `> 0` at `1/2`. -/
theorem kolmogorov_depth2_sign_change :
    (kolmCharInterval (1 / 4) 2).2 < 0 ∧ 0 < (kolmCharInterval (1 / 2) 2).1 := by
  norm_num [kolmCharInterval, schurInterval, schurPropagate, kolmCoupling, kolmWeight, kolmDiag]

/-- Kernel-checked depth-5 rational interval sign change for the scalar Schur characteristic
function at `276943 / 10^6` and `276944 / 10^6` (yielding a conditional six-digit enclosure for
a scalar characteristic root when combined with the tail hypotheses in
`kolmogorov_depth5_unique_unstable_root`). -/
theorem kolmogorov_depth5_sign_change :
    (kolmCharInterval (276943 / 1000000) 5).2 < 0 ∧
    0 < (kolmCharInterval (276944 / 1000000) 5).1 := by
  norm_num [kolmCharInterval, schurInterval, schurPropagate, kolmCoupling, kolmWeight, kolmDiag]

/-- Conditional global strict monotonicity and uniqueness for a scalar Schur characteristic
function on `[0, infinity)`: if `g1(lam) = (lam + 1/2 + (13/340) * g2(lam))^{-1}` with
`|g2'(lam)| <= (lam + 17/10)^{-2}`, then `F'(lam) = 1 - (3/10) * g1'(lam) > 1` for all `lam >= 0`,
so any sign change `F(a) < 0 < F(b)` certifies a unique real scalar root `lam* in (a, b)` on
`[0, infinity)`. -/
theorem kolmChar_unique_root_of_sign_change
    {g1 g1' g2 g2' : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b)
    (hg1_eq : ∀ lam ≥ 0, g1 lam = (lam + 1 / 2 + (13 / 340) * g2 lam)⁻¹)
    (hg1_pos : ∀ lam ≥ 0, 0 < g1 lam)
    (hg1_deriv : ∀ lam ≥ 0, HasDerivAt g1 (g1' lam) lam)
    (hg2_deriv : ∀ lam ≥ 0, HasDerivAt g2 (g2' lam) lam)
    (hg2_bound : ∀ lam ≥ 0, |g2' lam| ≤ (lam + 17 / 10)⁻¹ ^ 2)
    (hneg : a + 1 / 10 - (3 / 10) * g1 a < 0)
    (hpos : 0 < b + 1 / 10 - (3 / 10) * g1 b) :
    let F : ℝ → ℝ := fun lam => lam + 1 / 10 - (3 / 10) * g1 lam
    (∀ lam ≥ 0, HasDerivAt F (1 - (3 / 10) * g1' lam) lam ∧ 1 < 1 - (3 / 10) * g1' lam) ∧
    (∃! lam : ℝ, 0 ≤ lam ∧ F lam = 0) ∧
    (∃ lam ∈ Set.Ioo a b, F lam = 0) := by
  dsimp only
  let F : ℝ → ℝ := fun lam => lam + 1 / 10 - (3 / 10) * g1 lam
  have hF_deriv : ∀ lam ≥ 0, HasDerivAt F (1 - (3 / 10) * g1' lam) lam ∧ 1 < 1 - (3 / 10) * g1' lam := by
    intro lam hlam
    have h1 : HasDerivAt F (1 - (3 / 10) * g1' lam) lam := by
      have ha1 : HasDerivAt (fun x => x + 1 / 10) 1 lam := (hasDerivAt_id lam).add_const (1 / 10)
      have ha2 : HasDerivAt (fun x => (3 / 10) * g1 x) ((3 / 10) * g1' lam) lam :=
        (hg1_deriv lam hlam).const_mul (3 / 10)
      exact ha1.fun_sub ha2
    -- Differentiate `g1(x) * (x + 1/2 + (13/340) * g2(x)) = 1` at `lam` via the product rule.
    have hden_ne : lam + 1 / 2 + (13 / 340) * g2 lam ≠ 0 := by
      intro h0
      have hval := hg1_eq lam hlam
      rw [h0, inv_zero] at hval
      linarith [hg1_pos lam hlam]
    have hden_deriv :
        HasDerivAt (fun x => x + 1 / 2 + (13 / 340) * g2 x) (1 + (13 / 340) * g2' lam) lam := by
      have d1 : HasDerivAt (fun x => x + 1 / 2) 1 lam := (hasDerivAt_id lam).add_const (1 / 2)
      have d2 : HasDerivAt (fun x => (13 / 340) * g2 x) ((13 / 340) * g2' lam) lam :=
        (hg2_deriv lam hlam).const_mul (13 / 340)
      exact d1.fun_add d2
    -- Differentiate the product identity on `Ici 0` (covering both `lam > 0` and `lam = 0`).
    have hprod_within :
        HasDerivWithinAt (fun x => g1 x * (x + 1 / 2 + (13 / 340) * g2 x))
          (g1' lam * (lam + 1 / 2 + (13 / 340) * g2 lam) + g1 lam * (1 + (13 / 340) * g2' lam))
          (Set.Ici 0) lam :=
      ((hg1_deriv lam hlam).fun_mul hden_deriv).hasDerivWithinAt
    have hconst_within :
        HasDerivWithinAt (fun x => g1 x * (x + 1 / 2 + (13 / 340) * g2 x)) 0 (Set.Ici 0) lam := by
      have heq : Set.EqOn (fun x => g1 x * (x + 1 / 2 + (13 / 340) * g2 x)) (fun _ => (1 : ℝ)) (Set.Ici 0) := by
        intro x hx
        have hx0 : 0 ≤ x := hx
        have hx_den_ne : x + 1 / 2 + (13 / 340) * g2 x ≠ 0 := by
          intro h0
          have hval := hg1_eq x hx0
          rw [h0, inv_zero] at hval
          linarith [hg1_pos x hx0]
        change g1 x * (x + 1 / 2 + (13 / 340) * g2 x) = 1
        rw [hg1_eq x hx0, inv_mul_cancel₀ hx_den_ne]
      exact (hasDerivWithinAt_const lam (Set.Ici 0) (1 : ℝ)).congr heq (heq hlam)
    have hzero :
        g1' lam * (lam + 1 / 2 + (13 / 340) * g2 lam) + g1 lam * (1 + (13 / 340) * g2' lam) = 0 := by
      have h1 := hprod_within.derivWithin (uniqueDiffOn_Ici 0 lam hlam)
      have h2 := hconst_within.derivWithin (uniqueDiffOn_Ici 0 lam hlam)
      linarith
    -- Since `g1 lam > 0`, `lam + 1/2 + (13/340) * g2 lam = (g1 lam)⁻¹ > 0`, and `1 + (13/340) * g2' lam > 0`,
    -- we get `g1' lam < 0`, hence `1 - (3/10) * g1' lam > 1`.
    have hden_pos : 0 < lam + 1 / 2 + (13 / 340) * g2 lam := by
      have hval := hg1_eq lam hlam
      have hpos1 := hg1_pos lam hlam
      rw [hval] at hpos1
      exact inv_pos.mp hpos1
    have hg2_abs_le : |g2' lam| ≤ (10 / 17 : ℝ) ^ 2 := by
      have hle1 := hg2_bound lam hlam
      have hinv_le : (lam + 17 / 10)⁻¹ ≤ (17 / 10 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) (by linarith)
      have hsq_le : (lam + 17 / 10)⁻¹ ^ 2 ≤ ((17 / 10 : ℝ)⁻¹) ^ 2 := by
        nlinarith [inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ lam + 17 / 10)]
      have hrew : ((17 / 10 : ℝ)⁻¹) ^ 2 = (10 / 17 : ℝ) ^ 2 := by norm_num
      linarith
    have h1_plus_pos : 0 < 1 + (13 / 340) * g2' lam := by
      have hlow : -((10 / 17 : ℝ) ^ 2) ≤ g2' lam := neg_le_of_abs_le hg2_abs_le
      nlinarith
    have hg1'_neg : g1' lam < 0 := by
      have hprod_pos : 0 < g1 lam * (1 + (13 / 340) * g2' lam) :=
        mul_pos (hg1_pos lam hlam) h1_plus_pos
      nlinarith
    exact ⟨h1, by linarith⟩
  -- Strict monotonicity of `F` on `[0, infinity)` from `F' > 1 > 0`.
  have hF_strictMono : StrictMonoOn F (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun x hx => (hF_deriv x hx).1.continuousAt.continuousWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
      rw [(hF_deriv x hx0).1.deriv]
      linarith [(hF_deriv x hx0).2]
  -- Existence in `(a, b)` via IVT on `[a, b]`.
  have hcont_ab : ContinuousOn F (Set.Icc a b) := fun x hx =>
    (hF_deriv x (le_trans ha hx.1)).1.continuousAt.continuousWithinAt
  have hFa : F a < 0 := hneg
  have hFb : 0 < F b := hpos
  have h0_mem : (0 : ℝ) ∈ Set.Icc (F a) (F b) := ⟨le_of_lt hFa, le_of_lt hFb⟩
  obtain ⟨r, hr_icc, hr_zero⟩ := intermediate_value_Icc (le_of_lt hab) hcont_ab h0_mem
  have hr_ioo : r ∈ Set.Ioo a b := by
    refine ⟨lt_of_le_of_ne hr_icc.1 ?_, lt_of_le_of_ne hr_icc.2 ?_⟩
    · intro heq; rw [← heq] at hr_zero; linarith
    · intro heq; rw [heq] at hr_zero; linarith
  refine ⟨hF_deriv, ?_, ⟨r, hr_ioo, hr_zero⟩⟩
  refine ⟨r, ⟨le_trans ha hr_icc.1, hr_zero⟩, ?_⟩
  intro y ⟨hy0, hy_zero⟩
  have hFy : F y = 0 := hy_zero
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hF_strictMono hy0 (le_trans ha hr_icc.1) hlt
    linarith
  · have := hF_strictMono (le_trans ha hr_icc.1) hy0 hgt
    linarith

/-- Conditional depth-5 scalar root enclosure: chaining `kolmCharInterval_sound`,
`kolmogorov_depth5_sign_change`, and `kolmChar_unique_root_of_sign_change` proves that any
differentiable scalar Schur tail satisfying the depth-5 recurrence at `276943/10^6` and
`276944/10^6` and the derivative envelope `|g2'(lam)| <= (lam + 17/10)^{-2}` admits a unique
real root `lam* >= 0` of `F(lam) = lam + 1/10 - (3/10) * g(lam, 1)`, localized inside
`(276943 / 10^6, 276944 / 10^6)`. -/
theorem kolmogorov_depth5_unique_unstable_root
    {g : ℝ → ℕ → ℝ} {g1' g2' : ℝ → ℝ}
    (hg_nonneg : ∀ lam ∈ ({(276943 / 1000000 : ℝ), (276944 / 1000000 : ℝ)} : Set ℝ),
      0 ≤ g lam 5)
    (hg_upper_l : g (276943 / 1000000) 5 ≤ (((276943 / 1000000 : ℚ) + kolmDiag 5 / 10)⁻¹ : ℚ))
    (hg_upper_r : g (276944 / 1000000) 5 ≤ (((276944 / 1000000 : ℚ) + kolmDiag 5 / 10)⁻¹ : ℚ))
    (hg_rec_l : ∀ n, 1 ≤ n → n ≤ 4 →
      g (276943 / 1000000) n = schurStep (276943 / 1000000 : ℝ) (1 / 10) n (g (276943 / 1000000) (n + 1)))
    (hg_rec_r : ∀ n, 1 ≤ n → n ≤ 4 →
      g (276944 / 1000000) n = schurStep (276944 / 1000000 : ℝ) (1 / 10) n (g (276944 / 1000000) (n + 1)))
    (hg1_eq : ∀ lam ≥ 0, g lam 1 = (lam + 1 / 2 + (13 / 340) * g lam 2)⁻¹)
    (hg1_pos : ∀ lam ≥ 0, 0 < g lam 1)
    (hg1_deriv : ∀ lam ≥ 0, HasDerivAt (fun x => g x 1) (g1' lam) lam)
    (hg2_deriv : ∀ lam ≥ 0, HasDerivAt (fun x => g x 2) (g2' lam) lam)
    (hg2_bound : ∀ lam ≥ 0, |g2' lam| ≤ (lam + 17 / 10)⁻¹ ^ 2) :
    let F : ℝ → ℝ := fun lam => lam + 1 / 10 - (3 / 10) * g lam 1
    (∃! lam : ℝ, 0 ≤ lam ∧ F lam = 0) ∧
    (∃ lam ∈ Set.Ioo (276943 / 1000000 : ℝ) (276944 / 1000000 : ℝ), F lam = 0) := by
  have h5 := kolmogorov_depth5_sign_change
  have hl_iv := kolmCharInterval_sound (lam := (276943 / 1000000 : ℚ)) (by norm_num) (m := 4)
    (g (276943 / 1000000)) (hg_nonneg _ (by simp)) hg_upper_l (by simpa using hg_rec_l)
  have hr_iv := kolmCharInterval_sound (lam := (276944 / 1000000 : ℚ)) (by norm_num) (m := 4)
    (g (276944 / 1000000)) (hg_nonneg _ (by simp)) hg_upper_r (by simpa using hg_rec_r)
  have hneg : (276943 / 1000000 : ℝ) + 1 / 10 - (3 / 10) * g (276943 / 1000000) 1 < 0 := by
    have hhi : ((kolmCharInterval (276943 / 1000000) 5).2 : ℝ) < 0 := by exact_mod_cast h5.1
    push_cast at hl_iv
    linarith [hl_iv.2, hhi]
  have hpos : 0 < (276944 / 1000000 : ℝ) + 1 / 10 - (3 / 10) * g (276944 / 1000000) 1 := by
    have hlo : (0 : ℝ) < ((kolmCharInterval (276944 / 1000000) 5).1 : ℝ) := by exact_mod_cast h5.2
    push_cast at hr_iv
    linarith [hr_iv.1, hlo]
  have huniq := kolmChar_unique_root_of_sign_change
    (g1 := fun x => g x 1) (g1' := g1') (g2 := fun x => g x 2) (g2' := g2')
    (a := (276943 / 1000000 : ℝ)) (b := (276944 / 1000000 : ℝ))
    (by norm_num) (by norm_num) hg1_eq hg1_pos hg1_deriv hg2_deriv hg2_bound hneg hpos
  exact ⟨huniq.2.1, huniq.2.2⟩

/-! ## H2: Gronwall-Free Period-`2 * pi` Taylor-Green Dissipation Window -/

/-- Weak-solution entry point for the Gronwall-free two-sided dissipation enclosure in period-`2 * pi`
torus normalization (`[0, 2 * pi]^3`, Laplacian eigenvalue `|k|^2 = 3`, dissipation coefficient
`2 * nu * 3 = 6 * nu`, dimensionless viscosity `nu` and time `T`): accepts the integrated
mode-correlation lower bound `a(t) >= 1 - (1 + 3 * nu) * t` on `[0, T]` and integrability of `a^2`
directly (without requiring pointwise differentiability of `a` at every point or at the endpoints). -/
theorem tg_gronwall_free_dissipation_window_of_lower_bound
    {E D a : ℝ → ℝ} {ν T E0 : ℝ}
    (hν : 0 < ν) (hT : 0 ≤ T) (hE0 : 0 < E0)
    (hsT : (1 + 3 * ν) * T ≤ 1)
    (hbal : E T + D T ≤ E0)
    (hcs : a T ^ 2 * E0 ≤ E T)
    (ha_int : IntervalIntegrable (fun t => (a t) ^ 2) MeasureTheory.volume 0 T)
    (ha_ge : ∀ t ∈ Set.Icc (0 : ℝ) T, 1 - (1 + 3 * ν) * t ≤ a t)
    (hD_lower : ∫ t in (0 : ℝ)..T, 6 * ν * (a t) ^ 2 * E0 ≤ D T) :
    let s := 1 + 3 * ν
    6 * ν * (T - s * T ^ 2 + s ^ 2 * T ^ 3 / 3) ≤ D T / E0 ∧
    D T / E0 ≤ 1 - (1 - s * T) ^ 2 := by
  dsimp only
  set s : ℝ := 1 + 3 * ν
  have ha_nonneg_lin : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ 1 - s * t := by
    intro t ht
    have hs_pos : 0 < s := by dsimp only [s]; linarith
    have : s * t ≤ s * T := mul_le_mul_of_nonneg_left ht.2 (le_of_lt hs_pos)
    linarith
  -- Upper bound on `D T / E0`: `D T <= E0 - E T <= E0 * (1 - a(T)^2) <= E0 * (1 - (1 - s T)^2)`.
  have hupper : D T / E0 ≤ 1 - (1 - s * T) ^ 2 := by
    rw [div_le_iff₀ hE0]
    have haT := ha_ge T ⟨hT, le_refl T⟩
    have hlinT := ha_nonneg_lin T ⟨hT, le_refl T⟩
    have hsq : (1 - s * T) ^ 2 ≤ a T ^ 2 := by nlinarith
    have hsq_E0 : (1 - s * T) ^ 2 * E0 ≤ a T ^ 2 * E0 :=
      mul_le_mul_of_nonneg_right hsq (le_of_lt hE0)
    linarith
  -- Lower bound on `D T / E0`: compare integrands `6 nu (1 - s t)^2 E0 <= 6 nu a(t)^2 E0` and evaluate exact integral.
  have hInt_a : IntervalIntegrable (fun t => 6 * ν * (a t) ^ 2 * E0) MeasureTheory.volume 0 T :=
    (ha_int.const_mul (6 * ν)).mul_const E0
  have hInt_lin : IntervalIntegrable (fun t => 6 * ν * (1 - s * t) ^ 2 * E0) MeasureTheory.volume 0 T := by
    have hc : ContinuousOn (fun t => 6 * ν * (1 - s * t) ^ 2 * E0) (Set.uIcc 0 T) := by fun_prop
    exact hc.intervalIntegrable
  have hmono_int :
      (∫ t in (0 : ℝ)..T, 6 * ν * (1 - s * t) ^ 2 * E0) ≤
        ∫ t in (0 : ℝ)..T, 6 * ν * (a t) ^ 2 * E0 := by
    apply intervalIntegral.integral_mono_on hT hInt_lin hInt_a
    intro t ht
    have h1 := ha_ge t ht
    have h2 := ha_nonneg_lin t ht
    have hsq : (1 - s * t) ^ 2 ≤ (a t) ^ 2 := by nlinarith
    have hcoef : 0 ≤ 6 * ν * E0 := by positivity
    nlinarith
  -- Exact antiderivative of `6 nu (1 - s t)^2 E0` is `6 nu E0 * (t - s t^2 + s^2 t^3 / 3)`.
  let F : ℝ → ℝ := fun t => 6 * ν * E0 * (t - s * t ^ 2 + s ^ 2 * t ^ 3 / 3)
  have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt F (6 * ν * (1 - s * t) ^ 2 * E0) t := by
    intro t _
    have d1 : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
    have d2 : HasDerivAt (fun u : ℝ => s * u ^ 2) (s * (2 * t)) t := by
      simpa using ((hasDerivAt_id t).fun_pow 2).const_mul s
    have d3 : HasDerivAt (fun u : ℝ => s ^ 2 * u ^ 3 / 3) (s ^ 2 * (3 * t ^ 2) / 3) t := by
      have := (((hasDerivAt_id t).fun_pow 3).const_mul (s ^ 2)).div_const 3
      simpa using this
    have dsum := (d1.fun_sub d2).fun_add d3
    exact (dsum.const_mul (6 * ν * E0)).congr_deriv (by ring)
  have hF_eval :
      (∫ t in (0 : ℝ)..T, 6 * ν * (1 - s * t) ^ 2 * E0) =
        6 * ν * E0 * (T - s * T ^ 2 + s ^ 2 * T ^ 3 / 3) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hInt_lin]
    simp [F]
  have hlower : 6 * ν * (T - s * T ^ 2 + s ^ 2 * T ^ 3 / 3) ≤ D T / E0 := by
    rw [le_div_iff₀ hE0]
    have hle := le_trans hmono_int hD_lower
    rw [hF_eval] at hle
    linarith
  exact ⟨hlower, hupper⟩

/-- Smooth-correlation wrapper around `tg_gronwall_free_dissipation_window_of_lower_bound`:
derives `a(t) >= 1 - (1 + 3 * nu) * t` on `[0, T]` from `a(0) = 1` and `a'(t) >= -(1 + 3 * nu)`. -/
theorem tg_gronwall_free_dissipation_window
    {E D a a' : ℝ → ℝ} {ν T E0 : ℝ}
    (hν : 0 < ν) (hT : 0 ≤ T) (hE0 : 0 < E0)
    (hsT : (1 + 3 * ν) * T ≤ 1)
    (hbal : E T + D T ≤ E0)
    (hcs : a T ^ 2 * E0 ≤ E T)
    (ha0 : a 0 = 1)
    (ha_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt a (a' t) t)
    (ha_slope : ∀ t ∈ Set.Icc 0 T, -(1 + 3 * ν) ≤ a' t)
    (hD_lower : ∫ t in (0 : ℝ)..T, 6 * ν * (a t) ^ 2 * E0 ≤ D T) :
    let s := 1 + 3 * ν
    6 * ν * (T - s * T ^ 2 + s ^ 2 * T ^ 3 / 3) ≤ D T / E0 ∧
    D T / E0 ≤ 1 - (1 - s * T) ^ 2 := by
  have ha_ge : ∀ t ∈ Set.Icc (0 : ℝ) T, 1 - (1 + 3 * ν) * t ≤ a t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [ha0]
    have hcont : ContinuousOn a (Set.Icc 0 t) := fun u hu =>
      (ha_deriv u ⟨hu.1, le_trans hu.2 ht.2⟩).continuousAt.continuousWithinAt
    have hd_open : ∀ u ∈ Set.Ioo 0 t, HasDerivAt a (a' u) u := fun u hu =>
      ha_deriv u ⟨le_of_lt hu.1, le_trans (le_of_lt hu.2) ht.2⟩
    obtain ⟨c, hc_mem, hc_mvt⟩ := exists_hasDerivAt_eq_slope a a' ht_pos hcont hd_open
    have hc_slope : -(1 + 3 * ν) ≤ (a t - a 0) / (t - 0) := by
      rw [← hc_mvt]
      exact ha_slope c ⟨le_of_lt hc_mem.1, le_trans (le_of_lt hc_mem.2) ht.2⟩
    have hmul := mul_le_mul_of_nonneg_right hc_slope (le_of_lt ht_pos)
    rw [sub_zero, div_mul_cancel₀ _ (ne_of_gt ht_pos), ha0] at hmul
    linarith
  have ha_int : IntervalIntegrable (fun t => (a t) ^ 2) MeasureTheory.volume 0 T := by
    have hcont_a : ContinuousOn a (Set.Icc 0 T) := fun u hu =>
      (ha_deriv u hu).continuousAt.continuousWithinAt
    have hc : ContinuousOn (fun t => (a t) ^ 2) (Set.uIcc 0 T) := by
      rw [Set.uIcc_of_le hT]
      exact hcont_a.pow 2
    exact hc.intervalIntegrable
  exact tg_gronwall_free_dissipation_window_of_lower_bound hν hT hE0 hsT hbal hcs ha_int ha_ge hD_lower

/-- Exact rational numbers for the period-`2 * pi` (`|k|^2 = 3`) Gronwall-free Taylor-Green
dissipation window at dimensionless `nu = 1/100, T = 1/10`. -/
theorem tg_dissipation_window_exact_values :
    let ν : ℚ := 1 / 100
    let T : ℚ := 1 / 10
    let s : ℚ := 1 + 3 * ν
    6 * ν * (T - s * T ^ 2 + s ^ 2 * T ^ 3 / 3) = 2701609 / 500000000 ∧
    1 - (1 - s * T) ^ 2 = 195391 / 1000000 ∧
    (0 : ℚ) < 2701609 / 500000000 ∧
    (2701609 : ℚ) / 500000000 < 195391 / 1000000 := by
  norm_num

/-! ## H3: Refutations (Periodic Energy Dissipation, Energy-Only Enstrophy, & Dissipative Adjoint) -/

/-- Vanishing dissipation under periodic energy: if `E(T) = E(0)` and
`E'(t) + 2 nu Omega(t) <= 0` on `[0, T]` with continuous `Omega >= 0` and `nu > 0`,
then `Omega(t) = 0` identically on `[0, T]` (which excludes nonconstant periodic velocity orbits
once conservation of the spatial mean is supplied from the momentum equation). -/
theorem periodic_energy_dissipation_vanishes
    {E E' Ω : ℝ → ℝ} {ν T : ℝ}
    (hν : 0 < ν) (hT : 0 < T)
    (hE_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt E (E' t) t)
    (hE'_cont : ContinuousOn E' (Set.Icc (0 : ℝ) T))
    (hΩ_cont : ContinuousOn Ω (Set.Icc (0 : ℝ) T))
    (hΩ_nn : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ Ω t)
    (hdiss : ∀ t ∈ Set.Icc (0 : ℝ) T, E' t + 2 * ν * Ω t ≤ 0)
    (hper : E T = E 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, Ω t = 0 := by
  have hIntE' : IntervalIntegrable E' MeasureTheory.volume 0 T := by
    rw [← Set.uIcc_of_le (le_of_lt hT)] at hE'_cont
    exact hE'_cont.intervalIntegrable
  have hIntΩ : IntervalIntegrable Ω MeasureTheory.volume 0 T := by
    rw [← Set.uIcc_of_le (le_of_lt hT)] at hΩ_cont
    exact hΩ_cont.intervalIntegrable
  have hFTC : ∫ t in (0 : ℝ)..T, E' t = 0 := by
    have hderiv_u : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt E (E' t) t := by
      rw [Set.uIcc_of_le (le_of_lt hT)]; exact hE_deriv
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_u hIntE', hper, sub_self]
  have hInt_le : ∫ t in (0 : ℝ)..T, (2 * ν * Ω t) ≤ ∫ t in (0 : ℝ)..T, (-E' t) := by
    apply intervalIntegral.integral_mono_on (le_of_lt hT) (hIntΩ.const_mul (2 * ν)) hIntE'.neg
    intro t ht
    change 2 * ν * Ω t ≤ -(E' t)
    linarith [hdiss t ht]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, hFTC, neg_zero] at hInt_le
  have hInt_nonpos : ∫ t in (0 : ℝ)..T, Ω t ≤ 0 := nonpos_of_mul_nonpos_right hInt_le (by positivity)
  have hInt_nonneg : 0 ≤ ∫ t in (0 : ℝ)..T, Ω t :=
    intervalIntegral.integral_nonneg (le_of_lt hT) hΩ_nn
  have hInt_zero : ∫ t in (0 : ℝ)..T, Ω t = 0 := le_antisymm hInt_nonpos hInt_nonneg
  -- If `Omega t0 > 0` at some `t0 in [0, T]`, continuity forces a positive subinterval integral, contradiction.
  intro t0 ht0
  by_contra hnz
  have hpos : 0 < Ω t0 := lt_of_le_of_ne (hΩ_nn t0 ht0) (Ne.symm hnz)
  have hnhds : Ω ⁻¹' Set.Ioi (Ω t0 / 2) ∈ nhdsWithin t0 (Set.Icc 0 T) :=
    (hΩ_cont t0 ht0) (Ioi_mem_nhds (half_lt_self hpos))
  rw [Metric.mem_nhdsWithin_iff] at hnhds
  obtain ⟨δ, hδ, hball⟩ := hnhds
  -- Construct a nonempty subinterval `[p, q] ⊆ [0, T] ∩ ball t0 δ` of positive length.
  set p : ℝ := max 0 (t0 - δ / 2)
  set q : ℝ := min T (t0 + δ / 2)
  have hpq : p < q := by
    dsimp only [p, q]
    simp only [max_lt_iff, lt_min_iff]
    exact ⟨⟨hT, by linarith [ht0.2]⟩, ⟨by linarith [ht0.1], by linarith⟩⟩
  have hp_ge : 0 ≤ p := le_max_left _ _
  have hq_le : q ≤ T := min_le_left _ _
  have hΩ_ge_on : ∀ t ∈ Set.Icc p q, Ω t0 / 2 ≤ Ω t := by
    intro t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) T := ⟨le_trans hp_ge ht.1, le_trans ht.2 hq_le⟩
    have ht_ball : t ∈ Metric.ball t0 δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : t0 - δ / 2 ≤ p := le_max_right _ _
      have h2 : q ≤ t0 + δ / 2 := min_le_right _ _
      constructor <;> linarith [ht.1, ht.2]
    exact le_of_lt (hball ⟨ht_ball, ht_icc⟩)
  have hsplit1 : (∫ t in (0 : ℝ)..p, Ω t) + (∫ t in p..q, Ω t) = ∫ t in (0 : ℝ)..q, Ω t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hIntΩ.mono_set (by rw [Set.uIcc_of_le hp_ge, Set.uIcc_of_le (le_of_lt hT)]; exact Set.Icc_subset_Icc_right (le_trans (le_of_lt hpq) hq_le)))
      (hIntΩ.mono_set (by rw [Set.uIcc_of_le (le_of_lt hpq), Set.uIcc_of_le (le_of_lt hT)]; exact Set.Icc_subset_Icc hp_ge hq_le))
  have hsplit2 : (∫ t in (0 : ℝ)..q, Ω t) + (∫ t in q..T, Ω t) = ∫ t in (0 : ℝ)..T, Ω t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hIntΩ.mono_set (by rw [Set.uIcc_of_le (le_trans hp_ge (le_of_lt hpq)), Set.uIcc_of_le (le_of_lt hT)]; exact Set.Icc_subset_Icc_right hq_le))
      (hIntΩ.mono_set (by rw [Set.uIcc_of_le hq_le, Set.uIcc_of_le (le_of_lt hT)]; exact Set.Icc_subset_Icc_left (le_trans hp_ge (le_of_lt hpq))))
  have hnn1 : 0 ≤ ∫ t in (0 : ℝ)..p, Ω t :=
    intervalIntegral.integral_nonneg hp_ge (fun t ht => hΩ_nn t ⟨ht.1, le_trans ht.2 (le_trans (le_of_lt hpq) hq_le)⟩)
  have hnn3 : 0 ≤ ∫ t in q..T, Ω t :=
    intervalIntegral.integral_nonneg hq_le (fun t ht => hΩ_nn t ⟨le_trans (le_trans hp_ge (le_of_lt hpq)) ht.1, ht.2⟩)
  have hmid_pos : (Ω t0 / 2) * (q - p) ≤ ∫ t in p..q, Ω t := by
    have hconst_int : ∫ _t in p..q, (Ω t0 / 2) = (q - p) * (Ω t0 / 2) := by
      simp [intervalIntegral.integral_const]
      ring
    have hle := intervalIntegral.integral_mono_on (le_of_lt hpq) intervalIntegrable_const
      (hIntΩ.mono_set (by rw [Set.uIcc_of_le (le_of_lt hpq), Set.uIcc_of_le (le_of_lt hT)]; exact Set.Icc_subset_Icc hp_ge hq_le))
      hΩ_ge_on
    linarith
  have hstrict_pos : 0 < (Ω t0 / 2) * (q - p) := mul_pos (half_pos hpos) (sub_pos.mpr hpq)
  linarith

/-- Unit-energy single-mode shear refutes any pointwise kinetic-energy-only enstrophy majorant:
for `u_n(y) = sqrt 2 * sin(n y)` (`n >= 1`), the mean-square kinetic energy over `[0, 2 pi]`
equals `1`, whereas the mean-square gradient (enstrophy) equals `n^2`, exceeding any fixed `C`. -/
theorem unit_energy_shear_refutes_energy_only_enstrophy_bound (C : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧
      (1 / (2 * Real.pi)) * (∫ y in (0 : ℝ)..(2 * Real.pi), (Real.sqrt 2 * Real.sin ((n : ℝ) * y)) ^ 2) = 1 ∧
      (1 / (2 * Real.pi)) * (∫ y in (0 : ℝ)..(2 * Real.pi), (Real.sqrt 2 * (n : ℝ) * Real.cos ((n : ℝ) * y)) ^ 2) = (n : ℝ) ^ 2 ∧
      C < (n : ℝ) ^ 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 C)
  have hn1_r : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  have hn1 : 1 ≤ n := by exact_mod_cast le_of_lt hn1_r
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans zero_lt_one hn1_r
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨n, hn1, ?_, ?_, ?_⟩
  · -- Antiderivative of `2 * sin^2(n y) = 1 - cos(2 n y)` is `y - sin(2 n y) / (2 n)`.
    let Fs : ℝ → ℝ := fun y => y - Real.sin (2 * (n : ℝ) * y) / (2 * (n : ℝ))
    have hd : ∀ y ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt Fs ((Real.sqrt 2 * Real.sin ((n : ℝ) * y)) ^ 2) y := by
      intro y _
      have hlin : HasDerivAt (fun u => 2 * (n : ℝ) * u) (2 * (n : ℝ)) y := by
        simpa using (hasDerivAt_id y).const_mul (2 * (n : ℝ))
      have hsin : HasDerivAt (fun u => Real.sin (2 * (n : ℝ) * u))
          (Real.cos (2 * (n : ℝ) * y) * (2 * (n : ℝ))) y := by
        simpa using hlin.sin
      have hsub := (hasDerivAt_id y).fun_sub (hsin.div_const (2 * (n : ℝ)))
      refine hsub.congr_deriv ?_
      have hcos2 : Real.cos (2 * (n : ℝ) * y) = 1 - 2 * Real.sin ((n : ℝ) * y) ^ 2 := by
        rw [show 2 * (n : ℝ) * y = 2 * ((n : ℝ) * y) by ring, Real.cos_two_mul']
        have := Real.sin_sq_add_cos_sq ((n : ℝ) * y)
        linarith
      rw [mul_pow, hsq2, hcos2]
      field_simp [hn_ne]
      ring
    have hcont : ContinuousOn (fun y => (Real.sqrt 2 * Real.sin ((n : ℝ) * y)) ^ 2) (Set.uIcc 0 (2 * Real.pi)) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    have hsin0 : Real.sin (2 * (n : ℝ) * (2 * Real.pi)) = 0 := by
      rw [show 2 * (n : ℝ) * (2 * Real.pi) = ((4 * n : ℕ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi (4 * n)
    simp only [Fs, hsin0, mul_zero, Real.sin_zero, zero_div, sub_zero]
    field_simp [hpi_ne]
  · -- Antiderivative of `2 n^2 cos^2(n y) = n^2 (1 + cos(2 n y))` is `n^2 * (y + sin(2 n y) / (2 n))`.
    let Fc : ℝ → ℝ := fun y => (n : ℝ) ^ 2 * (y + Real.sin (2 * (n : ℝ) * y) / (2 * (n : ℝ)))
    have hd : ∀ y ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt Fc ((Real.sqrt 2 * (n : ℝ) * Real.cos ((n : ℝ) * y)) ^ 2) y := by
      intro y _
      have hlin : HasDerivAt (fun u => 2 * (n : ℝ) * u) (2 * (n : ℝ)) y := by
        simpa using (hasDerivAt_id y).const_mul (2 * (n : ℝ))
      have hsin : HasDerivAt (fun u => Real.sin (2 * (n : ℝ) * u))
          (Real.cos (2 * (n : ℝ) * y) * (2 * (n : ℝ))) y := by
        simpa using hlin.sin
      have hadd := ((hasDerivAt_id y).fun_add (hsin.div_const (2 * (n : ℝ)))).const_mul ((n : ℝ) ^ 2)
      refine hadd.congr_deriv ?_
      have hcos2 : Real.cos (2 * (n : ℝ) * y) = 2 * Real.cos ((n : ℝ) * y) ^ 2 - 1 := by
        rw [show 2 * (n : ℝ) * y = 2 * ((n : ℝ) * y) by ring, Real.cos_two_mul]
      rw [mul_pow, mul_pow, hsq2, hcos2]
      field_simp [hn_ne]
      ring
    have hcont : ContinuousOn (fun y => (Real.sqrt 2 * (n : ℝ) * Real.cos ((n : ℝ) * y)) ^ 2) (Set.uIcc 0 (2 * Real.pi)) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    have hsin0 : Real.sin (2 * (n : ℝ) * (2 * Real.pi)) = 0 := by
      rw [show 2 * (n : ℝ) * (2 * Real.pi) = ((4 * n : ℕ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi (4 * n)
    simp only [Fc, hsin0, mul_zero, Real.sin_zero, zero_div, add_zero, sub_zero]
    field_simp [hpi_ne]
  · have hC_lt : C < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
    nlinarith

/-- Dissipative adjoint directional counterexample: `A = diag(2, 1/2)` is symmetric (so primal
and adjoint powers coincide with unstable growth `2^N`), yet along the stable output direction
`e_2` the gain is `2^{-N}`, with `2^N * 2^{-N} = 1`. -/
theorem dissipative_adjoint_diag_refutes_uniform_exponent (N : ℕ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1 / 2]
    let e1 : Fin 2 → ℝ := ![1, 0]
    let e2 : Fin 2 → ℝ := ![0, 1]
    Aᵀ = A ∧
    (A ^ N) *ᵥ e1 = ![(2 : ℝ) ^ N, 0] ∧
    (A ^ N) *ᵥ e2 = ![0, ((1 / 2 : ℝ) ^ N)] ∧
    (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ N = 1 := by
  dsimp only
  have hpow : ∀ k : ℕ, (!![(2 : ℝ), 0; 0, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ) ^ k =
      !![(2 : ℝ) ^ k, 0; 0, (1 / 2 : ℝ) ^ k] := by
    intro k
    induction k with
    | zero =>
      ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      rw [pow_succ, ih]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [hpow N]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [hpow N]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [← mul_pow]; norm_num

end Navier.KolmogorovSchurInstabilityHypotheses
