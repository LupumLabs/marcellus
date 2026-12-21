import Navier.Stokes3Analytic.ExactCentre
import Navier.Stokes3Analytic.LongWaveShear.Primitive

/-! Global convergence to the Kolmogorov flow on the full lattice of the `2π` cube.

`kolmogorov A` is `z_A = (A sin y, 0, 0)`, the multiple `A • shear` of the shear of
`LongWaveShear.Primitive`. It is finite, real, mean-zero, solenoidal and supported on `⊤`, it
does not advect itself (`B(z_A, z_A) = 0`), `E(z_A) = A²/2`, `A_σ(z_A) = |A| e^σ`,
`H₀(z_A) = |A|`, and since `-Δ z_A = z_A` its steady forcing `viscous ν z_A` is
`ν z_A = z_(ν A)`.

Coercivity. For `ν ≥ 0` the strain bound `|strain| ≤ H₀/2 E` and `E ≤ D` give
`Q ≥ (ν - |A|/2) E` (`kolmogorov_coercive_crude`). The strain of `z_A` pairs `w_x` at `l` with
`w_y` at `l ∓ e_y`, with weight `|A|/2` (`abs_pairTerm_le`), so it splits into the chains of
fixed `(l_x, l_z)`; on the axis chain `l_x = l_z = 0` solenoidality and zero mean kill `w_y`
(`axis_y_zero`). A Schur test with a weight `p` along the chains (`kolmogorov_coercive_weight`),
at the weight `8` at `l_y = 0` and `17/4` at `l_y = ±1` on the chains `l_x² + l_z² = 1` and `1`
elsewhere (`kolmogorov_coercive`), gives `Q ≥ (ν - 17|A|/64) E` for `ν ≥ 0` and
`17 |A| ≤ 64 ν`. For `ν > 0` the rate is positive when `|A|/ν < 64/17`, against `|A|/ν < 2` from
the crude bound.

`kolmogorov_global` is `ExactCentre.exact_centre_global_of_B` at `z_A` on `Λ = ⊤` with the box
bound `ExactCentre.lowConst_le_cube` of `C_N` and the weighted rate. `kolmogorov_instance` closes
its gate by `norm_num` at `ν = 3/5`, `A = 1`, `σ = 1/50`, `N = 16`, `δ = 39/10000`, `d = 1/100`,
`R = 141/50`, from `e^(1/50) ≤ 50/49` and `√35936 ≤ 18957/100`. -/

namespace Navier.Stokes3Analytic.KolmogorovGlobal

open Set Mild Local Gluing Energy EnergyIdentity Lattice TailBarrier ExactCentre LongWaveShear
open Bilinear hiding shear

/-- The Fourier coefficients of the Kolmogorov flow `(A sin y, 0, 0)` on the `2π` cube. -/
noncomputable def kolmogorov (A : ℝ) : Coeff := fun l => (A : ℂ) • shear l

theorem norm_kappa_sq (l : Mode) :
    ‖kappa primitiveLengths l‖ ^ 2 = (l 0 : ℝ) ^ 2 + (l 1 : ℝ) ^ 2 + (l 2 : ℝ) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp

theorem norm_kappa_shearMode (m : ℤ) : ‖kappa primitiveLengths (shearMode m)‖ = |(m : ℝ)| := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_kappa_sq, ← Real.sqrt_sq_eq_abs]
  simp [shearMode]

theorem shear_one : shear (shearMode 1) = (-(Complex.I / 2)) • EuclideanSpace.single 0 1 := by
  simp [shear]

theorem shear_neg_one : shear (shearMode (-1)) = (Complex.I / 2) • EuclideanSpace.single 0 1 := by
  have ne : shearMode (-1) ≠ shearMode 1 := by
    intro h
    have := congrFun h 1
    norm_num [shearMode] at this
  simp [shear, ne]

theorem kolmogorov_finiteSupport (A : ℝ) : FiniteSupport shearSupport (kolmogorov A) :=
  fun l hl => by simp [kolmogorov, shear_finiteSupport l hl]

theorem kolmogorov_meanZero (A : ℝ) : MeanZero (kolmogorov A) := by
  show kolmogorov A 0 = 0
  simp [kolmogorov, show shear 0 = 0 from shear_meanZero]

theorem kolmogorov_isReal (A : ℝ) : IsReal (kolmogorov A) := fun l i => by
  simp only [kolmogorov, PiLp.smul_apply, smul_eq_mul, shear_isReal l i, map_mul,
    Complex.conj_ofReal]

theorem kolmogorov_solenoidal (A : ℝ) : Solenoidal primitiveLengths (kolmogorov A) := fun l => by
  have e : ∑ i, ((kappa primitiveLengths l i : ℝ) : ℂ) * kolmogorov A l i =
      (A : ℂ) * ∑ i, ((kappa primitiveLengths l i : ℝ) : ℂ) * shear l i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [kolmogorov, PiLp.smul_apply, smul_eq_mul]
      ring
  rw [e, shear_solenoidal l, mul_zero]

theorem kolmogorov_supported (A : ℝ) : Supported ⊤ (kolmogorov A) :=
  fun l hl => absurd (AddSubgroup.mem_top l) hl

theorem kolmogorov_comp {A : ℝ} {k : Mode} {i : Fin 3} (hi : i ≠ 0) : kolmogorov A k i = 0 := by
  simp only [kolmogorov, shear, PiLp.smul_apply, smul_eq_mul]
  split_ifs <;> simp [hi]

/-- `B(z_A, z_A) = 0`: the shear `(A sin y, 0, 0)` does not advect itself. -/
theorem kolmogorov_self_advection (A : ℝ) :
    B primitiveLengths (kolmogorov A) (kolmogorov A) = 0 := by
  have hdot (l m : Mode) (hm : m ∈ shearSupport) :
      dot primitiveLengths m (kolmogorov A (l - m)) = 0 := by
    have hm₀ : m 0 = 0 := by
      simp [shearSupport] at hm
      rcases hm with rfl | rfl <;> rfl
    rw [dot, Fin.sum_univ_three, kolmogorov_comp (by decide : (1 : Fin 3) ≠ 0),
      kolmogorov_comp (by decide : (2 : Fin 3) ≠ 0), primitiveKappa_apply, hm₀]
    simp
  funext l
  rw [B, convolve_eq_sum (kolmogorov_finiteSupport A)]
  have hz : ∑ m ∈ shearSupport, term primitiveLengths (kolmogorov A) (kolmogorov A) l m = 0 :=
    Finset.sum_eq_zero fun m hm => by simp [term, hdot l m hm]
  rw [hz, Lattice.leray_zero]
  rfl

theorem norm_kolmogorov_one (A : ℝ) : ‖kolmogorov A (shearMode 1)‖ = |A| / 2 := by
  rw [kolmogorov, shear_one, norm_smul, norm_smul]
  simp [div_eq_mul_inv]

theorem norm_kolmogorov_neg_one (A : ℝ) : ‖kolmogorov A (shearMode (-1))‖ = |A| / 2 := by
  rw [kolmogorov, shear_neg_one, norm_smul, norm_smul]
  simp [div_eq_mul_inv]

theorem shearModes_ne : shearMode 1 ≠ shearMode (-1) := by
  intro h
  have := congrFun h 1
  norm_num [shearMode] at this

/-- A sum over modes of a function of `|kappa l|` and `|z_A l|` vanishing at `z = 0` is its two
shear terms. -/
theorem tsum_kolmogorov (A : ℝ) (f : ℝ → ℝ → ℝ) (zero : ∀ k, f k 0 = 0) :
    ∑' l, f ‖kappa primitiveLengths l‖ ‖kolmogorov A l‖ = 2 * f 1 (|A| / 2) := by
  rw [tsum_eq_sum (s := shearSupport) fun l hl => by
    rw [kolmogorov_finiteSupport A l hl, norm_zero, zero]]
  rw [shearSupport, Finset.sum_pair shearModes_ne, norm_kolmogorov_one, norm_kolmogorov_neg_one,
    norm_kappa_shearMode, norm_kappa_shearMode]
  norm_num
  ring

/-- `E(z_A) = A² / 2`. -/
theorem energy_kolmogorov (A : ℝ) : energy (kolmogorov A) = A ^ 2 / 2 := by
  have := tsum_kolmogorov A (fun _ z => z ^ 2) fun _ => by norm_num
  rw [energy, this, div_pow, sq_abs]
  ring

/-- `A_σ(z_A) = |A| e^σ`. -/
theorem normRho_kolmogorov (σ A : ℝ) :
    normRho σ primitiveLengths (kolmogorov A) = |A| * Real.exp σ := by
  have := tsum_kolmogorov A (fun k z => Real.exp (σ * k) * z) fun _ => by norm_num
  rw [normRho]
  simp only [weight]
  rw [this, mul_one]
  ring

/-- `H₀(z_A) = |A|`. -/
theorem H_zero_kolmogorov (A : ℝ) : H 0 primitiveLengths (kolmogorov A) = |A| := by
  have := tsum_kolmogorov A (fun k z => Real.exp (0 * k) * k * z) fun _ => by norm_num
  rw [H]
  simp only [weight]
  rw [this]
  norm_num
  ring

/-- The crude coercivity `Q_(z_A) ≥ (ν - |A|/2) E` on the full lattice, from the strain bound
`|strain| ≤ H₀/2 E` and `E ≤ D` for mean-zero fields. -/
theorem kolmogorov_coercive_crude {nu A : ℝ} (viscosity : 0 ≤ nu) :
    Coercive nu primitiveLengths ⊤ (kolmogorov A) (nu - |A| / 2) := by
  intro w hw
  obtain ⟨_, hreal, hmean, _, he, hd⟩ := hw
  have hh := primitive_energy_le_enstrophy hmean he hd
  have hs := strain_le (kolmogorov_finiteSupport A) (kolmogorov_solenoidal A) hreal he
  rw [H_zero_kolmogorov] at hs
  unfold energyForm
  nlinarith [(abs_le.mp hs).1, mul_le_mul_of_nonneg_left hh viscosity]

/-! ### A weighted coercivity bound -/

theorem neg_shearMode_one : shearMode (-1) = -shearMode 1 := by
  funext i
  fin_cases i <;> simp [shearMode]

theorem dot_shearMode (s : ℤ) (v : EuclideanSpace ℂ (Fin 3)) :
    dot primitiveLengths (shearMode s) v = (s : ℂ) * v 1 := by
  simp [dot, Fin.sum_univ_three, shearMode]

/-- On the axis `l_x = l_z = 0` a solenoidal mean-zero field has no `y` component. -/
theorem axis_y_zero {w : Coeff} (sw : Solenoidal primitiveLengths w) (mw : MeanZero w)
    {k : Mode} (h0 : k 0 = 0) (h2 : k 2 = 0) : w k 1 = 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [show w 0 = 0 from mw]
  · have h1 : k 1 ≠ 0 := fun h1 => hk (by funext i; fin_cases i <;> simp [h0, h1, h2])
    have := sw k
    rw [Fin.sum_univ_three] at this
    simp only [primitiveKappa_apply, h0, h2, Int.cast_zero, Complex.ofReal_zero, zero_mul,
      zero_add, add_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (by exact_mod_cast h1)

/-- The strain kernel of `z_A` at the two centre modes `m = ±e_y`:
`|Re ⟪w l, i (kappa m · w (l - m)) z_A m⟫| ≤ |A|/2 |w_x l| |w_y (l - m)|`. -/
theorem abs_pairTerm_le {A : ℝ} {w : Coeff} {m : Mode} (hm : m ∈ shearSupport) (l : Mode) :
    |pairTerm primitiveLengths (kolmogorov A) w w m l| ≤ |A| / 2 * (‖w l 0‖ * ‖w (l - m) 1‖) := by
  simp only [shearSupport, Finset.mem_insert, Finset.mem_singleton] at hm
  refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
  rcases hm with rfl | rfl
  · rw [term, kolmogorov, shear_one, dot_shearMode, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right, EuclideanSpace.inner_single_right]
    simp [div_eq_mul_inv]
    ring
  · rw [term, kolmogorov, shear_neg_one, dot_shearMode, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right, EuclideanSpace.inner_single_right]
    simp [div_eq_mul_inv]
    ring

/-- Weighted Young: `2 x y ≤ t x² + y²/t` for `t > 0`. -/
theorem two_mul_le_weighted (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    2 * (x * y) ≤ t * x ^ 2 + y ^ 2 / t := by
  have key : t * (t * x ^ 2 + y ^ 2 / t - 2 * (x * y)) = (t * x - y) ^ 2 := by
    field_simp
    ring
  have : 0 ≤ t * (t * x ^ 2 + y ^ 2 / t - 2 * (x * y)) := key ▸ sq_nonneg _
  nlinarith [(mul_nonneg_iff_of_pos_left ht).mp this]

/-- The axis `l_x = l_z = 0` of the strain chains. -/
def OnAxis (l : Mode) : Prop := l 0 = 0 ∧ l 2 = 0

instance (l : Mode) : Decidable (OnAxis l) := inferInstanceAs (Decidable (_ ∧ _))

/-- The factor of `|w_x l|²` in the Schur test for the pair `(l, l - m)`. -/
noncomputable def leftFactor (p : Mode → ℝ) (l m : Mode) : ℝ :=
  if OnAxis l then 0 else p (l - m) / p l

/-- The factor of `|w_y (l - m)|²` in the Schur test for the pair `(l, l - m)`. -/
noncomputable def rightFactor (p : Mode → ℝ) (l m : Mode) : ℝ :=
  if OnAxis l then 0 else p l / p (l - m)

theorem onAxis_sub {l m : Mode} (hm : m ∈ shearSupport) : OnAxis (l - m) ↔ OnAxis l := by
  simp only [shearSupport, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl <;> simp [OnAxis, shearMode]

/-- The weighted pair bound of the Schur test, for `p > 0`, a solenoidal mean-zero `w` and
`m = ±e_y`. Off the axis it is weighted Young with `t = p (l - m) / p l`; on the axis
`w_y (l - m) = 0`. -/
theorem pair_le {A : ℝ} {p : Mode → ℝ} (ppos : ∀ l, 0 < p l) {w : Coeff}
    (sw : Solenoidal primitiveLengths w) (mw : MeanZero w) {m : Mode} (hm : m ∈ shearSupport)
    (l : Mode) :
    |A| / 2 * (‖w l 0‖ * ‖w (l - m) 1‖) ≤ |A| / 4 *
      (leftFactor p l m * ‖w l 0‖ ^ 2 + rightFactor p l m * ‖w (l - m) 1‖ ^ 2) := by
  unfold leftFactor rightFactor
  split_ifs with axis
  · have hm' := hm
    simp only [shearSupport, Finset.mem_insert, Finset.mem_singleton] at hm'
    have h0 : (l - m) 0 = 0 := by rcases hm' with rfl | rfl <;> simp [shearMode, axis.1]
    have h2 : (l - m) 2 = 0 := by rcases hm' with rfl | rfl <;> simp [shearMode, axis.2]
    rw [axis_y_zero sw mw h0 h2]
    simp
  · have t0 : 0 < p (l - m) / p l := div_pos (ppos _) (ppos _)
    have young := two_mul_le_weighted ‖w l 0‖ ‖w (l - m) 1‖ t0
    rw [div_div_eq_mul_div, mul_div_assoc, mul_comm (‖w (l - m) 1‖ ^ 2)] at young
    nlinarith [abs_nonneg A]

theorem norm_comp_sq_le (v : EuclideanSpace ℂ (Fin 3)) (i : Fin 3) : ‖v i‖ ^ 2 ≤ ‖v‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le v i) 2

theorem norm_sq_three (v : EuclideanSpace ℂ (Fin 3)) :
    ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

theorem leftFactor_le {p : Mode → ℝ} {K : ℝ} (one : ∀ l, 1 ≤ p l) (bound : ∀ l, p l ≤ K)
    (l m : Mode) : 0 ≤ leftFactor p l m ∧ leftFactor p l m ≤ K := by
  have K0 : 0 ≤ K := zero_le_one.trans ((one l).trans (bound l))
  unfold leftFactor
  split_ifs
  · exact ⟨le_rfl, K0⟩
  · have hl : 0 < p l := zero_lt_one.trans_le (one l)
    refine ⟨div_nonneg (zero_le_one.trans (one _)) hl.le, (div_le_iff₀ hl).mpr ?_⟩
    nlinarith [bound (l - m), one l]

theorem rightFactor_le {p : Mode → ℝ} {K : ℝ} (one : ∀ l, 1 ≤ p l) (bound : ∀ l, p l ≤ K)
    (l m : Mode) : 0 ≤ rightFactor p l m ∧ rightFactor p l m ≤ K := by
  have K0 : 0 ≤ K := zero_le_one.trans ((one l).trans (bound l))
  unfold rightFactor
  split_ifs
  · exact ⟨le_rfl, K0⟩
  · have hl : 0 < p (l - m) := zero_lt_one.trans_le (one _)
    refine ⟨div_nonneg (zero_le_one.trans (one _)) hl.le, (div_le_iff₀ hl).mpr ?_⟩
    nlinarith [bound l, one (l - m)]

/-- One centre mode `m = ±e_y` of the strain of `z_A` against the Schur test with weight `p`,
`1 ≤ p ≤ K`, for a solenoidal mean-zero `w` of finite energy:
`∑_l pairTerm m l ≥ -|A|/4 (∑_l a_l |w_x l|² + ∑_k b_(k + m) |w_y k|²)` with the factors
`a = leftFactor p · m`, `b = rightFactor p · m`, both series summable. -/
theorem tsum_pairTerm_ge {A K : ℝ} {p : Mode → ℝ} (one : ∀ l, 1 ≤ p l) (bound : ∀ l, p l ≤ K)
    {w : Coeff} (sw : Solenoidal primitiveLengths w) (mw : MeanZero w) (hw : InE w)
    {m : Mode} (hm : m ∈ shearSupport) :
    Summable (fun l => leftFactor p l m * ‖w l 0‖ ^ 2) ∧
      Summable (fun k => rightFactor p (k + m) m * ‖w k 1‖ ^ 2) ∧
      -(|A| / 4 * (∑' l, leftFactor p l m * ‖w l 0‖ ^ 2 +
        ∑' k, rightFactor p (k + m) m * ‖w k 1‖ ^ 2)) ≤
        ∑' l, pairTerm primitiveLengths (kolmogorov A) w w m l := by
  have ppos : ∀ l, 0 < p l := fun l => zero_lt_one.trans_le (one l)
  have sL : Summable (fun l => leftFactor p l m * ‖w l 0‖ ^ 2) :=
    (hw.mul_left K).of_nonneg_of_le
      (fun l => mul_nonneg (leftFactor_le one bound l m).1 (sq_nonneg _)) fun l =>
      mul_le_mul (leftFactor_le one bound l m).2 (norm_comp_sq_le _ _) (sq_nonneg _)
        ((leftFactor_le one bound l m).1.trans (leftFactor_le one bound l m).2)
  have sR : Summable (fun k => rightFactor p (k + m) m * ‖w k 1‖ ^ 2) :=
    (hw.mul_left K).of_nonneg_of_le
      (fun k => mul_nonneg (rightFactor_le one bound (k + m) m).1 (sq_nonneg _)) fun k =>
      mul_le_mul (rightFactor_le one bound (k + m) m).2 (norm_comp_sq_le _ _) (sq_nonneg _)
        ((rightFactor_le one bound (k + m) m).1.trans (rightFactor_le one bound (k + m) m).2)
  set G : Mode → ℝ := fun k => rightFactor p (k + m) m * ‖w k 1‖ ^ 2 with G_def
  have shift : ∀ l, G (Equiv.subRight m l) = rightFactor p l m * ‖w (l - m) 1‖ ^ 2 := fun l => by
    simp only [G_def, Equiv.subRight_apply, sub_add_cancel]
  have sR' : Summable (fun l => rightFactor p l m * ‖w (l - m) 1‖ ^ 2) := by
    have := (Equiv.subRight m).summable_iff.mpr sR
    simpa only [Function.comp_def, shift] using this
  have tR : ∑' l, rightFactor p l m * ‖w (l - m) 1‖ ^ 2 = ∑' k, G k := by
    rw [← (Equiv.subRight m).tsum_eq G]
    exact tsum_congr fun l => (shift l).symm
  refine ⟨sL, sR, ?_⟩
  have pointwise : ∀ l, -(|A| / 4 * (leftFactor p l m * ‖w l 0‖ ^ 2 +
      rightFactor p l m * ‖w (l - m) 1‖ ^ 2)) ≤
        pairTerm primitiveLengths (kolmogorov A) w w m l := fun l => by
    have h1 := abs_pairTerm_le (A := A) (w := w) hm l
    have h2 := pair_le (A := A) ppos sw mw hm l
    have h3 := neg_abs_le (pairTerm primitiveLengths (kolmogorov A) w w m l)
    nlinarith
  have total := Summable.tsum_le_tsum pointwise ((sL.add sR').mul_left (|A| / 4)).neg
    (summable_pairTerm primitiveLengths (kolmogorov A) hw hw m)
  rw [tsum_neg, tsum_mul_left, Summable.tsum_add sL sR', tR] at total
  exact total

theorem onAxis_add_shearMode (l : Mode) (s : ℤ) : OnAxis (l + shearMode s) ↔ OnAxis l := by
  simp [OnAxis, shearMode]

/-- The Schur test for the strain of `z_A` on the full lattice of the `2π` cube. For a weight
`p` with `1 ≤ p ≤ K`, coercivity at level `α` follows from `α ≤ ν |kappa l|²` at every
`l ≠ 0` and `α + |A|/4 (p (l - e_y) + p (l + e_y)) / p l ≤ ν |kappa l|²` off the axis
`l_x = l_z = 0`. The strain pairs `w_x l` with `w_y (l ∓ e_y)` only (`abs_pairTerm_le`); on the
axis the partner `w_y` vanishes (`axis_y_zero`), off it weighted Young splits the pair. -/
theorem kolmogorov_coercive_weight {nu A α K : ℝ} (p : Mode → ℝ) (one : ∀ l, 1 ≤ p l)
    (bound : ∀ l, p l ≤ K)
    (diagonal : ∀ l, l ≠ 0 → α ≤ nu * ‖kappa primitiveLengths l‖ ^ 2)
    (offAxis : ∀ l, ¬OnAxis l →
      α + |A| / 4 * ((p (l - shearMode 1) + p (l + shearMode 1)) / p l) ≤
        nu * ‖kappa primitiveLengths l‖ ^ 2) :
    Coercive nu primitiveLengths ⊤ (kolmogorov A) α := by
  intro w hw
  obtain ⟨-, -, hmean, hsol, he, hd⟩ := hw
  obtain ⟨s1, s2, b1⟩ := tsum_pairTerm_ge (A := A) one bound hsol hmean he
    (m := shearMode 1) (by simp [shearSupport])
  obtain ⟨s3, s4, b2⟩ := tsum_pairTerm_ge (A := A) one bound hsol hmean he
    (m := shearMode (-1)) (by simp [shearSupport])
  have split : strain primitiveLengths (kolmogorov A) w =
      ∑' l, pairTerm primitiveLengths (kolmogorov A) w w (shearMode 1) l +
        ∑' l, pairTerm primitiveLengths (kolmogorov A) w w (shearMode (-1)) l := by
    rw [strain, strainPair_eq_sum (kolmogorov_finiteSupport A) he he, shearSupport,
      Finset.sum_pair shearModes_ne]
  have sum := (((hd.hasSum.mul_left nu).sub (he.hasSum.mul_left α)).sub
    ((((s1.hasSum.add s2.hasSum).add s3.hasSum).add s4.hasSum).mul_left (|A| / 4)))
  have ppos : ∀ l, 0 < p l := fun l => zero_lt_one.trans_le (one l)
  have nonneg := sum.nonneg fun l => by
    have three := norm_sq_three (w l)
    have x0 := sq_nonneg ‖w l 0‖
    have y0 := sq_nonneg ‖w l 1‖
    have z0 := sq_nonneg ‖w l 2‖
    by_cases axis : OnAxis l
    · have a1 : ¬¬OnAxis (l + shearMode 1) := not_not.mpr ((onAxis_add_shearMode l 1).mpr axis)
      have a2 : ¬¬OnAxis (l + shearMode (-1)) :=
        not_not.mpr ((onAxis_add_shearMode l (-1)).mpr axis)
      simp only [leftFactor, rightFactor, if_pos axis, if_pos (not_not.mp a1),
        if_pos (not_not.mp a2), zero_mul, add_zero, mul_zero, sub_zero]
      by_cases zero : l = 0
      · subst zero
        simp [show w 0 = 0 from hmean]
      · have := diagonal l zero
        nlinarith [sq_nonneg ‖w l‖]
    · have a1 : ¬OnAxis (l + shearMode 1) := fun h => axis ((onAxis_add_shearMode l 1).mp h)
      have a2 : ¬OnAxis (l + shearMode (-1)) :=
        fun h => axis ((onAxis_add_shearMode l (-1)).mp h)
      have e1 : l + shearMode 1 - shearMode 1 = l := add_sub_cancel_right l _
      have e2 : l + shearMode (-1) - shearMode (-1) = l := add_sub_cancel_right l _
      have e3 : l - shearMode (-1) = l + shearMode 1 := by rw [neg_shearMode_one, sub_neg_eq_add]
      have e4 : l + shearMode (-1) = l - shearMode 1 := by
        rw [neg_shearMode_one, ← sub_eq_add_neg]
      simp only [leftFactor, rightFactor, if_neg axis, if_neg a1, if_neg a2, e1, e2, e3]
      rw [e4]
      set c := (p (l - shearMode 1) + p (l + shearMode 1)) / p l with c_def
      have c0 : 0 ≤ c := div_nonneg (add_nonneg (ppos _).le (ppos _).le) (ppos l).le
      have split : p (l - shearMode 1) / p l * ‖w l 0‖ ^ 2 +
          p (l + shearMode 1) / p l * ‖w l 1‖ ^ 2 + p (l + shearMode 1) / p l * ‖w l 0‖ ^ 2 +
          p (l - shearMode 1) / p l * ‖w l 1‖ ^ 2 = c * (‖w l 0‖ ^ 2 + ‖w l 1‖ ^ 2) := by
        rw [c_def]
        ring
      rw [split]
      have off := offAxis l axis
      have A0 := abs_nonneg A
      nlinarith [mul_le_mul_of_nonneg_right off (sq_nonneg ‖w l‖), mul_nonneg A0 c0,
        mul_nonneg (mul_nonneg A0 c0) z0]
  rw [energyForm, split, enstrophy, energy]
  linarith

/-- The Schur weight along one chain `l_x² + l_z² = q`, at `l_y = b`: `8` at `b = 0` and `17/4`
at `b = ±1` on the chains `q = 1`, and `1` elsewhere. -/
noncomputable def chainWeight (q b : ℤ) : ℝ :=
  if q = 1 then (if b = 0 then 8 else if b ^ 2 = 1 then 17 / 4 else 1) else 1

/-- The Schur weight of `z_A` on the modes. -/
noncomputable def kolmogorovWeight (l : Mode) : ℝ := chainWeight (l 0 ^ 2 + l 2 ^ 2) (l 1)

theorem chainWeight_mem (q b : ℤ) : 1 ≤ chainWeight q b ∧ chainWeight q b ≤ 8 := by
  unfold chainWeight
  split_ifs <;> norm_num

/-- The off-axis condition of the Schur test along one chain `q ≥ 1`, at level `ν - 17|A|/64`,
for `ν ≥ 0` and `17 |A| ≤ 64 ν`. -/
theorem chain_bound {nu A : ℝ} (viscosity : 0 ≤ nu) (amplitude : 17 * |A| ≤ 64 * nu)
    {q : ℤ} (b : ℤ) (hq : 1 ≤ q) :
    nu - 17 * |A| / 64 +
        |A| / 4 * ((chainWeight q (b - 1) + chainWeight q (b + 1)) / chainWeight q b) ≤
      nu * ((q : ℝ) + (b : ℝ) ^ 2) := by
  have A0 := abs_nonneg A
  by_cases hq1 : q = 1
  · subst hq1
    have cases : (b = 0 ∨ b = 1 ∨ b = -1 ∨ b = 2 ∨ b = -2) ∨ (3 ≤ b ∨ b ≤ -3) := by omega
    rcases cases with (rfl | rfl | rfl | rfl | rfl) | far
    · norm_num [chainWeight]
      linarith
    · norm_num [chainWeight]
      linarith
    · norm_num [chainWeight]
      linarith
    · norm_num [chainWeight]
      linarith
    · norm_num [chainWeight]
      linarith
    · have n0 : b ≠ 0 := by omega
      have n1 : b - 1 ≠ 0 := by omega
      have n2 : b + 1 ≠ 0 := by omega
      have s0 : b ^ 2 ≠ 1 := by intro h; rcases far with h' | h' <;> nlinarith
      have s1 : (b - 1) ^ 2 ≠ 1 := by intro h; rcases far with h' | h' <;> nlinarith
      have s2 : (b + 1) ^ 2 ≠ 1 := by intro h; rcases far with h' | h' <;> nlinarith
      have big : (9 : ℝ) ≤ (b : ℝ) ^ 2 := by
        rcases far with h' | h'
        · have : (3 : ℝ) ≤ b := by exact_mod_cast h'
          nlinarith
        · have : (b : ℝ) ≤ -3 := by exact_mod_cast h'
          nlinarith
      simp only [chainWeight, if_true, if_neg n0, if_neg n1, if_neg n2, if_neg s0, if_neg s1,
        if_neg s2]
      push_cast
      nlinarith
  · have q2 : (2 : ℝ) ≤ q := by exact_mod_cast (show (2 : ℤ) ≤ q by omega)
    simp only [chainWeight, if_neg hq1]
    nlinarith [sq_nonneg (b : ℝ)]

theorem one_le_sq_int {x : ℤ} (h : x ≠ 0) : (1 : ℝ) ≤ (x : ℝ) ^ 2 := by
  exact_mod_cast (one_le_sq_iff_one_le_abs x).mpr (Int.one_le_abs h)

theorem one_le_normSq {l : Mode} (hl : l ≠ 0) : 1 ≤ ‖kappa primitiveLengths l‖ ^ 2 := by
  rw [norm_kappa_sq]
  have h : l 0 ≠ 0 ∨ l 1 ≠ 0 ∨ l 2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hl (by funext i; fin_cases i <;> simp [h.1, h.2.1, h.2.2])
  have s0 := sq_nonneg (l 0 : ℝ)
  have s1 := sq_nonneg (l 1 : ℝ)
  have s2 := sq_nonneg (l 2 : ℝ)
  rcases h with h | h | h <;> linarith [one_le_sq_int h]

theorem one_le_offAxis {l : Mode} (hl : ¬OnAxis l) : 1 ≤ l 0 ^ 2 + l 2 ^ 2 := by
  have s0 := sq_nonneg (l 0)
  have s2 := sq_nonneg (l 2)
  rcases not_and_or.mp hl with h | h
  · linarith [(one_le_sq_iff_one_le_abs (l 0)).mpr (Int.one_le_abs h)]
  · linarith [(one_le_sq_iff_one_le_abs (l 2)).mpr (Int.one_le_abs h)]

/-- An improved sufficient coercivity bound for the Kolmogorov flow on the full lattice of the
`2π` cube: `Q_(z_A) ≥ (ν - 17|A|/64) E` for `ν ≥ 0` and `17 |A| ≤ 64 ν`, by the Schur test with
the weight `kolmogorovWeight`. For `ν > 0` the level is positive when `|A| / ν < 64/17 ≈ 3.76`,
where the crude bound `kolmogorov_coercive_crude` needs `|A| / ν < 2`. The constant `17/64` is
not optimal. -/
theorem kolmogorov_coercive {nu A : ℝ} (viscosity : 0 ≤ nu) (amplitude : 17 * |A| ≤ 64 * nu) :
    Coercive nu primitiveLengths ⊤ (kolmogorov A) (nu - 17 * |A| / 64) := by
  refine kolmogorov_coercive_weight (K := 8) kolmogorovWeight
    (fun l => (chainWeight_mem _ _).1) (fun l => (chainWeight_mem _ _).2) (fun l hl => ?_)
    fun l hl => ?_
  · have := one_le_normSq hl
    nlinarith [abs_nonneg A]
  · have e1 : kolmogorovWeight (l - shearMode 1) = chainWeight (l 0 ^ 2 + l 2 ^ 2) (l 1 - 1) := by
      simp [kolmogorovWeight, shearMode]
    have e2 : kolmogorovWeight (l + shearMode 1) = chainWeight (l 0 ^ 2 + l 2 ^ 2) (l 1 + 1) := by
      simp [kolmogorovWeight, shearMode]
    rw [e1, e2, norm_kappa_sq]
    have := chain_bound viscosity amplitude (l 1) (one_le_offAxis hl)
    push_cast at this
    unfold kolmogorovWeight
    linarith

/-! ### Global convergence to the Kolmogorov flow -/

/-- The steady forcing of `z_A`: `viscous ν z_A = z_(ν A)`, the field `(ν A sin y, 0, 0)`. -/
theorem viscous_kolmogorov (nu A : ℝ) :
    viscous nu primitiveLengths (kolmogorov A) = kolmogorov (nu * A) := by
  funext l
  by_cases hl : l ∈ shearSupport
  · have one : ‖kappa primitiveLengths l‖ = 1 := by
      simp only [shearSupport, Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl <;> simp [norm_kappa_shearMode]
    simp only [viscous, kolmogorov, one, smul_smul]
    push_cast
    ring_nf
  · simp [viscous, kolmogorov_finiteSupport _ l hl]

/-- Global convergence to the Kolmogorov flow `z_A = (A sin y, 0, 0)` on the full lattice of the
`2π` cube, with the forcing `viscous ν z_A = ν z_A` that makes it steady. Let `ν > 0`,
`17 |A| < 64 ν`, `σ > 0`, an integer cutoff `N ≥ 1`, `δ > 0`, `R > 0`, `d`, and the gate
`√((2N + 1)³ - 1) e^(σ N) δ + d + 5/(4 ν N) (2 |A| e^σ R + R²) < R`. Then every real mean-zero
solenoidal datum `u0` in `X_σ` with `√E(u0 - z_A) ≤ δ` and `A_σ(Q_N (u0 - z_A)) ≤ d` has one mild
path that solves on every `[0, T]` in the ball of radius `|A| e^σ + R`; for all `t ≥ 0` it keeps
`√E(u t - z_A) ≤ δ`, `A_σ(Q_N (u t - z_A)) < R - √((2N + 1)³ - 1) e^(σ N) δ` and
`A_σ(u t) ≤ |A| e^σ + R`, and it converges,
`√E(u t - z_A) ≤ e^(-(ν - 17|A|/64) t) √E(u0 - z_A)`; it is unique on every `[0, T]` among
continuous solenoidal mild paths in `X_σ`. -/
theorem kolmogorov_global {nu A σ δ R d : ℝ} {N : ℕ} {u0 : Coeff} (viscosity : 0 < nu)
    (amplitude : 17 * |A| < 64 * nu) (radius : 0 < σ) (cutoff : 0 < N) (positive : 0 < δ)
    (R0 : 0 < R)
    (gate : Real.sqrt ((2 * N + 1) ^ 3 - 1) * Real.exp (σ * N) * δ + d +
      5 / (4 * nu * N) * (2 * (|A| * Real.exp σ) * R + R ^ 2) < R)
    (finite : InX σ primitiveLengths u0) (real : IsReal u0) (mean : MeanZero u0)
    (solenoidal : Solenoidal primitiveLengths u0)
    (entrance : Real.sqrt (energy (u0 - kolmogorov A)) ≤ δ)
    (initialTail :
      normRho σ primitiveLengths (highPart primitiveLengths N (u0 - kolmogorov A)) ≤ d) :
    ∃ u : ℝ → Coeff,
      (∀ T, 0 ≤ T → Solves nu σ primitiveLengths (|A| * Real.exp σ + R) u0
        (fun _ => viscous nu primitiveLengths (kolmogorov A)) T u) ∧
      (∀ t, 0 ≤ t → Real.sqrt (energy (u t - kolmogorov A)) ≤ δ ∧
        normRho σ primitiveLengths (highPart primitiveLengths N (u t - kolmogorov A)) <
          R - Real.sqrt ((2 * N + 1) ^ 3 - 1) * Real.exp (σ * N) * δ ∧
        normRho σ primitiveLengths (u t) ≤ |A| * Real.exp σ + R) ∧
      (∀ t, 0 ≤ t → Real.sqrt (energy (u t - kolmogorov A)) ≤
        Real.exp (-((nu - 17 * |A| / 64) * t)) * Real.sqrt (energy (u0 - kolmogorov A))) ∧
      ∀ T, 0 ≤ T → ∀ v, PathIn σ primitiveLengths T v →
        (∀ s ∈ Icc 0 T, Solenoidal primitiveLengths (v s)) →
        (∀ t ∈ Icc 0 T, v t = mild nu primitiveLengths u0
          (fun _ => viscous nu primitiveLengths (kolmogorov A)) v t) →
          ∀ t ∈ Icc 0 T, v t = u t := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast cutoff
  have conversion : lowConst σ primitiveLengths ⊤ N * δ ≤
      Real.sqrt ((2 * N + 1) ^ 3 - 1) * Real.exp (σ * N) * δ :=
    mul_le_mul_of_nonneg_right
      (lowConst_le_cube N radius.le (fun _ => rfl) (by linarith)) positive.le
  exact exact_centre_global_of_B viscosity radius N0 finite real mean solenoidal
    (fun l hl => absurd (AddSubgroup.mem_top l) hl) (kolmogorov_supported A)
    (kolmogorov_finiteSupport A) (kolmogorov_solenoidal A) (kolmogorov_isReal A)
    (kolmogorov_meanZero A) (kolmogorov_self_advection A)
    (kolmogorov_coercive viscosity.le amplitude.le) (by linarith) (normRho_kolmogorov σ A).le
    positive conversion initialTail R0 gate entrance

/-- The Kolmogorov flow `(sin y, 0, 0)` at `ν = 3/5`, `σ = 1/50`, `N = 16`: every real mean-zero
solenoidal datum `u0` in `X_(1/50)` with `√E(u0 - z_1) ≤ 39/10000` (about `0.55 %` of
`√E(z_1) = 1/√2`) and `A_(1/50)(Q_16 (u0 - z_1)) ≤ 1/100` has one mild path, for the forcing
`viscous (3/5) z_1 = (3/5) z_1`, that solves on every `[0, T]` in the ball of radius `77/20` of
`X_(1/50)`, stays within `√E(u t - z_1) ≤ 39/10000` and converges,
`√E(u t - z_1) ≤ e^(-107 t/320) √E(u0 - z_1)` for all `t ≥ 0`; it is unique on every `[0, T]`
among continuous solenoidal mild paths in `X_(1/50)`. -/
theorem kolmogorov_instance {u0 : Coeff} (finite : InX (1 / 50) primitiveLengths u0)
    (real : IsReal u0) (mean : MeanZero u0) (solenoidal : Solenoidal primitiveLengths u0)
    (entrance : Real.sqrt (energy (u0 - kolmogorov 1)) ≤ 39 / 10000)
    (initialTail :
      normRho (1 / 50) primitiveLengths (highPart primitiveLengths 16 (u0 - kolmogorov 1)) ≤
        1 / 100) :
    ∃ u : ℝ → Coeff,
      (∀ T, 0 ≤ T → Solves (3 / 5) (1 / 50) primitiveLengths (77 / 20) u0
        (fun _ => viscous (3 / 5) primitiveLengths (kolmogorov 1)) T u) ∧
      (∀ t, 0 ≤ t → Real.sqrt (energy (u t - kolmogorov 1)) ≤ 39 / 10000) ∧
      (∀ t, 0 ≤ t → Real.sqrt (energy (u t - kolmogorov 1)) ≤
        Real.exp (-(107 / 320 * t)) * Real.sqrt (energy (u0 - kolmogorov 1))) ∧
      ∀ T, 0 ≤ T → ∀ v, PathIn (1 / 50) primitiveLengths T v →
        (∀ s ∈ Icc 0 T, Solenoidal primitiveLengths (v s)) →
        (∀ t ∈ Icc 0 T, v t = mild (3 / 5) primitiveLengths u0
          (fun _ => viscous (3 / 5) primitiveLengths (kolmogorov 1)) v t) →
          ∀ t ∈ Icc 0 T, v t = u t := by
  have e1 : Real.exp (1 / 50) ≤ 50 / 49 := by
    have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 50) (by norm_num) (by norm_num)
    norm_num at this ⊢
    exact this
  have e16 : Real.exp (1 / 50 * ((16 : ℕ) : ℝ)) ≤ (50 / 49) ^ 16 := by
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le e1 16
  have root : Real.sqrt ((2 * ((16 : ℕ) : ℝ) + 1) ^ 3 - 1) ≤ 18957 / 100 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have low : Real.sqrt ((2 * ((16 : ℕ) : ℝ) + 1) ^ 3 - 1) * Real.exp (1 / 50 * ((16 : ℕ) : ℝ)) *
      (39 / 10000) ≤ 18957 / 100 * (50 / 49) ^ 16 * (39 / 10000) := by
    gcongr
  have gate : Real.sqrt ((2 * ((16 : ℕ) : ℝ) + 1) ^ 3 - 1) * Real.exp (1 / 50 * ((16 : ℕ) : ℝ)) *
      (39 / 10000) + 1 / 100 + 5 / (4 * (3 / 5) * ((16 : ℕ) : ℝ)) *
        (2 * (|(1 : ℝ)| * Real.exp (1 / 50)) * (141 / 50) + (141 / 50) ^ 2) < 141 / 50 := by
    have high : 5 / (4 * (3 / 5) * ((16 : ℕ) : ℝ)) *
        (2 * (|(1 : ℝ)| * Real.exp (1 / 50)) * (141 / 50) + (141 / 50) ^ 2) ≤
          5 / (4 * (3 / 5) * 16) * (2 * (50 / 49) * (141 / 50) + (141 / 50) ^ 2) := by
      rw [abs_one, one_mul]
      push_cast
      gcongr
    have : 18957 / 100 * (50 / 49 : ℝ) ^ 16 * (39 / 10000) + 1 / 100 +
        5 / (4 * (3 / 5) * 16) * (2 * (50 / 49) * (141 / 50) + (141 / 50) ^ 2) < 141 / 50 := by
      norm_num
    linarith
  obtain ⟨u, solves, bounds, decay, unique⟩ := kolmogorov_global (N := 16) (A := 1) (R := 141 / 50)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) gate
    finite real mean solenoidal entrance (by exact_mod_cast initialTail)
  have ball : |(1 : ℝ)| * Real.exp (1 / 50) + 141 / 50 ≤ 77 / 20 := by
    rw [abs_one, one_mul]
    linarith
  have rate : ((3 : ℝ) / 5 - 17 * |(1 : ℝ)| / 64) = 107 / 320 := by norm_num
  refine ⟨u, fun T hT => ?_, fun t ht => (bounds t ht).1, fun t ht => ?_, unique⟩
  · obtain ⟨path, facts⟩ := solves T hT
    exact ⟨path, fun t ht => ⟨(facts t ht).1, (facts t ht).2.1, (facts t ht).2.2.1,
      (facts t ht).2.2.2.1.trans ball, (facts t ht).2.2.2.2⟩⟩
  · simpa only [rate] using decay t ht

end Navier.Stokes3Analytic.KolmogorovGlobal

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.kolmogorov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.kolmogorov

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.norm_kappa_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.norm_kappa_sq

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.norm_kappa_shearMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.norm_kappa_shearMode

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.shear_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.shear_one

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.shear_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.shear_neg_one

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.kolmogorov_finiteSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.kolmogorov_finiteSupport

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.kolmogorov_meanZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.kolmogorov_meanZero

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.kolmogorov_isReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.kolmogorov_isReal

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.kolmogorov_solenoidal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.kolmogorov_solenoidal

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.kolmogorov_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.kolmogorov_supported

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.kolmogorov_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.kolmogorov_comp

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.kolmogorov_self_advection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.kolmogorov_self_advection

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.norm_kolmogorov_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.norm_kolmogorov_one

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.norm_kolmogorov_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.norm_kolmogorov_neg_one

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.shearModes_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.shearModes_ne

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.tsum_kolmogorov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.tsum_kolmogorov

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.energy_kolmogorov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.energy_kolmogorov

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.normRho_kolmogorov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.normRho_kolmogorov

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.H_zero_kolmogorov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.H_zero_kolmogorov

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.kolmogorov_coercive_crude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.kolmogorov_coercive_crude

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.neg_shearMode_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.neg_shearMode_one

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.dot_shearMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.dot_shearMode

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.axis_y_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.axis_y_zero

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.abs_pairTerm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.abs_pairTerm_le

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.two_mul_le_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.two_mul_le_weighted

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.OnAxis' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.OnAxis

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.leftFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.leftFactor

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.rightFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.rightFactor

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.onAxis_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.onAxis_sub

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.pair_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.pair_le

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.norm_comp_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.norm_comp_sq_le

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.norm_sq_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.norm_sq_three

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.leftFactor_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.leftFactor_le

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.rightFactor_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.rightFactor_le

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.tsum_pairTerm_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.tsum_pairTerm_ge

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.onAxis_add_shearMode' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.onAxis_add_shearMode

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.kolmogorov_coercive_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.kolmogorov_coercive_weight

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.chainWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.chainWeight

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.kolmogorovWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.kolmogorovWeight

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.chainWeight_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.chainWeight_mem

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.chain_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.chain_bound

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.one_le_sq_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.one_le_sq_int

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.one_le_normSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.one_le_normSq

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.one_le_offAxis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.one_le_offAxis

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.kolmogorov_coercive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.kolmogorov_coercive

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.viscous_kolmogorov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.viscous_kolmogorov

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.kolmogorov_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.kolmogorov_global

/-- info: 'Navier.Stokes3Analytic.KolmogorovGlobal.kolmogorov_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.KolmogorovGlobal.kolmogorov_instance
