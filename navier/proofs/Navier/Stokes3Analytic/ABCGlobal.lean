import Navier.Stokes3Analytic.Beltrami
import Navier.Stokes3Analytic.ExactCentre
import Navier.Stokes3Analytic.LongWaveShear.Primitive

/-! Global convergence to the ABC flow on the full lattice of the `2π` cube.

`abc a` is `z_a = a (sin z + cos y, sin x + cos z, sin y + cos x)`, the ABC flow with
`A = B = C = a`, on the six modes `±e_x`, `±e_y`, `±e_z` (`abcSupport`). It is finite, real,
mean-zero, solenoidal and supported on `⊤`, and a Beltrami field, `curl z_a = z_a` (`abc_curl`),
so `B(z_a, z_a) = 0` by `Beltrami.B_eq_zero_of_curl`. Its norms are `E(z_a) = 3 a²`,
`A_σ(z_a) = 3 √2 |a| e^σ` and `H₀(z_a) = 3 √2 |a|`, and since `-Δ z_a = z_a` its steady forcing
`viscous ν z_a` is `ν z_a = z_(ν a)`.

The strain bound `|strain| ≤ H₀/2 E` and `E ≤ D` give `Q ≥ (ν - 3 √2 |a| / 2) E` for `ν ≥ 0`
(`abc_coercive`); for `ν > 0` the level is positive when `|a| / ν < √2/3 ≈ 0.47`.
`abc_global` is `ExactCentre.exact_centre_global_of_B` at `z_a` on `Λ = ⊤` with the box bound of
`C_N`; `abc_instance` closes its gate by `norm_num` at `ν = 3`, `a = 1`, `σ = 1/50`, `N = 14`,
`δ = 21/1000`, `d = 1/10`, `R = 25/2`, from `e^(1/50) ≤ 50/49`, `√24388 ≤ 15618/100` and
`√2 ≤ 141422/100000`. -/

namespace Navier.Stokes3Analytic.ABCGlobal

open Set Mild Local Gluing Energy EnergyIdentity Lattice TailBarrier ExactCentre LongWaveShear
  Beltrami
open Bilinear hiding shear

/-- The unit mode `e_x`. -/
def ex : Mode := ![1, 0, 0]

/-- The unit mode `e_y`. -/
def ey : Mode := ![0, 1, 0]

/-- The unit mode `e_z`. -/
def ez : Mode := ![0, 0, 1]

/-- A complex vector by its components. -/
noncomputable def vec (a b c : ℂ) : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![a, b, c]

/-- The Fourier coefficients of the ABC flow `(sin z + cos y, sin x + cos z, sin y + cos x)`
(`A = B = C = 1`) on the `2π` cube. -/
noncomputable def abcOne (l : Mode) : EuclideanSpace ℂ (Fin 3) :=
  if l = ex then vec 0 (-(Complex.I / 2)) (1 / 2) else
  if l = -ex then vec 0 (Complex.I / 2) (1 / 2) else
  if l = ey then vec (1 / 2) 0 (-(Complex.I / 2)) else
  if l = -ey then vec (1 / 2) 0 (Complex.I / 2) else
  if l = ez then vec (-(Complex.I / 2)) (1 / 2) 0 else
  if l = -ez then vec (Complex.I / 2) (1 / 2) 0 else 0

/-- `a` times the ABC flow, `a (sin z + cos y, sin x + cos z, sin y + cos x)`. -/
noncomputable def abc (a : ℝ) : Coeff := fun l => (a : ℂ) • abcOne l

/-- The six modes `±e_x`, `±e_y`, `±e_z` of the ABC flow. -/
def abcSupport : Finset Mode := {ex, -ex, ey, -ey, ez, -ez}

theorem abcOne_ex : abcOne ex = vec 0 (-(Complex.I / 2)) (1 / 2) := by simp [abcOne]

theorem abcOne_neg_ex : abcOne (-ex) = vec 0 (Complex.I / 2) (1 / 2) := by
  simp [abcOne, show -ex ≠ ex by decide]

theorem abcOne_ey : abcOne ey = vec (1 / 2) 0 (-(Complex.I / 2)) := by
  simp [abcOne, show ey ≠ ex by decide, show ey ≠ -ex by decide]

theorem abcOne_neg_ey : abcOne (-ey) = vec (1 / 2) 0 (Complex.I / 2) := by
  simp [abcOne, show -ey ≠ ex by decide, show -ey ≠ -ex by decide, show -ey ≠ ey by decide]

theorem abcOne_ez : abcOne ez = vec (-(Complex.I / 2)) (1 / 2) 0 := by
  simp [abcOne, show ez ≠ ex by decide, show ez ≠ -ex by decide, show ez ≠ ey by decide,
    show ez ≠ -ey by decide]

theorem abcOne_neg_ez : abcOne (-ez) = vec (Complex.I / 2) (1 / 2) 0 := by
  simp [abcOne, show -ez ≠ ex by decide, show -ez ≠ -ex by decide, show -ez ≠ ey by decide,
    show -ez ≠ -ey by decide, show -ez ≠ ez by decide]

theorem abcOne_of_not_mem {l : Mode} (hl : l ∉ abcSupport) : abcOne l = 0 := by
  simp only [abcSupport, Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  simp [abcOne, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2]

theorem mem_abcSupport {l : Mode} (hl : l ∈ abcSupport) :
    l = ex ∨ l = -ex ∨ l = ey ∨ l = -ey ∨ l = ez ∨ l = -ez := by
  simpa [abcSupport] using hl

theorem neg_not_mem {l : Mode} (hl : l ∉ abcSupport) : -l ∉ abcSupport := fun h => hl (by
  rcases mem_abcSupport h with h | h | h | h | h | h <;>
    · rw [neg_eq_iff_eq_neg] at h
      subst h
      decide)

theorem abc_finiteSupport (a : ℝ) : FiniteSupport abcSupport (abc a) := fun l hl => by
  simp [abc, abcOne_of_not_mem hl]

theorem abc_meanZero (a : ℝ) : MeanZero (abc a) := by
  show abc a 0 = 0
  rw [abc, abcOne_of_not_mem (by decide), smul_zero]

theorem abc_isReal (a : ℝ) : IsReal (abc a) := fun l i => by
  have htwo : starRingEnd ℂ (2 : ℂ) = 2 := by
    change starRingEnd ℂ ((2 : ℕ) : ℂ) = _
    rw [map_natCast]
    norm_num
  by_cases hl : l ∈ abcSupport
  · rcases mem_abcSupport hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
      fin_cases i <;>
      simp [abc, abcOne_ex, abcOne_neg_ex, abcOne_ey, abcOne_neg_ey, abcOne_ez, abcOne_neg_ez, vec,
        htwo, neg_div]
  · simp [abc, abcOne_of_not_mem hl, abcOne_of_not_mem (neg_not_mem hl)]

theorem abc_solenoidal (a : ℝ) : Solenoidal primitiveLengths (abc a) := fun l => by
  by_cases hl : l ∈ abcSupport
  · rcases mem_abcSupport hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [abc, abcOne_ex, abcOne_neg_ex, abcOne_ey, abcOne_neg_ey, abcOne_ez,
        abcOne_neg_ez] <;>
      simp [vec, Fin.sum_univ_three, ex, ey, ez]
  · simp [abc, abcOne_of_not_mem hl]

/-- The ABC flow is a Beltrami field: `curl z = z`, that is `i kappa_l × z_l = z_l` at every
mode. -/
theorem abc_curl (a : ℝ) : curl primitiveLengths (abc a) = (1 : ℂ) • abc a := by
  funext l
  by_cases hl : l ∈ abcSupport
  · rcases mem_abcSupport hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [curl, abc, abcOne_ex, abcOne_neg_ex, abcOne_ey, abcOne_neg_ey, abcOne_ez,
        abcOne_neg_ez, Pi.smul_apply] <;>
      ext i <;> fin_cases i <;>
      simp [kcross, vec, ex, ey, ez] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · simp [curl, kcross, abc, abcOne_of_not_mem hl]

/-- `B(z, z) = 0` for the ABC flow, by the Beltrami lemma. -/
theorem abc_self_advection (a : ℝ) : B primitiveLengths (abc a) (abc a) = 0 :=
  B_eq_zero_of_curl (abc_finiteSupport a) (abc_curl a)

theorem normSq_kappa (l : Mode) :
    ‖kappa primitiveLengths l‖ ^ 2 = (l 0 : ℝ) ^ 2 + (l 1 : ℝ) ^ 2 + (l 2 : ℝ) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp

theorem norm_kappa_of_mem {m : Mode} (hm : m ∈ abcSupport) : ‖kappa primitiveLengths m‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
  rw [normSq_kappa]
  rcases mem_abcSupport hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ex, ey, ez]

theorem norm_abcOne_of_mem {m : Mode} (hm : m ∈ abcSupport) :
    ‖abcOne m‖ = Real.sqrt 2 / 2 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, div_pow, Real.sq_sqrt zero_le_two]
  rcases mem_abcSupport hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [abcOne_ex, abcOne_neg_ex, abcOne_ey, abcOne_neg_ey, abcOne_ez, abcOne_neg_ez] <;>
    simp [vec] <;> norm_num

theorem card_abcSupport : abcSupport.card = 6 := by decide

/-- A sum over modes of a function of `|kappa l|` and `|z l|` vanishing at `z = 0` is six equal
terms. -/
theorem tsum_abc (a : ℝ) (f : ℝ → ℝ → ℝ) (zero : ∀ k, f k 0 = 0) :
    ∑' l, f ‖kappa primitiveLengths l‖ ‖abc a l‖ = 6 * f 1 (|a| * (Real.sqrt 2 / 2)) := by
  rw [tsum_eq_sum (s := abcSupport) fun l hl => by
    rw [abc_finiteSupport a l hl, norm_zero, zero]]
  rw [Finset.sum_congr rfl fun m hm => by
    rw [norm_kappa_of_mem hm, abc, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      norm_abcOne_of_mem hm], Finset.sum_const, card_abcSupport, nsmul_eq_mul]
  norm_num

/-- `E(z_a) = 3 a²`. -/
theorem energy_abc (a : ℝ) : energy (abc a) = 3 * a ^ 2 := by
  have := tsum_abc a (fun _ z => z ^ 2) fun _ => by norm_num
  rw [energy, this, mul_pow, div_pow, Real.sq_sqrt zero_le_two, sq_abs]
  ring

/-- `A_σ(z_a) = 3 √2 |a| e^σ`. -/
theorem normRho_abc (σ a : ℝ) :
    normRho σ primitiveLengths (abc a) = 3 * Real.sqrt 2 * |a| * Real.exp σ := by
  have := tsum_abc a (fun k z => Real.exp (σ * k) * z) fun _ => by norm_num
  rw [normRho]
  simp only [weight]
  rw [this, mul_one]
  ring

/-- `H₀(z_a) = 3 √2 |a|`. -/
theorem H_zero_abc (a : ℝ) : H 0 primitiveLengths (abc a) = 3 * Real.sqrt 2 * |a| := by
  have := tsum_abc a (fun k z => Real.exp (0 * k) * k * z) fun _ => by norm_num
  rw [H]
  simp only [weight]
  rw [this]
  norm_num
  ring

/-- The crude coercivity `Q_(z_a) ≥ (ν - 3√2 |a| / 2) E` on the full lattice, for `ν ≥ 0`, from
the strain bound `|strain| ≤ H₀/2 E` and `E ≤ D` for mean-zero fields. -/
theorem abc_coercive {nu a : ℝ} (viscosity : 0 ≤ nu) :
    Coercive nu primitiveLengths ⊤ (abc a) (nu - 3 * Real.sqrt 2 * |a| / 2) := by
  intro w hw
  obtain ⟨_, hreal, hmean, _, he, hd⟩ := hw
  have hh := primitive_energy_le_enstrophy hmean he hd
  have hs := strain_le (abc_finiteSupport a) (abc_solenoidal a) hreal he
  rw [H_zero_abc] at hs
  unfold energyForm
  nlinarith [(abs_le.mp hs).1, mul_le_mul_of_nonneg_left hh viscosity]

/-- The steady forcing of `z_a`: `viscous ν z_a = z_(ν a)`, since `-Δ z_a = z_a`. -/
theorem viscous_abc (nu a : ℝ) : viscous nu primitiveLengths (abc a) = abc (nu * a) := by
  funext l
  by_cases hl : l ∈ abcSupport
  · simp only [viscous, abc, norm_kappa_of_mem hl, smul_smul]
    push_cast
    ring_nf
  · simp [viscous, abc, abcOne_of_not_mem hl]

/-! ### Global convergence to the ABC flow -/

/-- Global convergence to the ABC flow `z_a = a (sin z + cos y, sin x + cos z, sin y + cos x)` on
the full lattice of the `2π` cube, with the forcing `viscous ν z_a = ν z_a` that makes it steady.
Let `ν > 0`, `3 √2 |a| < 2 ν`, `σ > 0`, an integer cutoff `N ≥ 1`, `δ > 0`, `R > 0`, `d`, and the
gate `√((2N + 1)³ - 1) e^(σ N) δ + d + 5/(4 ν N) (2 (3 √2 |a| e^σ) R + R²) < R`. Then every real
mean-zero solenoidal datum `u0` in `X_σ` with `√E(u0 - z_a) ≤ δ` and `A_σ(Q_N (u0 - z_a)) ≤ d`
has one mild path that solves on every `[0, T]` in the ball of radius `3 √2 |a| e^σ + R`; for all
`t ≥ 0` it keeps `√E(u t - z_a) ≤ δ`, `A_σ(Q_N (u t - z_a)) < R - √((2N + 1)³ - 1) e^(σ N) δ`
and `A_σ(u t) ≤ 3 √2 |a| e^σ + R`, and it converges,
`√E(u t - z_a) ≤ e^(-(ν - 3 √2 |a| / 2) t) √E(u0 - z_a)`; it is unique on every `[0, T]` among
continuous solenoidal mild paths in `X_σ`. -/
theorem abc_global {nu a σ δ R d : ℝ} {N : ℕ} {u0 : Coeff} (viscosity : 0 < nu)
    (amplitude : 3 * Real.sqrt 2 * |a| < 2 * nu) (radius : 0 < σ) (cutoff : 0 < N)
    (positive : 0 < δ) (R0 : 0 < R)
    (gate : Real.sqrt ((2 * N + 1) ^ 3 - 1) * Real.exp (σ * N) * δ + d +
      5 / (4 * nu * N) * (2 * (3 * Real.sqrt 2 * |a| * Real.exp σ) * R + R ^ 2) < R)
    (finite : InX σ primitiveLengths u0) (real : IsReal u0) (mean : MeanZero u0)
    (solenoidal : Solenoidal primitiveLengths u0)
    (entrance : Real.sqrt (energy (u0 - abc a)) ≤ δ)
    (initialTail : normRho σ primitiveLengths (highPart primitiveLengths N (u0 - abc a)) ≤ d) :
    ∃ u : ℝ → Coeff,
      (∀ T, 0 ≤ T → Solves nu σ primitiveLengths (3 * Real.sqrt 2 * |a| * Real.exp σ + R) u0
        (fun _ => viscous nu primitiveLengths (abc a)) T u) ∧
      (∀ t, 0 ≤ t → Real.sqrt (energy (u t - abc a)) ≤ δ ∧
        normRho σ primitiveLengths (highPart primitiveLengths N (u t - abc a)) <
          R - Real.sqrt ((2 * N + 1) ^ 3 - 1) * Real.exp (σ * N) * δ ∧
        normRho σ primitiveLengths (u t) ≤ 3 * Real.sqrt 2 * |a| * Real.exp σ + R) ∧
      (∀ t, 0 ≤ t → Real.sqrt (energy (u t - abc a)) ≤
        Real.exp (-((nu - 3 * Real.sqrt 2 * |a| / 2) * t)) * Real.sqrt (energy (u0 - abc a))) ∧
      ∀ T, 0 ≤ T → ∀ v, PathIn σ primitiveLengths T v →
        (∀ s ∈ Icc 0 T, Solenoidal primitiveLengths (v s)) →
        (∀ t ∈ Icc 0 T, v t = mild nu primitiveLengths u0
          (fun _ => viscous nu primitiveLengths (abc a)) v t) →
          ∀ t ∈ Icc 0 T, v t = u t := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast cutoff
  have conversion : lowConst σ primitiveLengths ⊤ N * δ ≤
      Real.sqrt ((2 * N + 1) ^ 3 - 1) * Real.exp (σ * N) * δ :=
    mul_le_mul_of_nonneg_right
      (lowConst_le_cube N radius.le (fun _ => rfl) (by linarith)) positive.le
  exact exact_centre_global_of_B viscosity radius N0 finite real mean solenoidal
    (fun l hl => absurd (AddSubgroup.mem_top l) hl) (fun l hl => absurd (AddSubgroup.mem_top l) hl)
    (abc_finiteSupport a) (abc_solenoidal a) (abc_isReal a) (abc_meanZero a)
    (abc_self_advection a) (abc_coercive viscosity.le) (by linarith) (normRho_abc σ a).le
    positive conversion initialTail R0 gate entrance

/-- The ABC flow `(sin z + cos y, sin x + cos z, sin y + cos x)` at `ν = 3`, `σ = 1/50`,
`N = 14`: every real mean-zero solenoidal datum `u0` in `X_(1/50)` with
`√E(u0 - z_1) ≤ 21/1000` (about `1.2 %` of `√E(z_1) = √3`) and
`A_(1/50)(Q_14 (u0 - z_1)) ≤ 1/10` has one mild path, for the forcing `viscous 3 z_1 = 3 z_1`,
that solves on every `[0, T]` in the ball of radius `17` of `X_(1/50)`, stays within
`√E(u t - z_1) ≤ 21/1000` and converges, `√E(u t - z_1) ≤ e^(-87 t/100) √E(u0 - z_1)` for all
`t ≥ 0`; it is unique on every `[0, T]` among continuous solenoidal mild paths in `X_(1/50)`. -/
theorem abc_instance {u0 : Coeff} (finite : InX (1 / 50) primitiveLengths u0)
    (real : IsReal u0) (mean : MeanZero u0) (solenoidal : Solenoidal primitiveLengths u0)
    (entrance : Real.sqrt (energy (u0 - abc 1)) ≤ 21 / 1000)
    (initialTail :
      normRho (1 / 50) primitiveLengths (highPart primitiveLengths 14 (u0 - abc 1)) ≤ 1 / 10) :
    ∃ u : ℝ → Coeff,
      (∀ T, 0 ≤ T → Solves 3 (1 / 50) primitiveLengths 17 u0
        (fun _ => viscous 3 primitiveLengths (abc 1)) T u) ∧
      (∀ t, 0 ≤ t → Real.sqrt (energy (u t - abc 1)) ≤ 21 / 1000) ∧
      (∀ t, 0 ≤ t → Real.sqrt (energy (u t - abc 1)) ≤
        Real.exp (-(87 / 100 * t)) * Real.sqrt (energy (u0 - abc 1))) ∧
      ∀ T, 0 ≤ T → ∀ v, PathIn (1 / 50) primitiveLengths T v →
        (∀ s ∈ Icc 0 T, Solenoidal primitiveLengths (v s)) →
        (∀ t ∈ Icc 0 T, v t = mild 3 primitiveLengths u0
          (fun _ => viscous 3 primitiveLengths (abc 1)) v t) →
          ∀ t ∈ Icc 0 T, v t = u t := by
  have e1 : Real.exp (1 / 50) ≤ 50 / 49 := by
    have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 50) (by norm_num) (by norm_num)
    norm_num at this ⊢
    exact this
  have e14 : Real.exp (1 / 50 * ((14 : ℕ) : ℝ)) ≤ (50 / 49) ^ 14 := by
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le e1 14
  have root : Real.sqrt ((2 * ((14 : ℕ) : ℝ) + 1) ^ 3 - 1) ≤ 15618 / 100 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have two : Real.sqrt 2 ≤ 141422 / 100000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have low : Real.sqrt ((2 * ((14 : ℕ) : ℝ) + 1) ^ 3 - 1) * Real.exp (1 / 50 * ((14 : ℕ) : ℝ)) *
      (21 / 1000) ≤ 15618 / 100 * (50 / 49) ^ 14 * (21 / 1000) := by
    gcongr
  have centre : 3 * Real.sqrt 2 * |(1 : ℝ)| * Real.exp (1 / 50) ≤
      3 * (141422 / 100000) * (50 / 49) := by
    rw [abs_one, mul_one]
    gcongr
  have gate : Real.sqrt ((2 * ((14 : ℕ) : ℝ) + 1) ^ 3 - 1) * Real.exp (1 / 50 * ((14 : ℕ) : ℝ)) *
      (21 / 1000) + 1 / 10 + 5 / (4 * 3 * ((14 : ℕ) : ℝ)) *
        (2 * (3 * Real.sqrt 2 * |(1 : ℝ)| * Real.exp (1 / 50)) * (25 / 2) + (25 / 2) ^ 2) <
          25 / 2 := by
    have high : 5 / (4 * 3 * ((14 : ℕ) : ℝ)) *
        (2 * (3 * Real.sqrt 2 * |(1 : ℝ)| * Real.exp (1 / 50)) * (25 / 2) + (25 / 2) ^ 2) ≤
          5 / (4 * 3 * 14) * (2 * (3 * (141422 / 100000) * (50 / 49)) * (25 / 2) +
            (25 / 2) ^ 2) := by
      push_cast
      gcongr
    have : 15618 / 100 * (50 / 49 : ℝ) ^ 14 * (21 / 1000) + 1 / 10 +
        5 / (4 * 3 * 14) * (2 * (3 * (141422 / 100000) * (50 / 49)) * (25 / 2) + (25 / 2) ^ 2) <
          25 / 2 := by
      norm_num
    linarith
  have amplitude : 3 * Real.sqrt 2 * |(1 : ℝ)| < 2 * 3 := by
    rw [abs_one, mul_one]
    linarith
  obtain ⟨u, solves, bounds, decay, unique⟩ := abc_global (N := 14) (a := 1) (R := 25 / 2)
    (by norm_num) amplitude (by norm_num) (by norm_num) (by norm_num) (by norm_num) gate
    finite real mean solenoidal entrance (by exact_mod_cast initialTail)
  have ball : 3 * Real.sqrt 2 * |(1 : ℝ)| * Real.exp (1 / 50) + 25 / 2 ≤ 17 := by
    have : 3 * (141422 / 100000 : ℝ) * (50 / 49) + 25 / 2 ≤ 17 := by norm_num
    linarith
  have rate : 87 / 100 ≤ 3 - 3 * Real.sqrt 2 * |(1 : ℝ)| / 2 := by
    rw [abs_one, mul_one]
    linarith
  refine ⟨u, fun T hT => ?_, fun t ht => (bounds t ht).1, fun t ht => ?_, unique⟩
  · obtain ⟨path, facts⟩ := solves T hT
    exact ⟨path, fun t ht => ⟨(facts t ht).1, (facts t ht).2.1, (facts t ht).2.2.1,
      (facts t ht).2.2.2.1.trans ball, (facts t ht).2.2.2.2⟩⟩
  · refine (decay t ht).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    exact Real.exp_le_exp.mpr (by nlinarith)

end Navier.Stokes3Analytic.ABCGlobal

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.ABCGlobal.ex' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ABCGlobal.ex

/-- info: 'Navier.Stokes3Analytic.ABCGlobal.ey' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ABCGlobal.ey

/-- info: 'Navier.Stokes3Analytic.ABCGlobal.ez' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ABCGlobal.ez

/-- info: 'Navier.Stokes3Analytic.ABCGlobal.vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ABCGlobal.vec

/-- info: 'Navier.Stokes3Analytic.ABCGlobal.abcOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ABCGlobal.abcOne

/-- info: 'Navier.Stokes3Analytic.ABCGlobal.abc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ABCGlobal.abc

/-- info: 'Navier.Stokes3Analytic.ABCGlobal.abcSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ABCGlobal.abcSupport

/-- info: 'Navier.Stokes3Analytic.ABCGlobal.abcOne_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ABCGlobal.abcOne_ex

/-- info: 'Navier.Stokes3Analytic.ABCGlobal.abcOne_neg_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ABCGlobal.abcOne_neg_ex

/-- info: 'Navier.Stokes3Analytic.ABCGlobal.abcOne_ey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ABCGlobal.abcOne_ey

/-- info: 'Navier.Stokes3Analytic.ABCGlobal.abcOne_neg_ey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ABCGlobal.abcOne_neg_ey

/-- info: 'Navier.Stokes3Analytic.ABCGlobal.abcOne_ez' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ABCGlobal.abcOne_ez

/-- info: 'Navier.Stokes3Analytic.ABCGlobal.abcOne_neg_ez' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ABCGlobal.abcOne_neg_ez

/-- info: 'Navier.Stokes3Analytic.ABCGlobal.abcOne_of_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ABCGlobal.abcOne_of_not_mem

/-- info: 'Navier.Stokes3Analytic.ABCGlobal.mem_abcSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ABCGlobal.mem_abcSupport

/-- info: 'Navier.Stokes3Analytic.ABCGlobal.neg_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ABCGlobal.neg_not_mem

/-- info: 'Navier.Stokes3Analytic.ABCGlobal.abc_finiteSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ABCGlobal.abc_finiteSupport

/-- info: 'Navier.Stokes3Analytic.ABCGlobal.abc_meanZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ABCGlobal.abc_meanZero

/-- info: 'Navier.Stokes3Analytic.ABCGlobal.abc_isReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ABCGlobal.abc_isReal

/-- info: 'Navier.Stokes3Analytic.ABCGlobal.abc_solenoidal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ABCGlobal.abc_solenoidal

/-- info: 'Navier.Stokes3Analytic.ABCGlobal.abc_curl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ABCGlobal.abc_curl

/-- info: 'Navier.Stokes3Analytic.ABCGlobal.abc_self_advection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ABCGlobal.abc_self_advection

/-- info: 'Navier.Stokes3Analytic.ABCGlobal.normSq_kappa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ABCGlobal.normSq_kappa

/-- info: 'Navier.Stokes3Analytic.ABCGlobal.norm_kappa_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ABCGlobal.norm_kappa_of_mem

/-- info: 'Navier.Stokes3Analytic.ABCGlobal.norm_abcOne_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ABCGlobal.norm_abcOne_of_mem

/-- info: 'Navier.Stokes3Analytic.ABCGlobal.card_abcSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ABCGlobal.card_abcSupport

/-- info: 'Navier.Stokes3Analytic.ABCGlobal.tsum_abc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ABCGlobal.tsum_abc

/-- info: 'Navier.Stokes3Analytic.ABCGlobal.energy_abc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ABCGlobal.energy_abc

/-- info: 'Navier.Stokes3Analytic.ABCGlobal.normRho_abc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ABCGlobal.normRho_abc

/-- info: 'Navier.Stokes3Analytic.ABCGlobal.H_zero_abc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ABCGlobal.H_zero_abc

/-- info: 'Navier.Stokes3Analytic.ABCGlobal.abc_coercive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ABCGlobal.abc_coercive

/-- info: 'Navier.Stokes3Analytic.ABCGlobal.viscous_abc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ABCGlobal.viscous_abc

/-- info: 'Navier.Stokes3Analytic.ABCGlobal.abc_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ABCGlobal.abc_global

/-- info: 'Navier.Stokes3Analytic.ABCGlobal.abc_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.ABCGlobal.abc_instance
