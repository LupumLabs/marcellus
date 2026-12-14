import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Field.GeomSum

/-! Sampling norming constants for trigonometric polynomials.

Period one, `e1 x = exp(2π i x)`. A degree `n` polynomial sampled at `m > 2n` equispaced nodes
`γ + j/m` with arbitrary shift `γ` satisfies `|p x| ≤ sqrt(m/(m - 2n)) max_j |p(γ + j/m)|`
(Jetter–Pfander–Zimmermann, Theorem 1). The proof uses the finite kernel
`H = e1(-(m-n-1)t) A_m A_q / q`, `q = m - 2n`, `A_b t = ∑_{u<b} e1(u t)`, reproduces every degree
`n` polynomial from its samples by character orthogonality and the plateau count `q`, and
Cauchy-Schwarz with the grid identity `(1/m) ∑_a |A_b(t - a/m)|^2 = b` bounds its grid `ℓ¹`
mass by `sqrt(m/q)`. A scalar factor (`IsNormingFactor`) carries to values in any complex normed
space by a norming functional (Hahn-Banach), so Euclidean vectors lose nothing, and to tensor
boxes one axis at a time with any valid factor per axis; a minimum of valid factors is valid.
The secant factor `sec(π n/m)` is not supplied here. At the native grid `M = 2^32 - 1` and the
fixture degrees `(8, 9, 10)` the kernel-only factor is `Λ² = ∏ M/(M - 2 n_j)`, exactly rational. -/

namespace Navier.Stokes3Analytic.Norming

open Finset

/-! ### Characters -/

/-- The period-one character `exp(2π i x)`. -/
noncomputable def e1 (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * x * Complex.I)

theorem e1_add (x y : ℝ) : e1 (x + y) = e1 x * e1 y := by
  rw [e1, e1, e1, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem e1_zero : e1 0 = 1 := by simp [e1]

theorem norm_e1 (x : ℝ) : ‖e1 x‖ = 1 := by
  rw [e1, show (2 * Real.pi * x * Complex.I : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem conj_e1 (x : ℝ) : starRingEnd ℂ (e1 x) = e1 (-x) := by
  rw [e1, e1, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem e1_natMul (a : ℕ) (y : ℝ) : e1 (a * y) = e1 y ^ a := by
  rw [e1, e1, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem e1_intCast (k : ℤ) : e1 k = 1 :=
  Complex.exp_eq_one_iff.mpr ⟨k, by push_cast; ring⟩

/-- Character orthogonality on `m` nodes for frequencies below `m`. -/
theorem charSum {m : ℕ} {h : ℤ} (small : |h| < m) :
    ∑ a ∈ range m, e1 (h * a / m) = if h = 0 then (m : ℂ) else 0 := by
  split_ifs with zero
  · subst zero
    simp [e1_zero]
  · have mpos : (0 : ℝ) < m := by
      have : (0 : ℤ) < m := lt_of_le_of_lt (abs_nonneg h) small
      exact_mod_cast this
    set z := e1 (h / m)
    have power : ∀ a : ℕ, e1 (h * a / m) = z ^ a := fun a => by
      rw [← e1_natMul]
      congr 1
      ring
    have ne : z ≠ 1 := by
      intro one
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp one
      have ratio : (((h : ℝ) / m : ℝ) : ℂ) = k := by
        have pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
        apply mul_right_cancel₀ pi
        linear_combination hk
      have real : (h : ℝ) = k * m := by
        have : (h : ℝ) / m = k := by exact_mod_cast ratio
        field_simp at this
        linarith
      have int : h = k * m := by exact_mod_cast real
      have kz : k ≠ 0 := by
        rintro rfl
        simp at int
        exact zero int
      have : |h| = |k| * m := by rw [int, abs_mul, Nat.abs_cast]
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs kz
      nlinarith
    simp_rw [power]
    rw [geom_sum_eq ne, ← e1_natMul, show ((m : ℝ) * (h / m)) = (h : ℝ) by field_simp,
      e1_intCast, sub_self, zero_div]

/-! ### Univariate polynomials and the kernel -/

section Poly

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- `∑_{|k| ≤ n} e1(k x) c k`; coefficients outside the band are ignored. -/
noncomputable def trigPoly (n : ℕ) (c : ℤ → E) (x : ℝ) : E :=
  ∑ k ∈ Icc (-(n : ℤ)) n, e1 (k * x) • c k

end Poly

/-- The geometric block `A_b t = ∑_{u<b} e1(u t)`. -/
noncomputable def geomBlock (b : ℕ) (t : ℝ) : ℂ := ∑ u ∈ range b, e1 (u * t)

/-- The JPZ sampling kernel `e1(-(m-n-1)t) A_m(t) A_q(t) / q`, `q = m - 2n`. -/
noncomputable def samplingKernel (n m : ℕ) (t : ℝ) : ℂ :=
  ((m - 2 * n : ℕ) : ℂ)⁻¹ * ∑ u ∈ range m, ∑ v ∈ range (m - 2 * n),
    e1 ((((u : ℤ) + v - ((m : ℤ) - n - 1) : ℤ) : ℝ) * t)

theorem samplingKernel_eq (n m : ℕ) (t : ℝ) :
    samplingKernel n m t = ((m - 2 * n : ℕ) : ℂ)⁻¹ *
      (e1 (-(((m : ℤ) - n - 1 : ℤ) : ℝ) * t) * (geomBlock m t * geomBlock (m - 2 * n) t)) := by
  rw [samplingKernel, geomBlock, geomBlock, sum_mul_sum]
  congr 1
  rw [mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← e1_add, ← e1_add]
  congr 1
  push_cast
  ring

theorem norm_samplingKernel (n m : ℕ) (t : ℝ) :
    ‖samplingKernel n m t‖ =
      ((m - 2 * n : ℕ) : ℝ)⁻¹ * (‖geomBlock m t‖ * ‖geomBlock (m - 2 * n) t‖) := by
  rw [samplingKernel_eq, norm_mul, norm_mul, norm_e1, one_mul, norm_mul, norm_inv,
    Complex.norm_natCast]

/-- The paired character average: only equal frequencies survive. -/
theorem charPair {m : ℕ} {l s : ℤ} (small : |l - s| < m) (γ x : ℝ) :
    ∑ a ∈ range m, e1 (l * (γ + a / m)) * e1 (s * (x - γ - a / m)) =
      if l = s then (m : ℂ) * e1 (l * x) else 0 := by
  have split : ∀ a : ℕ, e1 (l * (γ + a / m)) * e1 (s * (x - γ - a / m)) =
      e1 (l * γ + s * (x - γ)) * e1 (((l - s : ℤ) : ℝ) * a / m) := fun a => by
    rw [← e1_add, ← e1_add]
    congr 1
    push_cast
    ring
  simp_rw [split]
  rw [← mul_sum, charSum small]
  by_cases equal : l = s
  · subst equal
    simp only [sub_self, if_true]
    rw [mul_comm]
    congr 2
    ring
  · simp [equal, sub_eq_zero]

/-- The plateau count: `q` pairs `(u, v)` give each frequency `|l| ≤ n`. -/
theorem plateau_count {n m : ℕ} (admissible : 2 * n < m) {l : ℤ} (band : |l| ≤ n) (w : ℂ) :
    ∑ u ∈ range m, ∑ v ∈ range (m - 2 * n),
      (if l = (u : ℤ) + v - ((m : ℤ) - n - 1) then w else 0) = ((m - 2 * n : ℕ) : ℂ) * w := by
  rw [sum_comm]
  have one : ∀ v ∈ range (m - 2 * n), ∑ u ∈ range m,
      (if l = (u : ℤ) + v - ((m : ℤ) - n - 1) then w else 0) = w := fun v hv => by
    have hv : v < m - 2 * n := mem_range.mp hv
    obtain ⟨lo, hi⟩ := abs_le.mp band
    have index : ∀ u : ℕ, (l = (u : ℤ) + v - ((m : ℤ) - n - 1)) ↔
        u = (l + ((m : ℤ) - n - 1) - v).toNat := fun u => by omega
    simp_rw [index]
    rw [sum_ite_eq']
    have : (l + ((m : ℤ) - n - 1) - v).toNat < m := by omega
    rw [if_pos (mem_range.mpr this)]
  rw [sum_congr rfl one, sum_const, card_range, nsmul_eq_mul]

/-- One mode is reproduced from its samples. -/
theorem samplingKernel_mode {n m : ℕ} (admissible : 2 * n < m) {l : ℤ} (band : |l| ≤ n)
    (γ x : ℝ) :
    (m : ℂ)⁻¹ * ∑ a ∈ range m, e1 (l * (γ + a / m)) * samplingKernel n m (x - γ - a / m) =
      e1 (l * x) := by
  have mpos : (m : ℂ) ≠ 0 := by
    have : 0 < m := by omega
    exact_mod_cast this.ne'
  have qpos : ((m - 2 * n : ℕ) : ℂ) ≠ 0 := by
    have : 0 < m - 2 * n := by omega
    exact_mod_cast this.ne'
  have expand : ∀ a : ℕ, e1 (l * (γ + a / m)) * samplingKernel n m (x - γ - a / m) =
      ((m - 2 * n : ℕ) : ℂ)⁻¹ * ∑ u ∈ range m, ∑ v ∈ range (m - 2 * n),
        e1 (l * (γ + a / m)) *
          e1 ((((u : ℤ) + v - ((m : ℤ) - n - 1) : ℤ) : ℝ) * (x - γ - a / m)) := fun a => by
    rw [samplingKernel, mul_left_comm, mul_sum]
    simp_rw [mul_sum]
  rw [sum_congr rfl fun a _ => expand a, ← mul_sum, sum_comm]
  have inner : ∀ u ∈ range m, ∑ a ∈ range m, ∑ v ∈ range (m - 2 * n),
      e1 (l * (γ + a / m)) *
        e1 ((((u : ℤ) + v - ((m : ℤ) - n - 1) : ℤ) : ℝ) * (x - γ - a / m)) =
      ∑ v ∈ range (m - 2 * n),
        (if l = (u : ℤ) + v - ((m : ℤ) - n - 1) then (m : ℂ) * e1 (l * x) else 0) :=
    fun u hu => by
      rw [sum_comm]
      refine sum_congr rfl fun v hv => charPair ?_ γ x
      have := mem_range.mp hu
      have := mem_range.mp hv
      obtain ⟨lo, hi⟩ := abs_le.mp band
      rw [abs_lt]
      constructor <;> omega
  rw [sum_congr rfl inner, plateau_count admissible band]
  field_simp

/-- `samplingKernel_reproduces`: for `m > 2n` the kernel reproduces every degree `n`
polynomial from its samples on any shifted grid. -/
theorem samplingKernel_reproduces {n m : ℕ} (admissible : 2 * n < m) (c : ℤ → ℂ) (γ x : ℝ) :
    trigPoly n c x =
      (m : ℂ)⁻¹ * ∑ a ∈ range m, trigPoly n c (γ + a / m) * samplingKernel n m (x - γ - a / m) := by
  simp only [trigPoly, smul_eq_mul, sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun l hl => ?_
  have band : |l| ≤ n := by
    rw [mem_Icc] at hl
    exact abs_le.mpr hl
  rw [← samplingKernel_mode admissible band γ x, mul_assoc, sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- The grid identity `∑_a |A_b(t - a/m)|^2 = m b` for `b ≤ m`. -/
theorem geomBlock_grid_sq {m b : ℕ} (le : b ≤ m) (t : ℝ) :
    ∑ a ∈ range m, ‖geomBlock b (t - a / m)‖ ^ 2 = m * b := by
  have expand : ∀ a : ℕ, ((‖geomBlock b (t - a / m)‖ ^ 2 : ℝ) : ℂ) =
      ∑ u ∈ range b, ∑ w ∈ range b,
        e1 ((w : ℤ) * (-t + a / m)) * e1 ((u : ℤ) * (0 - -t - a / m)) := fun a => by
    push_cast
    rw [← Complex.conj_mul', geomBlock, map_sum, sum_mul_sum, sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
    rw [conj_e1]
    congr 2 <;> ring
  have complex : ∑ a ∈ range m, ((‖geomBlock b (t - a / m)‖ ^ 2 : ℝ) : ℂ) = (m : ℂ) * b := by
    rw [Finset.sum_congr rfl fun a _ => expand a, sum_comm]
    have diag : ∀ u ∈ range b, ∑ a ∈ range m, ∑ w ∈ range b,
        e1 ((w : ℤ) * (-t + a / m)) * e1 ((u : ℤ) * (0 - -t - a / m)) = m := fun u hu => by
      rw [sum_comm]
      have pair : ∀ w ∈ range b, ∑ a ∈ range m,
          e1 ((w : ℤ) * (-t + a / m)) * e1 ((u : ℤ) * (0 - -t - a / m)) =
            if w = u then (m : ℂ) else 0 := fun w hw => by
        have := mem_range.mp hu
        have := mem_range.mp hw
        rw [charPair (by rw [abs_lt]; constructor <;> omega)]
        simp [Nat.cast_inj, e1_zero]
      rw [Finset.sum_congr rfl pair, sum_ite_eq' (range b) u, if_pos hu]
    rw [Finset.sum_congr rfl diag, sum_const, card_range, nsmul_eq_mul, mul_comm]
  exact_mod_cast complex

theorem cast_gap {n m : ℕ} (admissible : 2 * n < m) : ((m - 2 * n : ℕ) : ℝ) = m - 2 * n := by
  rw [Nat.cast_sub admissible.le]
  push_cast
  ring

/-- `kernelFactor n m = sqrt (m / (m - 2n))`. -/
noncomputable def kernelFactor (n m : ℕ) : ℝ := Real.sqrt (m / (m - 2 * n))

theorem kernelFactor_zero {m : ℕ} (positive : 0 < m) : kernelFactor 0 m = 1 := by
  have : (m : ℝ) ≠ 0 := by exact_mod_cast positive.ne'
  simp [kernelFactor, this]

/-- `samplingKernel_grid_l1_le`: the grid `ℓ¹` mass of the kernel is at most
`sqrt (m / (m - 2n))`, by Cauchy-Schwarz and the grid identity. -/
theorem samplingKernel_grid_l1_le {n m : ℕ} (admissible : 2 * n < m) (t : ℝ) :
    (m : ℝ)⁻¹ * ∑ a ∈ range m, ‖samplingKernel n m (t - a / m)‖ ≤ kernelFactor n m := by
  have mpos : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  have qpos : (0 : ℝ) < (m - 2 * n : ℕ) := by
    have : 0 < m - 2 * n := by omega
    exact_mod_cast this
  simp_rw [norm_samplingKernel]
  rw [← mul_sum]
  have cs := Real.sum_mul_le_sqrt_mul_sqrt (range m) (fun a : ℕ => ‖geomBlock m (t - a / m)‖)
    (fun a : ℕ => ‖geomBlock (m - 2 * n) (t - a / m)‖)
  rw [geomBlock_grid_sq le_rfl, geomBlock_grid_sq (by omega)] at cs
  have value : (m : ℝ)⁻¹ * (((m - 2 * n : ℕ) : ℝ)⁻¹ *
      (Real.sqrt (m * m) * Real.sqrt (m * (m - 2 * n : ℕ)))) = kernelFactor n m := by
    rw [kernelFactor, ← cast_gap admissible, Real.sqrt_mul_self mpos.le,
      Real.sqrt_mul mpos.le, Real.sqrt_div' _ qpos.le]
    have root : Real.sqrt ((m - 2 * n : ℕ) : ℝ) ^ 2 = (m - 2 * n : ℕ) := Real.sq_sqrt qpos.le
    have rootpos : 0 < Real.sqrt ((m - 2 * n : ℕ) : ℝ) := Real.sqrt_pos.mpr qpos
    field_simp
    rw [root]
  rw [← value]
  gcongr

/-! ### Norming factors -/

/-- `F` bounds every complex degree `n` polynomial by its maximum on any shifted `m`-grid. -/
def IsNormingFactor (n m : ℕ) (F : ℝ) : Prop :=
  ∀ (c : ℤ → ℂ) (γ Q x : ℝ), (∀ j : Fin m, ‖trigPoly n c (γ + (j : ℕ) / m)‖ ≤ Q) →
    ‖trigPoly n c x‖ ≤ F * Q

/-- `kernelFactor_bound`: JPZ Theorem 1, `|p x| ≤ sqrt (m / (m - 2n)) max_j |p(γ + j/m)|`. -/
theorem kernelFactor_bound {n m : ℕ} (admissible : 2 * n < m) :
    IsNormingFactor n m (kernelFactor n m) := by
  intro c γ Q x grid
  have mpos : 0 < m := by omega
  have node : ∀ a ∈ range m, ‖trigPoly n c (γ + a / m)‖ ≤ Q := fun a ha =>
    grid ⟨a, mem_range.mp ha⟩
  have nonneg : 0 ≤ Q := (norm_nonneg _).trans (node 0 (mem_range.mpr mpos))
  rw [samplingKernel_reproduces admissible c γ x, norm_mul, norm_inv, Complex.norm_natCast]
  calc (m : ℝ)⁻¹ * ‖∑ a ∈ range m, trigPoly n c (γ + a / m) *
        samplingKernel n m (x - γ - a / m)‖
      ≤ (m : ℝ)⁻¹ * ∑ a ∈ range m, Q * ‖samplingKernel n m (x - γ - a / m)‖ := by
        gcongr
        refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
        rw [norm_mul]
        gcongr
        exact node a ha
    _ = Q * ((m : ℝ)⁻¹ * ∑ a ∈ range m, ‖samplingKernel n m (x - γ - a / m)‖) := by
        rw [← mul_sum]
        ring
    _ ≤ Q * kernelFactor n m := by
        gcongr
        exact samplingKernel_grid_l1_le admissible (x - γ)
    _ = kernelFactor n m * Q := mul_comm _ _

/-- A minimum of two valid factors is valid; apply it per axis before tensorizing. -/
theorem IsNormingFactor.min {n m : ℕ} {F G : ℝ} (hF : IsNormingFactor n m F)
    (hG : IsNormingFactor n m G) : IsNormingFactor n m (min F G) := by
  rcases min_choice F G with h | h <;> rw [h] <;> assumption

/-- A scalar factor bounds values in any complex normed space, with no dimension loss: a
norming functional of `p x` (Hahn-Banach) turns `p` into a scalar polynomial of the same
degree whose grid values are at most those of `‖p‖`. -/
theorem IsNormingFactor.vector {n m : ℕ} {F : ℝ} (factor : IsNormingFactor n m F)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (c : ℤ → E) (γ Q x : ℝ)
    (grid : ∀ j : Fin m, ‖trigPoly n c (γ + (j : ℕ) / m)‖ ≤ Q) :
    ‖trigPoly n c x‖ ≤ F * Q := by
  obtain ⟨g, gnorm, gx⟩ := exists_dual_vector'' ℂ (trigPoly n c x)
  have map : ∀ y, g (trigPoly n c y) = trigPoly n (fun k => g (c k)) y := fun y => by
    simp only [trigPoly, map_sum, map_smul, smul_eq_mul]
  calc ‖trigPoly n c x‖ = ‖g (trigPoly n c x)‖ := by
        rw [gx]
        simp
    _ = ‖trigPoly n (fun k => g (c k)) x‖ := by rw [map]
    _ ≤ F * Q := factor _ γ Q x fun j => by
        rw [← map]
        exact (g.le_of_opNorm_le gnorm _).trans (by rw [one_mul]; exact grid j)

/-! ### Tensor boxes -/

/-- The degree box `|l i| ≤ n i`. -/
noncomputable def box {d : ℕ} (n : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i => Icc (-(n i : ℤ)) (n i)

/-- `∑_{l ∈ box n} e1(l · x) v l`. -/
noncomputable def boxPoly {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] (n : Fin d → ℕ)
    (v : (Fin d → ℤ) → E) (x : Fin d → ℝ) : E :=
  ∑ l ∈ box n, e1 (∑ i, (l i : ℝ) * x i) • v l

/-- The tensor grid node `γ i + j i / m i`. -/
noncomputable def gridNode {d : ℕ} (γ : Fin d → ℝ) (m : Fin d → ℕ)
    (j : (i : Fin d) → Fin (m i)) : Fin d → ℝ :=
  fun i => γ i + (j i : ℕ) / m i

/-- The maximum of `‖T‖` on the tensor grid. -/
noncomputable def gridMax {d : ℕ} {E : Type*} [Norm E] (T : (Fin d → ℝ) → E) (γ : Fin d → ℝ)
    (m : Fin d → ℕ) : ℝ :=
  ⨆ j : (i : Fin d) → Fin (m i), ‖T (gridNode γ m j)‖

theorem pairing_update {d : ℕ} (l : Fin d → ℤ) (x : Fin d → ℝ) (a : Fin d) (s : ℝ) :
    ∑ i, (l i : ℝ) * Function.update x a s i =
      (l a : ℝ) * s + ∑ i, (l i : ℝ) * Function.update x a 0 i := by
  rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ _ (mem_univ a)]
  simp only [Function.update_self, mul_zero, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hi), Function.update_of_ne (ne_of_mem_erase hi)]

/-- A slice of a box polynomial along axis `a` is a univariate polynomial of degree `n a`. -/
theorem boxPoly_slice {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] (n : Fin d → ℕ)
    (v : (Fin d → ℤ) → E) (x : Fin d → ℝ) (a : Fin d) :
    ∃ c : ℤ → E, ∀ s, boxPoly n v (Function.update x a s) = trigPoly (n a) c s := by
  classical
  refine ⟨fun k => ∑ l ∈ (box n).filter (fun l => l a = k),
    e1 (∑ i, (l i : ℝ) * Function.update x a 0 i) • v l, fun s => ?_⟩
  have maps : ∀ l ∈ box n, l a ∈ Icc (-(n a : ℤ)) (n a) := fun l hl =>
    Fintype.mem_piFinset.mp hl a
  rw [boxPoly, trigPoly, ← sum_fiberwise_of_maps_to maps]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [(mem_filter.mp hl).2.symm, smul_smul, ← e1_add, pairing_update]

/-- `tensor_vector_norming`: valid factors `F i` per axis multiply on the tensor grid, for
values in any complex normed space. -/
theorem tensor_vector_norming {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n m : Fin d → ℕ} {F : Fin d → ℝ} (factor : ∀ i, IsNormingFactor (n i) (m i) (F i))
    (v : (Fin d → ℤ) → E) (γ : Fin d → ℝ) {Q : ℝ}
    (grid : ∀ j, ‖boxPoly n v (gridNode γ m j)‖ ≤ Q) (x : Fin d → ℝ) :
    ‖boxPoly n v x‖ ≤ (∏ i, F i) * Q := by
  classical
  have step : ∀ S : Finset (Fin d), ∀ y : Fin d → ℝ,
      (∀ i ∉ S, ∃ j : Fin (m i), y i = γ i + (j : ℕ) / m i) →
        ‖boxPoly n v y‖ ≤ (∏ i ∈ S, F i) * Q := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro y onGrid
      choose j hj using fun i => onGrid i (notMem_empty i)
      rw [show y = gridNode γ m j from funext hj, prod_empty, one_mul]
      exact grid j
    | insert a S fresh ih =>
      intro y onGrid
      obtain ⟨c, hc⟩ := boxPoly_slice n v y a
      rw [← Function.update_eq_self a y, hc, prod_insert fresh, mul_assoc]
      refine (factor a).vector c (γ a) _ (y a) fun j => ?_
      rw [← hc]
      refine ih _ fun i hi => ?_
      by_cases same : i = a
      · subst same
        exact ⟨j, by rw [Function.update_self]⟩
      · rw [Function.update_of_ne same]
        exact onGrid i (by simp [same, hi])
  exact step univ x (by simp)

theorem le_gridMax {d : ℕ} {E : Type*} [Norm E] (T : (Fin d → ℝ) → E) (γ : Fin d → ℝ)
    (m : Fin d → ℕ) (j : (i : Fin d) → Fin (m i)) : ‖T (gridNode γ m j)‖ ≤ gridMax T γ m :=
  le_ciSup (f := fun j => ‖T (gridNode γ m j)‖) (Set.finite_range _).bddAbove j

/-- The supremum form of `tensor_vector_norming`. -/
theorem tensor_vector_norming_sup {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n m : Fin d → ℕ} {F : Fin d → ℝ} (factor : ∀ i, IsNormingFactor (n i) (m i) (F i))
    (v : (Fin d → ℤ) → E) (γ : Fin d → ℝ) :
    ⨆ x, ‖boxPoly n v x‖ ≤ (∏ i, F i) * gridMax (boxPoly n v) γ m :=
  ciSup_le fun x => tensor_vector_norming factor v γ (fun j => le_gridMax _ γ m j) x

/-- `tensor_vector_norming_kernel`: for `T : ℝ³ → ℂ³` of degrees `n` on grids `m i > 2 n i`
(a zero degree on one node included, since `2 * 0 < 1`), `sup ‖T‖` is at most
`∏ sqrt (m i / (m i - 2 n i))` times the grid maximum of `‖T‖`. -/
theorem tensor_vector_norming_kernel {n m : Fin 3 → ℕ} (admissible : ∀ i, 2 * n i < m i)
    (v : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3)) (γ : Fin 3 → ℝ) :
    ⨆ x, ‖boxPoly n v x‖ ≤ (∏ i, kernelFactor (n i) (m i)) * gridMax (boxPoly n v) γ m :=
  tensor_vector_norming_sup (fun i => kernelFactor_bound (admissible i)) v γ

/-! ### The native grid -/

theorem kernelFactor_sq {n m : ℕ} (admissible : 2 * n < m) :
    kernelFactor n m ^ 2 = m / (m - 2 * n) :=
  Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (by rw [← cast_gap admissible]; positivity))

/-- The native grid `M = 2^32 - 1` of `NATIVE_GRID`. -/
def nativeGrid : ℕ := 2 ^ 32 - 1

/-- The fixture degrees `(8, 9, 10)`. -/
def nativeDegree : Fin 3 → ℕ := ![8, 9, 10]

theorem native_admissible : ∀ i, 2 * nativeDegree i < nativeGrid := by
  intro i
  fin_cases i <;> norm_num [nativeDegree, nativeGrid]

/-- `native_kernel_factor`: the kernel-only native factor at the fixture degrees,
`Λ² = ∏ M / (M - 2 n_j)` exactly. -/
theorem native_kernel_factor :
    (∏ i, kernelFactor (nativeDegree i) nativeGrid) ^ 2 =
      1056375499452321405137335965 / 1056375486170665733684922851 := by
  rw [← prod_pow, Finset.prod_congr rfl fun i _ => kernelFactor_sq (native_admissible i),
    Fin.prod_univ_three]
  simp only [nativeDegree, nativeGrid, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  norm_num

/-- The kernel-only native bound for a `ℂ³` box polynomial of the fixture degrees on the native
grid with any shift. -/
theorem native_kernel_norming (v : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3)) (γ : Fin 3 → ℝ) :
    ⨆ x, ‖boxPoly nativeDegree v x‖ ≤
      Real.sqrt (1056375499452321405137335965 / 1056375486170665733684922851) *
        gridMax (boxPoly nativeDegree v) γ (fun _ => nativeGrid) := by
  rw [← native_kernel_factor, Real.sqrt_sq (prod_nonneg (s := univ)
    (f := fun i => kernelFactor (nativeDegree i) nativeGrid) fun i _ => Real.sqrt_nonneg _)]
  exact tensor_vector_norming_kernel native_admissible v γ

end Navier.Stokes3Analytic.Norming

/-- info: 'Navier.Stokes3Analytic.Norming.e1_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Norming.e1_add

/-- info: 'Navier.Stokes3Analytic.Norming.e1_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Norming.e1_zero

/-- info: 'Navier.Stokes3Analytic.Norming.norm_e1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Norming.norm_e1

/-- info: 'Navier.Stokes3Analytic.Norming.conj_e1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Norming.conj_e1

/-- info: 'Navier.Stokes3Analytic.Norming.e1_natMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Norming.e1_natMul

/-- info: 'Navier.Stokes3Analytic.Norming.e1_intCast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Norming.e1_intCast

/-- info: 'Navier.Stokes3Analytic.Norming.charSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Norming.charSum

/-- info: 'Navier.Stokes3Analytic.Norming.samplingKernel_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Norming.samplingKernel_eq

/-- info: 'Navier.Stokes3Analytic.Norming.norm_samplingKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Norming.norm_samplingKernel

/-- info: 'Navier.Stokes3Analytic.Norming.charPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Norming.charPair

/-- info: 'Navier.Stokes3Analytic.Norming.plateau_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Norming.plateau_count

/-- info: 'Navier.Stokes3Analytic.Norming.samplingKernel_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Norming.samplingKernel_mode

/-- info: 'Navier.Stokes3Analytic.Norming.samplingKernel_reproduces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Norming.samplingKernel_reproduces

/-- info: 'Navier.Stokes3Analytic.Norming.geomBlock_grid_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Norming.geomBlock_grid_sq

/-- info: 'Navier.Stokes3Analytic.Norming.cast_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Norming.cast_gap

/-- info: 'Navier.Stokes3Analytic.Norming.kernelFactor_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Norming.kernelFactor_zero

/-- info: 'Navier.Stokes3Analytic.Norming.samplingKernel_grid_l1_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Norming.samplingKernel_grid_l1_le

/-- info: 'Navier.Stokes3Analytic.Norming.kernelFactor_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Norming.kernelFactor_bound

/-- info: 'Navier.Stokes3Analytic.Norming.IsNormingFactor.min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Norming.IsNormingFactor.min

/-- info: 'Navier.Stokes3Analytic.Norming.IsNormingFactor.vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Norming.IsNormingFactor.vector

/-- info: 'Navier.Stokes3Analytic.Norming.pairing_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Norming.pairing_update

/-- info: 'Navier.Stokes3Analytic.Norming.boxPoly_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Norming.boxPoly_slice

/-- info: 'Navier.Stokes3Analytic.Norming.tensor_vector_norming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Norming.tensor_vector_norming

/-- info: 'Navier.Stokes3Analytic.Norming.le_gridMax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Norming.le_gridMax

/-- info: 'Navier.Stokes3Analytic.Norming.tensor_vector_norming_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Norming.tensor_vector_norming_sup

/-- info: 'Navier.Stokes3Analytic.Norming.tensor_vector_norming_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Norming.tensor_vector_norming_kernel

/-- info: 'Navier.Stokes3Analytic.Norming.kernelFactor_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Norming.kernelFactor_sq

/-- info: 'Navier.Stokes3Analytic.Norming.native_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Norming.native_admissible

/-- info: 'Navier.Stokes3Analytic.Norming.native_kernel_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Norming.native_kernel_factor

/-- info: 'Navier.Stokes3Analytic.Norming.native_kernel_norming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Norming.native_kernel_norming
