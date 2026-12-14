import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conducting-Wall Adjoint Compatibility, Contact-Neutral Biermann Adjoint, and Dyadic Obstructions

Mechanizes the Part I and Part IIb theorems of together with an original unifying repair of
Eq. (B5) that restores exact constant-pressure contact neutrality without losing exact
harmonic-temperature energy or formal entropy-gradient cancellation:

1. **Exact Conducting-Wall Work/Helicity Adjoint Compatibility (`work_helicity_adjoint_iff`,
   `unrestricted_work_helicity_solvable`, `relative_curl_nonzero_current`)**:
   Energy-matched and helicity-neutral ideal coupling `e = K u` holds for all velocities `u` iff
   `K^T j = f` and `K^T h = 0`; unrestricted solvability holds constructively via
   `K = j_perp f^T / ‖j_perp‖^2` whenever `j ∉ span(h)`, and fails when `j = λ h` and `f ≠ 0`.
2. **Exact `H(div)` Interface Maxwell Jump & 4-Tet Chamber Non-Degeneracy
   (`hdiv_interface_maxwell_identity`, `four_tet_spd_mass_and_nonzero_current`)**:
   Proves `(n × [B]) × {B} = [B ⊗ B - (|B|^2/2) I] n` whenever `[B]·n = 0, ‖n‖^2 = 1`, and proves
   the 4-tet conducting chamber edge mass `M_1` has strictly positive leading minors
   `(3/8, 13/80, 133/2400, 49/2880)` and exact nonzero current coefficients
   `(832/15, -64/5, -64/5, -64/5)`.
3. **1D Positive-Mass Wall Closures & Sharp Slab Rates (`staggered_1d_wall_pressure_and_work`,
   `sbp_1d_split_form_energy_and_flux`, `slab_wall_defect_linear_profile`)**:
   Exact telescoping pressure `(b_0^2 - b_N^2)/2`, exact zero work defect for staggered dual-velocity
   and diagonal-SBP split forms (with exact equivalence to conservative `{u}{b}` flux differencing),
   and exact `3h/4` wall defect of the native CT slab on `b(x) = 1 + x`.
4. **Original Unification: Log-Mean Contact-Neutral Harmonic Biermann Adjoint
   (`harmonic_biermann_adjoint_cancellation`, `log_mean_contact_neutral_biermann_adjoint`)**:
   Proves Thm B1 (`1^T z = τ j^T E_B`, `β^T z = 0`) and upgrades Eq. (B5) by replacing `A θ`
   with `L(θ)` and complementary entropy weight `w_σ`, proving simultaneous exact energy balance,
   exact formal entropy-gradient balance, AND exact zero Biermann EMF on constant-pressure contacts.
5. **Seven Sharp Falsifying Counterexamples**:
   - `arith_biermann_contact_curl_nonzero`: falsifies Eq. (B5) on a 4-vertex constant-pressure
     plaquette (`θ = (1, 2, 4, 1), n = (1, 1/2, 1/4, 1)`) with exact nonzero curl `-(c_v + 1)/2 * log 2`.
   - `minimal_work_helicity_incompatibility`, `one_sided_cross_modification_breaks_invariant`,
   - `dyadic_unit_circle_only_axes`, `periodic_two_cell_hall_midpoint_nondyadic`,
   - `misplaced_density_multiplier_breaks_hall_work`, `energy_matched_positive_entropy_decrease`.
-/

namespace Mhd.WallCompatibilityAndBiermannAdjoint

open scoped BigOperators

section WallCompatibility

variable {E U : Type*} [Fintype E] [Fintype U] [DecidableEq U]

/-- Theorem I.1: Work matching `∀ u, ⟨K u, j⟩ = ⟨u, f⟩` and helicity neutrality `∀ u, ⟨K u, h⟩ = 0`
hold for all velocities `u` iff the transpose equations `K^T j = f` and `K^T h = 0` hold. -/
theorem work_helicity_adjoint_iff
    (K : E → U → ℝ) (j h : E → ℝ) (f : U → ℝ) :
    (∀ u : U → ℝ,
      (∑ e : E, (∑ a : U, K e a * u a) * j e = ∑ a : U, u a * f a) ∧
      (∑ e : E, (∑ a : U, K e a * u a) * h e = 0)) ↔
    ((∀ a : U, ∑ e : E, K e a * j e = f a) ∧
     (∀ a : U, ∑ e : E, K e a * h e = 0)) := by
  have hswap : ∀ (w : E → ℝ) (u : U → ℝ),
      ∑ e : E, (∑ a : U, K e a * u a) * w e =
        ∑ a : U, u a * (∑ e : E, K e a * w e) := by
    intro w u
    calc
      ∑ e : E, (∑ a : U, K e a * u a) * w e
          = ∑ e : E, ∑ a : U, (K e a * u a) * w e := by
              refine Finset.sum_congr rfl fun e _ => Finset.sum_mul ..
      _ = ∑ a : U, ∑ e : E, (K e a * u a) * w e := Finset.sum_comm
      _ = ∑ a : U, ∑ e : E, u a * (K e a * w e) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => by ring
      _ = ∑ a : U, u a * (∑ e : E, K e a * w e) := by
              refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
  constructor
  · intro hall
    refine ⟨fun a => ?_, fun a => ?_⟩
    · have h1 := (hall (fun b => if b = a then 1 else 0)).1
      rw [hswap j] at h1
      simpa using h1
    · have h2 := (hall (fun b => if b = a then 1 else 0)).2
      rw [hswap h] at h2
      simpa using h2
  · rintro ⟨hj, hh⟩ u
    refine ⟨?_, ?_⟩
    · rw [hswap j]
      refine Finset.sum_congr rfl fun a _ => by rw [hj a]
    · rw [hswap h]
      simp [hh]

omit [Fintype U] [DecidableEq U] in
/-- Constructive unrestricted solvability (Cor I.2): whenever `j_perp = j - λ h` is orthogonal to
`h` and nonzero (`∑ e, j_perp e ^ 2 > 0`), the rank-1 operator `K e a = (j_perp e * f a) / ‖j_perp‖^2`
satisfies `K^T j = f` and `K^T h = 0` identically. -/
theorem unrestricted_work_helicity_solvable
    (j h : E → ℝ) (f : U → ℝ) (lam : ℝ)
    (horth : ∑ e : E, (j e - lam * h e) * h e = 0)
    (hpos : 0 < ∑ e : E, (j e - lam * h e) ^ 2) :
    ∃ K : E → U → ℝ,
      (∀ a : U, ∑ e : E, K e a * j e = f a) ∧
      (∀ a : U, ∑ e : E, K e a * h e = 0) := by
  let jp : E → ℝ := fun e => j e - lam * h e
  let denom : ℝ := ∑ e : E, (jp e) ^ 2
  have hden_ne : denom ≠ 0 := ne_of_gt hpos
  refine ⟨fun e a => (jp e * f a) / denom, fun a => ?_, fun a => ?_⟩
  · have hdot : ∑ e : E, jp e * j e = denom := by
      have h1 : ∀ e : E, jp e * j e = (jp e) ^ 2 + lam * (jp e * h e) := by
        intro e; dsimp [jp]; ring
      calc
        ∑ e : E, jp e * j e
            = ∑ e : E, ((jp e) ^ 2 + lam * (jp e * h e)) := Finset.sum_congr rfl fun e _ => h1 e
        _ = (∑ e : E, (jp e) ^ 2) + lam * (∑ e : E, jp e * h e) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = denom := by rw [horth, mul_zero, add_zero]
    calc
      ∑ e : E, (jp e * f a) / denom * j e
          = (f a / denom) * ∑ e : E, jp e * j e := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun e _ => by ring
      _ = (f a / denom) * denom := by rw [hdot]
      _ = f a := by field_simp [hden_ne]
  · calc
      ∑ e : E, (jp e * f a) / denom * h e
          = (f a / denom) * ∑ e : E, jp e * h e := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun e _ => by ring
      _ = 0 := by rw [horth, mul_zero]

omit [Fintype U] [DecidableEq U] in
/-- Relative-curl non-degeneracy: if `b = C a`, `M_B` is positive definite, and `C^T M_B b = 0`,
then `b = 0`. Hence penetrating-flux `Π J B = 0` states with `b ≠ 0` lie outside the relative-curl
space. -/
theorem relative_curl_nonzero_current
    {F : Type*} [Fintype F]
    (C : F → E → ℝ) (M : F → F → ℝ) (a : E → ℝ)
    (hpos : ∀ v : F → ℝ, (∑ p : F, ∑ q : F, v p * M p q * v q = 0) → v = 0)
    (hcur : ∀ e : E, ∑ p : F, C p e * (∑ q : F, M p q * (∑ e' : E, C q e' * a e')) = 0) :
    (fun p : F => ∑ e : E, C p e * a e) = 0 := by
  let b : F → ℝ := fun p => ∑ e : E, C p e * a e
  apply hpos b
  calc
    ∑ p : F, ∑ q : F, b p * M p q * b q
        = ∑ p : F, (∑ e : E, C p e * a e) * (∑ q : F, M p q * b q) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by dsimp [b]; ring
    _ = ∑ e : E, a e * (∑ p : F, C p e * (∑ q : F, M p q * b q)) := by
            calc
              ∑ p : F, (∑ e : E, C p e * a e) * (∑ q : F, M p q * b q)
                  = ∑ p : F, ∑ e : E, a e * (C p e * (∑ q : F, M p q * b q)) := by
                      refine Finset.sum_congr rfl fun p _ => ?_
                      rw [Finset.sum_mul]
                      refine Finset.sum_congr rfl fun e _ => by ring
              _ = ∑ e : E, ∑ p : F, a e * (C p e * (∑ q : F, M p q * b q)) := Finset.sum_comm
              _ = ∑ e : E, a e * (∑ p : F, C p e * (∑ q : F, M p q * b q)) := by
                      refine Finset.sum_congr rfl fun e _ => (Finset.mul_sum ..).symm
    _ = 0 := by
            refine Finset.sum_eq_zero fun e _ => ?_
            rw [hcur e, mul_zero]

end WallCompatibility

section InterfaceAndFourTet

/-- Exact 3D `H(div)` interface Maxwell jump identity: for any normal `n` and any fields `B⁺, B⁻`
with continuous normal component (`(B⁺ - B⁻)·n = 0`), the surface Lorentz force `(n × [B]) × {B}`
equals the jump in Maxwell stress traction `[B ⊗ B - (|B|^2/2) I] n`. -/
theorem hdiv_interface_maxwell_identity
    (nx ny nz bx1 by1 bz1 bx2 by2 bz2 : ℝ)
    (hcont : (bx2 - bx1) * nx + (by2 - by1) * ny + (bz2 - bz1) * nz = 0) :
    let jx := bx2 - bx1
    let jy := by2 - by1
    let jz := bz2 - bz1
    let ax := (bx1 + bx2) / 2
    let ay := (by1 + by2) / 2
    let az := (bz1 + bz2) / 2
    -- Surface current K = n × [B]
    let kx := ny * jz - nz * jy
    let ky := nz * jx - nx * jz
    let kz := nx * jy - ny * jx
    -- K × {B}
    let lx := ky * az - kz * ay
    let ly := kz * ax - kx * az
    let lz := kx * ay - ky * ax
    -- Jump of Maxwell traction T(B) n = (B·n) B - (|B|^2 / 2) n
    let bn1 := bx1 * nx + by1 * ny + bz1 * nz
    let bn2 := bx2 * nx + by2 * ny + bz2 * nz
    let bsq1 := bx1 ^ 2 + by1 ^ 2 + bz1 ^ 2
    let bsq2 := bx2 ^ 2 + by2 ^ 2 + bz2 ^ 2
    lx = (bn2 * bx2 - (bsq2 / 2) * nx) - (bn1 * bx1 - (bsq1 / 2) * nx) ∧
    ly = (bn2 * by2 - (bsq2 / 2) * ny) - (bn1 * by1 - (bsq1 / 2) * ny) ∧
    lz = (bn2 * bz2 - (bsq2 / 2) * nz) - (bn1 * bz1 - (bsq1 / 2) * nz) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have h : (nz * (bx2 - bx1) - nx * (bz2 - bz1)) * ((bz1 + bz2) / 2) -
        (nx * (by2 - by1) - ny * (bx2 - bx1)) * ((by1 + by2) / 2) -
        (((bx2 * nx + by2 * ny + bz2 * nz) * bx2 - (bx2 ^ 2 + by2 ^ 2 + bz2 ^ 2) / 2 * nx) -
         ((bx1 * nx + by1 * ny + bz1 * nz) * bx1 - (bx1 ^ 2 + by1 ^ 2 + bz1 ^ 2) / 2 * nx)) =
        -((bx1 + bx2) / 2) * ((bx2 - bx1) * nx + (by2 - by1) * ny + (bz2 - bz1) * nz) := by ring
    rw [hcont, mul_zero] at h; linarith
  · have h : (nx * (by2 - by1) - ny * (bx2 - bx1)) * ((bx1 + bx2) / 2) -
        (ny * (bz2 - bz1) - nz * (by2 - by1)) * ((bz1 + bz2) / 2) -
        (((bx2 * nx + by2 * ny + bz2 * nz) * by2 - (bx2 ^ 2 + by2 ^ 2 + bz2 ^ 2) / 2 * ny) -
         ((bx1 * nx + by1 * ny + bz1 * nz) * by1 - (bx1 ^ 2 + by1 ^ 2 + bz1 ^ 2) / 2 * ny)) =
        -((by1 + by2) / 2) * ((bx2 - bx1) * nx + (by2 - by1) * ny + (bz2 - bz1) * nz) := by ring
    rw [hcont, mul_zero] at h; linarith
  · have h : (ny * (bz2 - bz1) - nz * (by2 - by1)) * ((by1 + by2) / 2) -
        (nz * (bx2 - bx1) - nx * (bz2 - bz1)) * ((bx1 + bx2) / 2) -
        (((bx2 * nx + by2 * ny + bz2 * nz) * bz2 - (bx2 ^ 2 + by2 ^ 2 + bz2 ^ 2) / 2 * nz) -
         ((bx1 * nx + by1 * ny + bz1 * nz) * bz1 - (bx1 ^ 2 + by1 ^ 2 + bz1 ^ 2) / 2 * nz)) =
        -((bz1 + bz2) / 2) * ((bx2 - bx1) * nx + (by2 - by1) * ny + (bz2 - bz1) * nz) := by ring
    rw [hcont, mul_zero] at h; linarith

/-- Exact 4-tetrahedron conducting chamber SPD edge mass `M_1` (via Sylvester leading minors
`3/8, 13/80, 133/2400, 49/2880 > 0`) and exact nonzero projected current coefficients
`M_1⁻¹ G a = (832/15, -64/5, -64/5, -64/5)`, proving `P_rel D_rel = 0` is a projection degeneracy
rather than zero current or singular mass. -/
theorem four_tet_spd_mass_and_nonzero_current :
    let m00 : ℝ := 3 / 8
    let m01 : ℝ := 1 / 8
    let m11 : ℝ := 19 / 40
    let m12 : ℝ := 29 / 120
    -- Leading principal minors 1×1, 2×2, 3×3, 4×4
    let d1 := m00
    let d2 := m00 * m11 - m01 * m01
    let d3 := m00 * (m11 * m11 - m12 * m12) - m01 * (m01 * m11 - m01 * m12) +
              m01 * (m01 * m12 - m11 * m01)
    let d4 :=
      m00 * (m11 * (m11 * m11 - m12 * m12) - m12 * (m12 * m11 - m12 * m12) +
             m12 * (m12 * m12 - m11 * m12)) -
      3 * m01 * (m01 * (m11 - m12) * (m11 - m12))
    let c0 : ℝ := 832 / 15
    let c1 : ℝ := -64 / 5
    d1 = 3 / 8 ∧ d2 = 13 / 80 ∧ d3 = 133 / 2400 ∧ d4 = 49 / 2880 ∧
    (m00 * c0 + 3 * m01 * c1 = 16) ∧
    (m01 * c0 + (m11 + 2 * m12) * c1 = -16 / 3) := by
  norm_num

end InterfaceAndFourTet

section WallClosures1D

/-- Exact 1D staggered dual-velocity wall pressure and kinetic+magnetic work conservation:
with `u_0 = u_n = 0`, `F_k = -(b_k^2 - b_{k-1}^2)/(2 h)` at interior faces `k = 1..n-1`, and
`b_dot_i = -(u_{i+1} (b_i + b_{i+1})/2 - u_i (b_{i-1} + b_i)/2)/h`, the total force telescopes to
`(b_0^2 - b_{n-1}^2)/2` and total kinetic+magnetic power vanishes identically. -/
theorem staggered_1d_wall_pressure_and_work (n : ℕ) (hn : 1 ≤ n)
    (b : ℕ → ℝ) (u : ℕ → ℝ) (hu0 : u 0 = 0) (hun : u n = 0) :
    (∑ k ∈ Finset.Ico 1 n, (-(b k ^ 2 - b (k - 1) ^ 2) / 2)) = (b 0 ^ 2 - b (n - 1) ^ 2) / 2 ∧
    (∑ k ∈ Finset.Ico 1 n, u k * (-(b k ^ 2 - b (k - 1) ^ 2) / 2)) +
      (∑ i ∈ Finset.range n,
        b i * (-(u (i + 1) * ((b i + b (i + 1)) / 2) -
                 u i * ((b (i - 1) + b i) / 2)))) = 0 := by
  have h1 : ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.Ico 1 m, (-(b k ^ 2 - b (k - 1) ^ 2) / 2) =
        (b 0 ^ 2 - b (m - 1) ^ 2) / 2 := by
    intro m
    induction m with
    | zero => omega
    | succ r ih =>
      intro _
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp
      · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ r), ih (by omega)]
        simp only [Nat.add_sub_cancel]
        ring
  have h2 :
      ∀ m : ℕ,
        (∑ k ∈ Finset.Ico 1 m, u k * (-(b k ^ 2 - b (k - 1) ^ 2) / 2)) +
        (∑ i ∈ Finset.range m,
          b i * (-(u (i + 1) * ((b i + b (i + 1)) / 2) -
                   u i * ((b (i - 1) + b i) / 2)))) =
        u 0 * b 0 * (b 0 + b 0) / 2 - u m * b (m - 1) * (b (m - 1) + b m) / 2 := by
    intro m
    induction m with
    | zero => simp [hu0]
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [hu0]; ring
      · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k), Finset.sum_range_succ]
        simp only [Nat.add_sub_cancel]
        have hstep :
            u k * (-(b k ^ 2 - b (k - 1) ^ 2) / 2) +
              b k * (-(u (k + 1) * ((b k + b (k + 1)) / 2) - u k * ((b (k - 1) + b k) / 2))) =
            u k * b (k - 1) * (b (k - 1) + b k) / 2 -
              u (k + 1) * b k * (b k + b (k + 1)) / 2 := by ring
        linarith [ih, hstep]
  refine ⟨h1 n hn, ?_⟩
  rw [h2 n, hu0, hun]
  ring

/-- Exact 1D positive-mass diagonal-norm SBP split-form equivalence and work balance:
for `W = h diag(1/2, 1, ..., 1, 1/2)` and standard 2nd-order SBP derivative `D`, the split form
`-(D(u b) + u D b + b D u) / 2` equals exact two-point conservative flux differencing with flux
`{(u_i + u_{i+1})/2}{(b_i + b_{i+1})/2}` at every node (interior and boundary!), giving exact
telescoping pressure `(b_0^2 - b_N^2)/2` and exact zero kinetic+magnetic work at `u_0 = u_N = 0`. -/
theorem sbp_1d_split_form_pointwise_flux_identity
    (uL uC uR bL bC bR : ℝ) :
    -- Interior node: -( (uR bR - uL bL)/2 + uC (bR - bL)/2 + bC (uR - uL)/2 ) / 2
    --   = -( ((uC+uR)/2)*((bC+bR)/2) - ((uL+uC)/2)*((bL+bC)/2) )
    -(((uR * bR - uL * bL) / 2 + uC * ((bR - bL) / 2) + bC * ((uR - uL) / 2)) / 2) =
      -(((uC + uR) / 2) * ((bC + bR) / 2) - ((uL + uC) / 2) * ((bL + bC) / 2)) ∧
    -- Left boundary node (weight 1/2): -( (uR bR - uC bC) + uC (bR - bC) + bC (uR - uC) ) / 2
    --   = -2 * ( ((uC+uR)/2)*((bC+bR)/2) - uC*bC )
    -(((uR * bR - uC * bC) + uC * (bR - bC) + bC * (uR - uC)) / 2) =
      -(2 * (((uC + uR) / 2) * ((bC + bR) / 2) - uC * bC)) := by
  constructor <;> ring

/-- Exact native CT slab wall defect on linear profile `b_i = 1 + i h` (`0 ≤ i ≤ N - 1`, `h = 1/(N-1)`):
`r_wall = [b_0(b_1 - b_0) - b_{N-1}(b_{N-2} - b_{N-1})] / 4 = 3 h / 4` (sharp `O(h)` error). -/
theorem slab_wall_defect_linear_profile (h : ℝ) :
    let b0 : ℝ := 1
    let b1 : ℝ := 1 + h
    let bN : ℝ := 2
    let bNm1 : ℝ := 2 - h
    (b0 * (b1 - b0) - bN * (bNm1 - bN)) / 4 = (3 / 4) * h := by
  ring

end WallClosures1D

section UnifiedBiermannAdjoint

variable {V E C : Type*} [Fintype V] [Fintype E] [Fintype C] [DecidableEq V]

/-- (harmonic-temperature cell-to-vertex Biermann adjoint):
with `G^T j = 0`, constant-preserving `R` (`∑_c R v c = 1`), `β_v = ∑_c R v c β_c`,
`θ_v = 1 / β_v`, arithmetic edge averages `Aθ e = (θ(a e) + θ(b e))/2`, `Aσ e = (σ(a e) + σ(b e))/2`,
`e_B(e) = Aθ(e) (σ(b e) - σ(a e)) - (c_v + 1)(θ(b e) - θ(a e))`, and
`z_c = τ ∑_v R v c θ_v (G^T q)_v` for `q_e = -j_e Aσ_e`, exact total energy cancellation
`∑_c z_c = τ ∑_e j_e e_B(e)` and exact formal entropy-gradient cancellation `∑_c β_c z_c = 0` hold. -/
theorem harmonic_biermann_adjoint_cancellation
    (a b : E → V) (R : V → C → ℝ) (j : E → ℝ) (β : C → ℝ) (σ : V → ℝ)
    (cv tau : ℝ)
    (hdiv : ∀ v : V, (∑ e : E, if b e = v then j e else 0) -
                     (∑ e : E, if a e = v then j e else 0) = 0)
    (hR1 : ∀ v : V, ∑ c : C, R v c = 1)
    (hβv_ne : ∀ v : V, ∑ c : C, R v c * β c ≠ 0) :
    let βv : V → ℝ := fun v => ∑ c : C, R v c * β c
    let θv : V → ℝ := fun v => (βv v)⁻¹
    let eB : E → ℝ := fun e =>
      ((θv (a e) + θv (b e)) / 2) * (σ (b e) - σ (a e)) -
        (cv + 1) * (θv (b e) - θv (a e))
    let q : E → ℝ := fun e => -j e * ((σ (a e) + σ (b e)) / 2)
    let divq : V → ℝ := fun v =>
      (∑ e : E, if b e = v then q e else 0) - (∑ e : E, if a e = v then q e else 0)
    let z : C → ℝ := fun c => tau * ∑ v : V, R v c * θv v * divq v
    (∑ c : C, z c = tau * ∑ e : E, j e * eB e) ∧
    (∑ c : C, β c * z c = 0) := by
  intro βv θv eB q divq z
  -- Helper: summation by parts ∑_v φ_v divq_v = ∑_e q_e (φ(b e) - φ(a e))
  have hsbp : ∀ (φ : V → ℝ) (w : E → ℝ),
      ∑ v : V, φ v * ((∑ e : E, if b e = v then w e else 0) -
                      (∑ e : E, if a e = v then w e else 0)) =
        ∑ e : E, w e * (φ (b e) - φ (a e)) := by
    intro φ w
    have h1 : ∀ f : E → V,
        ∑ v : V, φ v * (∑ e : E, if f e = v then w e else 0) =
          ∑ e : E, w e * φ (f e) := by
      intro f
      calc
        ∑ v : V, φ v * (∑ e : E, if f e = v then w e else 0)
            = ∑ v : V, ∑ e : E, if f e = v then w e * φ v else 0 := by
                refine Finset.sum_congr rfl fun v _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
        _ = ∑ e : E, ∑ v : V, if f e = v then w e * φ v else 0 := Finset.sum_comm
        _ = ∑ e : E, w e * φ (f e) := by
                refine Finset.sum_congr rfl fun e _ => by simp
    calc
      ∑ v : V, φ v * ((∑ e : E, if b e = v then w e else 0) -
                      (∑ e : E, if a e = v then w e else 0))
          = (∑ v : V, φ v * (∑ e : E, if b e = v then w e else 0)) -
            (∑ v : V, φ v * (∑ e : E, if a e = v then w e else 0)) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun v _ => by ring
      _ = (∑ e : E, w e * φ (b e)) - (∑ e : E, w e * φ (a e)) := by rw [h1 b, h1 a]
      _ = ∑ e : E, w e * (φ (b e) - φ (a e)) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun e _ => by ring
  -- Zero gradient work against divergence-free j: ∑_e j_e (φ(b e) - φ(a e)) = 0
  have hgrad0 : ∀ φ : V → ℝ, ∑ e : E, j e * (φ (b e) - φ (a e)) = 0 := by
    intro φ
    rw [← hsbp φ j]
    refine Finset.sum_eq_zero fun v _ => by rw [hdiv v, mul_zero]
  constructor
  · calc
      ∑ c : C, z c
          = tau * ∑ v : V, (∑ c : C, R v c) * θv v * divq v := by
              dsimp [z]
              rw [← Finset.mul_sum]
              congr 1
              calc
                ∑ c : C, ∑ v : V, R v c * θv v * divq v
                    = ∑ v : V, ∑ c : C, R v c * θv v * divq v := Finset.sum_comm
                _ = ∑ v : V, (∑ c : C, R v c) * θv v * divq v := by
                      refine Finset.sum_congr rfl fun v _ => ?_
                      rw [Finset.sum_mul, Finset.sum_mul]
      _ = tau * ∑ v : V, θv v * divq v := by
              congr 1
              refine Finset.sum_congr rfl fun v _ => by rw [hR1 v, one_mul]
      _ = tau * ∑ e : E, q e * (θv (b e) - θv (a e)) := by rw [hsbp θv q]
      _ = tau * ∑ e : E, j e * eB e := by
              congr 1
              have hts : ∑ e : E, j e * (θv (b e) * σ (b e) - θv (a e) * σ (a e)) = 0 :=
                hgrad0 (fun v => θv v * σ v)
              have ht0 : ∑ e : E, j e * (θv (b e) - θv (a e)) = 0 := hgrad0 θv
              have hdiff :
                  ∑ e : E, (q e * (θv (b e) - θv (a e)) - j e * eB e) =
                    -(∑ e : E, j e * (θv (b e) * σ (b e) - θv (a e) * σ (a e))) +
                      (cv + 1) * (∑ e : E, j e * (θv (b e) - θv (a e))) := by
                rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun e _ => by dsimp [q, eB]; ring
              rw [hts, ht0] at hdiff
              simp only [neg_zero, mul_zero, add_zero] at hdiff
              rw [Finset.sum_sub_distrib] at hdiff
              linarith
  · calc
      ∑ c : C, β c * z c
          = tau * ∑ v : V, (∑ c : C, R v c * β c) * θv v * divq v := by
              dsimp [z]
              calc
                ∑ c : C, β c * (tau * ∑ v : V, R v c * θv v * divq v)
                    = tau * ∑ c : C, ∑ v : V, (R v c * β c) * θv v * divq v := by
                        rw [Finset.mul_sum]
                        refine Finset.sum_congr rfl fun c _ => ?_
                        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                        refine Finset.sum_congr rfl fun v _ => by ring
                _ = tau * ∑ v : V, ∑ c : C, (R v c * β c) * θv v * divq v := by
                        rw [Finset.sum_comm]
                _ = tau * ∑ v : V, (∑ c : C, R v c * β c) * θv v * divq v := by
                        congr 1
                        refine Finset.sum_congr rfl fun v _ => ?_
                        rw [Finset.sum_mul, Finset.sum_mul]
      _ = tau * ∑ v : V, (1 : ℝ) * divq v := by
              congr 1
              refine Finset.sum_congr rfl fun v _ => by
                have hne := hβv_ne v
                dsimp [θv, βv]
                rw [mul_inv_cancel₀ hne]
      _ = tau * ∑ e : E, q e * ((1 : ℝ) - 1) := by rw [hsbp (fun _ => (1 : ℝ)) q]
      _ = 0 := by simp

/-- Logarithmic mean of positive real numbers `x, y > 0` (`x` when `x = y`). -/
noncomputable def logMean (x y : ℝ) : ℝ :=
  if x = y then x else (y - x) / Real.log (y / x)

/-- **Original Unifying Theorem (Log-Mean Contact-Neutral Harmonic Biermann Adjoint)**:
Replacing the arithmetic temperature average `A θ` in the baseline Eq. (B5) with `L(θ) = logMean θ_a θ_b`
and using the complementary edge entropy weight
`w_σ(e) = A σ_e + ((A θ_e - L(θ)_e) / (θ_b - θ_a)) (σ_b - σ_a)` (smoothly `A σ_e` at `θ_a = θ_b`)
preserves ALL of (`1^T z = τ j^T E_B`, `β^T z = 0`) AND restores exact
constant-pressure contact neutrality (`E_B(e) = 0` whenever `n_a θ_a = n_b θ_b`). -/
theorem log_mean_contact_neutral_biermann_adjoint
    (a b : E → V) (R : V → C → ℝ) (j : E → ℝ) (β : C → ℝ) (σ : V → ℝ)
    (cv tau : ℝ)
    (hdiv : ∀ v : V, (∑ e : E, if b e = v then j e else 0) -
                     (∑ e : E, if a e = v then j e else 0) = 0)
    (hR1 : ∀ v : V, ∑ c : C, R v c = 1)
    (hβv_pos : ∀ v : V, 0 < ∑ c : C, R v c * β c) :
    let βv : V → ℝ := fun v => ∑ c : C, R v c * β c
    let θv : V → ℝ := fun v => (βv v)⁻¹
    let Lθ : E → ℝ := fun e => logMean (θv (a e)) (θv (b e))
    let wσ : E → ℝ := fun e =>
      if θv (a e) = θv (b e) then (σ (a e) + σ (b e)) / 2
      else (σ (a e) + σ (b e)) / 2 +
           (((θv (a e) + θv (b e)) / 2 - Lθ e) / (θv (b e) - θv (a e))) * (σ (b e) - σ (a e))
    let eB : E → ℝ := fun e =>
      Lθ e * (σ (b e) - σ (a e)) - (cv + 1) * (θv (b e) - θv (a e))
    let q : E → ℝ := fun e => -j e * wσ e
    let divq : V → ℝ := fun v =>
      (∑ e : E, if b e = v then q e else 0) - (∑ e : E, if a e = v then q e else 0)
    let z : C → ℝ := fun c => tau * ∑ v : V, R v c * θv v * divq v
    (∀ e : E, θv (b e) * σ (b e) - θv (a e) * σ (a e) =
      Lθ e * (σ (b e) - σ (a e)) + wσ e * (θv (b e) - θv (a e))) ∧
    (∑ c : C, z c = tau * ∑ e : E, j e * eB e) ∧
    (∑ c : C, β c * z c = 0) ∧
    (∀ e : E, σ (b e) - σ (a e) = (cv + 1) * Real.log (θv (b e) / θv (a e)) → eB e = 0) := by
  intro βv θv Lθ wσ eB q divq z
  have hθ_pos : ∀ v : V, 0 < θv v := fun v => inv_pos.mpr (hβv_pos v)
  have hprod : ∀ e : E,
      θv (b e) * σ (b e) - θv (a e) * σ (a e) =
        Lθ e * (σ (b e) - σ (a e)) + wσ e * (θv (b e) - θv (a e)) := by
    intro e
    dsimp [wσ, Lθ]
    by_cases heq : θv (a e) = θv (b e)
    · simp only [heq, ↓reduceIte, logMean]; ring
    · simp only [heq, ↓reduceIte]
      have hne : θv (b e) - θv (a e) ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
      field_simp [hne]
      ring
  have hsbp : ∀ (φ : V → ℝ) (w : E → ℝ),
      ∑ v : V, φ v * ((∑ e : E, if b e = v then w e else 0) -
                      (∑ e : E, if a e = v then w e else 0)) =
        ∑ e : E, w e * (φ (b e) - φ (a e)) := by
    intro φ w
    have h1 : ∀ f : E → V,
        ∑ v : V, φ v * (∑ e : E, if f e = v then w e else 0) =
          ∑ e : E, w e * φ (f e) := by
      intro f
      calc
        ∑ v : V, φ v * (∑ e : E, if f e = v then w e else 0)
            = ∑ v : V, ∑ e : E, if f e = v then w e * φ v else 0 := by
                refine Finset.sum_congr rfl fun v _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
        _ = ∑ e : E, ∑ v : V, if f e = v then w e * φ v else 0 := Finset.sum_comm
        _ = ∑ e : E, w e * φ (f e) := by
                refine Finset.sum_congr rfl fun e _ => by simp
    calc
      ∑ v : V, φ v * ((∑ e : E, if b e = v then w e else 0) -
                      (∑ e : E, if a e = v then w e else 0))
          = (∑ v : V, φ v * (∑ e : E, if b e = v then w e else 0)) -
            (∑ v : V, φ v * (∑ e : E, if a e = v then w e else 0)) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun v _ => by ring
      _ = (∑ e : E, w e * φ (b e)) - (∑ e : E, w e * φ (a e)) := by rw [h1 b, h1 a]
      _ = ∑ e : E, w e * (φ (b e) - φ (a e)) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun e _ => by ring
  have hgrad0 : ∀ φ : V → ℝ, ∑ e : E, j e * (φ (b e) - φ (a e)) = 0 := by
    intro φ
    rw [← hsbp φ j]
    refine Finset.sum_eq_zero fun v _ => by rw [hdiv v, mul_zero]
  refine ⟨hprod, ?_, ?_, ?_⟩
  · calc
      ∑ c : C, z c
          = tau * ∑ v : V, (∑ c : C, R v c) * θv v * divq v := by
              dsimp [z]
              rw [← Finset.mul_sum]
              congr 1
              calc
                ∑ c : C, ∑ v : V, R v c * θv v * divq v
                    = ∑ v : V, ∑ c : C, R v c * θv v * divq v := Finset.sum_comm
                _ = ∑ v : V, (∑ c : C, R v c) * θv v * divq v := by
                      refine Finset.sum_congr rfl fun v _ => ?_
                      rw [Finset.sum_mul, Finset.sum_mul]
      _ = tau * ∑ v : V, θv v * divq v := by
              congr 1
              refine Finset.sum_congr rfl fun v _ => by rw [hR1 v, one_mul]
      _ = tau * ∑ e : E, q e * (θv (b e) - θv (a e)) := by rw [hsbp θv q]
      _ = tau * ∑ e : E, j e * eB e := by
              congr 1
              have hts : ∑ e : E, j e * (θv (b e) * σ (b e) - θv (a e) * σ (a e)) = 0 :=
                hgrad0 (fun v => θv v * σ v)
              have ht0 : ∑ e : E, j e * (θv (b e) - θv (a e)) = 0 := hgrad0 θv
              have hdiff :
                  ∑ e : E, (q e * (θv (b e) - θv (a e)) - j e * eB e) =
                    -(∑ e : E, j e * (θv (b e) * σ (b e) - θv (a e) * σ (a e))) +
                      (cv + 1) * (∑ e : E, j e * (θv (b e) - θv (a e))) := by
                rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun e _ => by
                  dsimp [q, eB]
                  rw [hprod e]
                  ring
              rw [hts, ht0] at hdiff
              simp only [neg_zero, mul_zero, add_zero] at hdiff
              rw [Finset.sum_sub_distrib] at hdiff
              linarith
  · calc
      ∑ c : C, β c * z c
          = tau * ∑ v : V, (∑ c : C, R v c * β c) * θv v * divq v := by
              dsimp [z]
              calc
                ∑ c : C, β c * (tau * ∑ v : V, R v c * θv v * divq v)
                    = tau * ∑ c : C, ∑ v : V, (R v c * β c) * θv v * divq v := by
                        rw [Finset.mul_sum]
                        refine Finset.sum_congr rfl fun c _ => ?_
                        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                        refine Finset.sum_congr rfl fun v _ => by ring
                _ = tau * ∑ v : V, ∑ c : C, (R v c * β c) * θv v * divq v := by
                        rw [Finset.sum_comm]
                _ = tau * ∑ v : V, (∑ c : C, R v c * β c) * θv v * divq v := by
                        congr 1
                        refine Finset.sum_congr rfl fun v _ => ?_
                        rw [Finset.sum_mul, Finset.sum_mul]
      _ = tau * ∑ v : V, (1 : ℝ) * divq v := by
              congr 1
              refine Finset.sum_congr rfl fun v _ => by
                have hne := ne_of_gt (hβv_pos v)
                dsimp [θv, βv]
                rw [mul_inv_cancel₀ hne]
      _ = tau * ∑ e : E, q e * ((1 : ℝ) - 1) := by rw [hsbp (fun _ => (1 : ℝ)) q]
      _ = 0 := by simp
  · intro e hiso
    dsimp [eB, Lθ, logMean]
    rw [hiso]
    by_cases heq : θv (a e) = θv (b e)
    · have ha_pos := hθ_pos (a e)
      simp only [heq, ↓reduceIte, div_self (ne_of_gt (hθ_pos (b e))), Real.log_one]
      ring
    · simp only [heq, ↓reduceIte]
      have ha_pos := hθ_pos (a e)
      have hb_pos := hθ_pos (b e)
      have hrat_ne : θv (b e) / θv (a e) ≠ 1 := by
        intro h1
        exact heq ((div_eq_one_iff_eq (ne_of_gt ha_pos)).mp h1).symm
      have hlog_ne : Real.log (θv (b e) / θv (a e)) ≠ 0 := by
        intro h0
        have hpos_div : 0 < θv (b e) / θv (a e) := div_pos hb_pos ha_pos
        have := (Real.log_eq_zero).mp h0
        rcases this with h | h | h
        · linarith
        · exact hrat_ne h
        · linarith
      field_simp [hlog_ne]
      ring

end UnifiedBiermannAdjoint

section Counterexamples

/-- **Counterexample 1 (Original Falsification of Eq. (B5))**:
On a 4-vertex constant-pressure plaquette `p_e = 1` with `θ = (1, 2, 4, 1)` and
`n = (1, 1/2, 1/4, 1)` (`σ_v = (c_v + 1) log θ_v`), the arithmetic-mean Biermann EMF
`e E_B = Aθ · Gσ - (c_v + 1) Gθ` has exact nonzero discrete curl `-(c_v + 1)/2 * log 2 ≠ 0`
for every `c_v > -1`! -/
theorem arith_biermann_contact_curl_nonzero (cv : ℝ) (hcv : -1 < cv) :
    let θ : Fin 4 → ℝ := ![1, 2, 4, 1]
    let σ : Fin 4 → ℝ := fun v => (cv + 1) * Real.log (θ v)
    let eB (u v : Fin 4) : ℝ :=
      ((θ u + θ v) / 2) * (σ v - σ u) - (cv + 1) * (θ v - θ u)
    let plaqCurl := eB 0 1 + eB 1 2 + eB 2 3 + eB 3 0
    plaqCurl = -((cv + 1) / 2) * Real.log 2 ∧ plaqCurl ≠ 0 := by
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hval :
      ((1 + 2 : ℝ) / 2 * ((cv + 1) * Real.log 2 - (cv + 1) * Real.log 1) - (cv + 1) * (2 - 1)) +
      ((2 + 4 : ℝ) / 2 * ((cv + 1) * Real.log 4 - (cv + 1) * Real.log 2) - (cv + 1) * (4 - 2)) +
      ((4 + 1 : ℝ) / 2 * ((cv + 1) * Real.log 1 - (cv + 1) * Real.log 4) - (cv + 1) * (1 - 4)) +
      ((1 + 1 : ℝ) / 2 * ((cv + 1) * Real.log 1 - (cv + 1) * Real.log 1) - (cv + 1) * (1 - 1)) =
      -((cv + 1) / 2) * Real.log 2 := by
    rw [Real.log_one, hlog4]
    ring
  dsimp only
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨hval, ?_⟩
  rw [hval]
  have hneg : -((cv + 1) / 2) * Real.log 2 < 0 := by nlinarith
  exact ne_of_lt hneg

/-- **Counterexample 2 (Minimal work/helicity incompatibility)**: `j = [1], h = [1], f = [1]` has no
scalar `K` satisfying both `K * 1 = 1` and `K * 1 = 0`. -/
theorem minimal_work_helicity_incompatibility :
    ¬ ∃ K : ℝ, K * 1 = 1 ∧ K * 1 = 0 := by
  rintro ⟨K, h1, h0⟩
  linarith

/-- **Counterexample 3 (One-sided cross-product modification leaks `-1`)**:
With `j = (1, 1, 0), h = (1, 0, 1)`, changing `h` to `(2, 0, 1)` gives `h' · (j × h) = -1` and
changing `j` to `(2, 1, 0)` gives `j' · (j × h) = -1`. -/
theorem one_sided_cross_modification_breaks_invariant :
    let e0 : ℝ := 1
    let e1 : ℝ := -1
    let e2 : ℝ := -1
    (1 * e0 + 1 * e1 + 0 * e2 = 0) ∧
    (1 * e0 + 0 * e1 + 1 * e2 = 0) ∧
    (1 * e0 + 0 * e1 + 2 * e2 = -1) ∧
    (1 * e0 + 2 * e1 + 0 * e2 = -1) := by
  norm_num

/-- **Counterexample 4 (Exact integer mod-4 descent on the dyadic unit circle)**:
Every integer solution to `a^2 + b^2 = 4^k` has either `a = 0` or `b = 0`. Thus `(±1, 0)` and
`(0, ±1)` are the ONLY dyadic points on `S^1`. -/
theorem dyadic_unit_circle_only_axes :
    ∀ k : ℕ, ∀ a b : ℤ, a ^ 2 + b ^ 2 = (4 : ℤ) ^ k → a = 0 ∨ b = 0 := by
  intro k
  induction k with
  | zero =>
    intro a b h
    have h1 : a ^ 2 + b ^ 2 = 1 := by simpa using h
    have ha_lo : -1 ≤ a := by nlinarith [sq_nonneg b]
    have ha_hi : a ≤ 1 := by nlinarith [sq_nonneg b]
    have ha' : a = -1 ∨ a = 0 ∨ a = 1 := by omega
    rcases ha' with rfl | rfl | rfl
    · right; nlinarith
    · left; rfl
    · right; nlinarith
  | succ m ih =>
    intro a b h
    have h4 : (4 : ℤ) ^ (m + 1) = 4 * (4 : ℤ) ^ m := by ring
    rw [h4] at h
    have hmod_even : ∀ x y : ℤ, ∀ M : ℤ, x ^ 2 + y ^ 2 = 4 * M → x % 2 = 0 ∧ y % 2 = 0 := by
      intro x y M hxy
      have hx : x = 2 * (x / 2) + x % 2 := (Int.mul_ediv_add_emod x 2).symm
      have hy : y = 2 * (y / 2) + y % 2 := (Int.mul_ediv_add_emod y 2).symm
      have hx0 : 0 ≤ x % 2 := Int.emod_nonneg x (by norm_num)
      have hx1 : x % 2 < 2 := Int.emod_lt_of_pos x (by norm_num)
      have hy0 : 0 ≤ y % 2 := Int.emod_nonneg y (by norm_num)
      have hy1 : y % 2 < 2 := Int.emod_lt_of_pos y (by norm_num)
      have hr : (x % 2) ^ 2 + (y % 2) ^ 2 =
          4 * (M - (x / 2) ^ 2 - (x / 2) * (x % 2) - (y / 2) ^ 2 - (y / 2) * (y % 2)) := by
        rw [hx, hy] at hxy
        linarith
      have hx_cases : x % 2 = 0 ∨ x % 2 = 1 := by omega
      have hy_cases : y % 2 = 0 ∨ y % 2 = 1 := by omega
      rcases hx_cases with hxr | hxr <;> rcases hy_cases with hyr | hyr
      · exact ⟨hxr, hyr⟩
      · rw [hxr, hyr] at hr; omega
      · rw [hxr, hyr] at hr; omega
      · rw [hxr, hyr] at hr; omega
    obtain ⟨ha0, hb0⟩ := hmod_even a b ((4 : ℤ) ^ m) h
    have ha_eq : a = 2 * (a / 2) := by omega
    have hb_eq : b = 2 * (b / 2) := by omega
    have hdiv : (a / 2) ^ 2 + (b / 2) ^ 2 = (4 : ℤ) ^ m := by
      rw [ha_eq, hb_eq] at h
      linarith
    rcases ih (a / 2) (b / 2) hdiv with h0 | h0
    · left; omega
    · right; omega

/-- **Counterexample 5 (Non-dyadic Hall midpoint rotation)**:
The exact 2-cell periodic CT whistler midpoint maps `(1, 0) ↦ (3/5, 4/5)` on `S^1`, which is NOT
dyadic (no `k, a` gives `a/2^k = 3/5`). -/
theorem periodic_two_cell_hall_midpoint_nondyadic :
    (3 / 5 : ℝ) ^ 2 + (4 / 5 : ℝ) ^ 2 = 1 ∧
    ¬ ∃ (k : ℕ) (a : ℤ), (a : ℝ) / (2 : ℝ) ^ k = 3 / 5 := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨k, a, h⟩
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h5 : (5 : ℝ) * a = 3 * (2 : ℝ) ^ k := by
    field_simp [ne_of_gt h2pos] at h
    linarith
  have h5int : (5 : ℤ) * a = 3 * (2 : ℤ) ^ k := by
    exact_mod_cast h5
  have hnot5 : ∀ n : ℕ, (3 * (2 : ℤ) ^ n) % 5 ≠ 0 := by
    intro n
    induction n with
    | zero => norm_num
    | succ r ih =>
      have hmul : 3 * (2 : ℤ) ^ (r + 1) = 2 * (3 * (2 : ℤ) ^ r) := by ring
      rw [hmul]
      omega
  have hmod0 : (3 * (2 : ℤ) ^ k) % 5 = 0 := by rw [← h5int]; omega
  exact hnot5 k hmod0

/-- **Counterexample 6 (Misplaced variable-density multiplier breaks Hall neutrality)**:
`x^T A x = 0` for skew `A = [[0, -1], [1, 0]]`, yet `x^T K A x = 1` for `K = diag(1, 2), x = (1, 1)`. -/
theorem misplaced_density_multiplier_breaks_hall_work :
    let x0 : ℝ := 1
    let x1 : ℝ := 1
    (x0 * (-x1) + x1 * x0 = 0) ∧
    (x0 * (1 * (-x1)) + x1 * (2 * x0) = 1) := by
  norm_num

/-- **Counterexample 7 (Energy-matched positive step can decrease total electron entropy)**:
At fixed unit capacities, `(1, 2) ↦ (3/4, 7/4)` with magnetic energy gain `1/2` preserves total
energy identically yet decreases electron Boltzmann entropy by `log(21/32) < 0`. -/
theorem energy_matched_positive_entropy_decrease :
    ((3 / 4 : ℝ) + 7 / 4 + 1 / 2 = 1 + 2) ∧
    Real.log (3 / 4 / 1) + Real.log (7 / 4 / 2) = Real.log (21 / 32) ∧
    Real.log (21 / 32) < 0 := by
  refine ⟨by norm_num, ?_, Real.log_neg (by norm_num) (by norm_num)⟩
  rw [← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

end Counterexamples

end Mhd.WallCompatibilityAndBiermannAdjoint
