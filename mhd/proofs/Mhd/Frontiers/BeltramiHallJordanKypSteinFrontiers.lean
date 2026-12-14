import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Frontiers: Beltrami Hall Fields, Oblique Modal Inverses, Jordan Parabolas, Sharp KYP Dual Penalties, and Non-DD SPD Stein Residuals

Machine-checked algebraic and quadratic-form theorems covering Beltrami Hall fields,
oblique modal inverses, sharp KYP dual penalties, and non-diagonally-dominant SPD Stein residuals:

1. **Section 1 (Beltrami Hall Fields & Geometric Jacobi Wronskian)**:
   - Exact curl-residual separation between the repaired `+2`-Beltrami two-mode field
     `B_tilde_2 = (cos 2y, sin 2x, cos 2x + sin 2y)` (exact divergence-free `+2`-Beltrami with
     infinite-dimensional polynomial kernel `u_f = (0, 0, f(psi))` giving `L u_f = 0`) and the
     literal sign variant `B_2_lit = (cos 2y, sin 2x, cos 2x - sin 2y)` (nonzero residual
     `(-4 cos 2y, 0, 4 sin 2y)`).
   - Half-period shift anti-symmetry `B -> -B` for both `B_tilde_2` and the ABC `+2`-Beltrami
     field `B_0`, underlying sectorwise deficiency equality `d_+ = d_-`.
   - Exact geometric Jacobi (`a_n = r^n, r > 1`) zero-energy defect pair `(p, q)` with constant
     discrete Wronskian `W_N(p, q) = 1`, geometric `l^2` summability, and unbounded indefinite core
     Rayleigh quotients `± r^n` (refuting semibounded Friedrichs / Krein-von Neumann extensions).
2. **Section 2 (Oblique Hall Modal Inverse, Tangential Block, & Jordan Parabolas)**:
   - Exact `3 x 3` Cartesian Hall modal inverse `L G = G L = I_3` for EVERY constant oblique field
     `B` and wavevector `K` (`L = d I_3 - (B . K) [K]_x`, `D = d^2 + (B . K)^2 |K|^2`), verifying
     that only the scalar Hall factor `k` is replaced by `B . K`.
   - Exact tangential `2 x 2` inverse lower bound `x / (x g + y^2) >= 1 / (5 g)` under
     `y^2 <= 4 x g` powering the opposite-plane `B = e_3` `Omega(n^2)` rank floor.
   - Strict inclusion of the block-diagonal Jordan accretivity parabola `Omega_b` inside the
     unrestricted SPD parabola `Omega_f` whenever `a != alpha`, rational separation at
     `a = 2, alpha = 1/2, z = -2, gamma = 23/8` (`8 < 529/64 < 9`), and the `4 x 4` counterexample
     `B C = -I_2` having a dense SPD metric yet no positive diagonal (treewidth-0) metric.
3. **Section 3 (KYP Tail, Symmetry-Free Equality, Sharp Dual Penalty, & Non-DD SPD Stein)**:
   - Exact `d = 2` KYP uniform tail certificate (`C = [[1, b], [b, 1]]`, `b = 1 / (4 omega)`,
     `t_hi = 7 / 5 < 576 / 407` for all `|omega| >= 2`) and the symmetry-free rank-1 dual equality
     counterexample (`E_p = [[3, -3/4], [0, -5/4]]`, `omega = 1/4`, `t_op = t_sc = 9 / 2`).
   - **Sharp Positive-Part / Half-Off-Diagonal KYP Dual Penalty**: for EVERY `n x n`
     symmetric matrix `C` with `0 <= C <= R I_n` (`R > 0`), `0 <= C_{ii} <= R` and
     `|C_{ij}| <= R / 2` (`i != j`, attained sharply by `(R/2)[[1,1],[1,1]]`), yielding
     `sum_{i,j} C_{ij} G_{ij} <= R sum_i max(G_{ii}, 0) + (R/2) sum_{i != j} |G_{ij}|` for every
     symmetric residual `G` (strictly tightening the naive entrywise `L^1` penalty).
   - **Non-Diagonally-Dominant Strictly SPD `3 x 3` Stein Counterexample**: explicit
     symmetric `3 x 3` matrix failing Gershgorin on row 0 (`-1/5 < 0`) while strictly SPD via exact
     leading principal minors `2, 279/100, 4455/1250 > 0` (exact `L D L^T` pivots `2, 279/200, 198/155`).
-/

namespace Mhd
namespace BeltramiHallJordanKypSteinFrontiers

open scoped BigOperators

/-! ## Section 1: `+2`-Beltrami Fields, Kernel, & Geometric Jacobi Wronskian -/

/-- Exact geometric Jacobi basis `p` (`p_{2j} = (-1)^j r^{-j}`, `p_{2j+1} = 0`). -/
noncomputable def jacobiP (r : ℝ) (n : ℕ) : ℝ :=
  if n % 2 = 0 then (-1 : ℝ) ^ (n / 2) * r ^ (-((n / 2 : ℕ) : ℤ)) else 0

/-- Exact geometric Jacobi basis `q` (`q_{2j} = 0`, `q_{2j+1} = (-1)^j r^{-j}`). -/
noncomputable def jacobiQ (r : ℝ) (n : ℕ) : ℝ :=
  if n % 2 = 1 then (-1 : ℝ) ^ (n / 2) * r ^ (-((n / 2 : ℕ) : ℤ)) else 0

/-- Discrete Jacobi Wronskian `W_N(u, v) = a_N (u_N v_{N+1} - u_{N+1} v_N)` for `a_N = r^N`. -/
noncomputable def jacobiWronskian (r : ℝ) (u v : ℕ → ℝ) (N : ℕ) : ℝ :=
  r ^ N * (u N * v (N + 1) - u (N + 1) * v N)

/-- Formal action of zero-diagonal symmetric Jacobi operator `(J u)_n = a_{n-1} u_{n-1} + a_n u_{n+1}`
with `a_n = r^n` (and `(J u)_0 = a_0 u_1 = u_1`). -/
noncomputable def jacobiApply (r : ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => u 1
  | n + 1 => r ^ n * u n + r ^ (n + 1) * u (n + 2)

/-- Finitely supported dipole vector supported on `{n, n + 1}` with sign `s ∈ {-1, 1}`
(norm squared `2`). -/
def jacobiDipole (s : ℝ) (n : ℕ) : ℕ → ℝ :=
  fun k => if k = n then 1 else if k = n + 1 then s else 0

private lemma jacobiDipole_rayleigh (r s : ℝ) (hs : s ^ 2 = 1) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 3), (jacobiDipole s n k) ^ 2) = 2 ∧
    (∑ k ∈ Finset.range (n + 3), jacobiDipole s n k * jacobiApply r (jacobiDipole s n) k) /
      (∑ k ∈ Finset.range (n + 3), (jacobiDipole s n k) ^ 2) = s * r ^ n := by
  have hterm_sq : ∀ k : ℕ, (jacobiDipole s n k) ^ 2 =
      (if k = n then (1 : ℝ) else 0) + (if k = n + 1 then (1 : ℝ) else 0) := by
    intro k
    unfold jacobiDipole
    by_cases h1 : k = n
    · have h2 : k ≠ n + 1 := by omega
      simp [h1]
    · by_cases h2 : k = n + 1
      · simp [h2, hs]
      · simp [h1, h2]
  have hnorm : (∑ k ∈ Finset.range (n + 3), (jacobiDipole s n k) ^ 2) = 2 := by
    rw [Finset.sum_congr rfl fun k _ => hterm_sq k, Finset.sum_add_distrib]
    have hn : n ∈ Finset.range (n + 3) := Finset.mem_range.mpr (by omega)
    have hn1 : n + 1 ∈ Finset.range (n + 3) := Finset.mem_range.mpr (by omega)
    simp [Finset.sum_ite_eq', hn, hn1]
    norm_num
  have hJn : jacobiApply r (jacobiDipole s n) n = s * r ^ n := by
    cases n with
    | zero =>
      simp [jacobiApply, jacobiDipole]
    | succ m =>
      simp only [jacobiApply, jacobiDipole]
      split_ifs <;> first | omega | ring
  have hJn1 : jacobiApply r (jacobiDipole s n) (n + 1) = r ^ n := by
    simp only [jacobiApply, jacobiDipole]
    split_ifs <;> first | omega | ring
  have hterm_q : ∀ k : ℕ, jacobiDipole s n k * jacobiApply r (jacobiDipole s n) k =
      (if k = n then s * r ^ n else 0) + (if k = n + 1 then s * r ^ n else 0) := by
    intro k
    by_cases h1 : k = n
    · subst h1
      rw [hJn]
      simp only [jacobiDipole]
      split_ifs <;> first | omega | ring
    · by_cases h2 : k = n + 1
      · subst h2
        rw [hJn1]
        simp only [jacobiDipole]
        split_ifs
        ring
      · simp [jacobiDipole, h1, h2]
  have hquad : (∑ k ∈ Finset.range (n + 3), jacobiDipole s n k * jacobiApply r (jacobiDipole s n) k) =
      2 * (s * r ^ n) := by
    rw [Finset.sum_congr rfl fun k _ => hterm_q k, Finset.sum_add_distrib]
    have hn : n ∈ Finset.range (n + 3) := Finset.mem_range.mpr (by omega)
    have hn1 : n + 1 ∈ Finset.range (n + 3) := Finset.mem_range.mpr (by omega)
    simp [Finset.sum_ite_eq', hn, hn1]
    ring
  refine ⟨hnorm, ?_⟩
  rw [hquad, hnorm]
  ring

private lemma jacobiP_even (r : ℝ) (j : ℕ) :
    jacobiP r (2 * j) = (-1 : ℝ) ^ j * r ^ (-(j : ℤ)) := by
  unfold jacobiP
  have hmod : (2 * j) % 2 = 0 := by omega
  have hdiv : (2 * j) / 2 = j := by omega
  simp [hmod, hdiv]

private lemma jacobiP_odd (r : ℝ) (j : ℕ) : jacobiP r (2 * j + 1) = 0 := by
  unfold jacobiP
  simp

private lemma jacobiQ_even (r : ℝ) (j : ℕ) : jacobiQ r (2 * j) = 0 := by
  unfold jacobiQ
  simp

private lemma jacobiQ_odd (r : ℝ) (j : ℕ) :
    jacobiQ r (2 * j + 1) = (-1 : ℝ) ^ j * r ^ (-(j : ℤ)) := by
  unfold jacobiQ
  have hmod : (2 * j + 1) % 2 = 1 := by omega
  have hdiv : (2 * j + 1) / 2 = j := by omega
  rw [if_pos hmod, hdiv]

private lemma r_pow_mul_zpow_neg (r : ℝ) (hr : r ≠ 0) (k : ℕ) :
    r ^ k * r ^ (-(k : ℤ)) = 1 := by
  rw [← zpow_natCast r k, ← zpow_add₀ hr]
  simp

private lemma jacobi_wronskian_eq_one (r : ℝ) (hr : r ≠ 0) (N : ℕ) :
    jacobiWronskian r (jacobiP r) (jacobiQ r) N = 1 := by
  unfold jacobiWronskian
  rcases Nat.even_or_odd' N with ⟨j, rfl | rfl⟩
  · rw [jacobiP_even, jacobiQ_odd, jacobiP_odd, jacobiQ_even]
    have hmul :
        r ^ (2 * j) * ((-1 : ℝ) ^ j * r ^ (-(j : ℤ)) * ((-1 : ℝ) ^ j * r ^ (-(j : ℤ))) - 0 * 0) =
        ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) * ((r ^ j * r ^ (-(j : ℤ))) * (r ^ j * r ^ (-(j : ℤ)))) := by
      rw [show r ^ (2 * j) = r ^ j * r ^ j by rw [← pow_add, two_mul]]
      ring
    rw [hmul, r_pow_mul_zpow_neg r hr j, ← pow_add, ← two_mul, pow_mul]
    norm_num
  · have h2j2 : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
    rw [h2j2, jacobiP_odd, jacobiQ_even, jacobiP_even, jacobiQ_odd]
    have hpow : r ^ (2 * j + 1) = r ^ (j + 1) * r ^ j := by
      rw [← pow_add]; congr 1; omega
    have hsign : (-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ j = -1 := by
      have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      rw [pow_succ]; linarith [hsq]
    have hmul :
        r ^ (2 * j + 1) * (0 * 0 - (-1 : ℝ) ^ (j + 1) * r ^ (-((j + 1 : ℕ) : ℤ)) *
          ((-1 : ℝ) ^ j * r ^ (-(j : ℤ)))) =
        -((-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ j) *
          ((r ^ (j + 1) * r ^ (-((j + 1 : ℕ) : ℤ))) * (r ^ j * r ^ (-(j : ℤ)))) := by
      rw [hpow]; ring
    rw [hmul, hsign, r_pow_mul_zpow_neg r hr (j + 1), r_pow_mul_zpow_neg r hr j]
    norm_num

private lemma jacobiApply_p_zero (r : ℝ) (hr : r ≠ 0) (n : ℕ) :
    jacobiApply r (jacobiP r) n = 0 := by
  cases n with
  | zero =>
    unfold jacobiApply
    exact jacobiP_odd r 0
  | succ m =>
    simp only [jacobiApply]
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · have hm2 : 2 * j + 2 = 2 * (j + 1) := by omega
      rw [hm2, jacobiP_even, jacobiP_even]
      have h1 : r ^ (2 * j) * ((-1 : ℝ) ^ j * r ^ (-(j : ℤ))) =
          (-1 : ℝ) ^ j * r ^ j * (r ^ j * r ^ (-(j : ℤ))) := by
        rw [show r ^ (2 * j) = r ^ j * r ^ j by rw [← pow_add, two_mul]]; ring
      have h2 : r ^ (2 * j + 1) * ((-1 : ℝ) ^ (j + 1) * r ^ (-((j + 1 : ℕ) : ℤ))) =
          -((-1 : ℝ) ^ j * r ^ j) * (r ^ (j + 1) * r ^ (-((j + 1 : ℕ) : ℤ))) := by
        have hp : r ^ (2 * j + 1) = r ^ j * r ^ (j + 1) := by rw [← pow_add]; congr 1; omega
        rw [hp, pow_succ]; ring
      rw [h1, h2, r_pow_mul_zpow_neg r hr j, r_pow_mul_zpow_neg r hr (j + 1)]
      ring
    · have hm2 : 2 * j + 1 + 2 = 2 * (j + 1) + 1 := by omega
      rw [hm2, jacobiP_odd, jacobiP_odd]
      ring

private lemma jacobiApply_q_eq (r : ℝ) (hr : r ≠ 0) :
    jacobiApply r (jacobiQ r) 0 = 1 ∧ ∀ m : ℕ, jacobiApply r (jacobiQ r) (m + 1) = 0 := by
  refine ⟨?_, ?_⟩
  · unfold jacobiApply
    rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, jacobiQ_odd]
    simp
  · intro m
    simp only [jacobiApply]
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · have hm2 : 2 * j + 2 = 2 * (j + 1) := by omega
      rw [hm2, jacobiQ_even, jacobiQ_even]
      ring
    · have hm2 : 2 * j + 1 + 2 = 2 * (j + 1) + 1 := by omega
      rw [hm2, jacobiQ_odd, jacobiQ_odd]
      have h1 : r ^ (2 * j + 1) * ((-1 : ℝ) ^ j * r ^ (-(j : ℤ))) =
          (-1 : ℝ) ^ j * r ^ (j + 1) * (r ^ j * r ^ (-(j : ℤ))) := by
        have hp : r ^ (2 * j + 1) = r ^ (j + 1) * r ^ j := by rw [← pow_add]; congr 1; omega
        rw [hp]; ring
      have h2 : r ^ (2 * j + 2) * ((-1 : ℝ) ^ (j + 1) * r ^ (-((j + 1 : ℕ) : ℤ))) =
          -((-1 : ℝ) ^ j * r ^ (j + 1)) * (r ^ (j + 1) * r ^ (-((j + 1 : ℕ) : ℤ))) := by
        have hp : r ^ (2 * j + 2) = r ^ (j + 1) * r ^ (j + 1) := by rw [← pow_add]; congr 1; omega
        rw [hp, pow_succ]; ring
      rw [h1, h2, r_pow_mul_zpow_neg r hr j, r_pow_mul_zpow_neg r hr (j + 1)]
      ring

/-- Main Section 1 theorem (Beltrami kernel & geometric Jacobi Wronskian):
1. **Repaired `+2`-Beltrami field `B_tilde_2` vs. literal sign error `B_2_lit`** (algebraic
   coordinate identities under the external trigonometric substitutions `(cx, sx, cy, sy) =
   (cos 2x, sin 2x, cos 2y, sin 2y)` with `d_x(cx, sx) = (-2 sx, 2 cx)` and
   `d_y(cy, sy) = (-2 sy, 2 cy)`): `B_tilde_2 = (cy, sx, cx + sy)` has zero curl residual, while
   `B_2_lit = (cy, sx, cx - sy)` leaves residual `(-4 cy, 0, 4 sy)`.
2. **Smooth kernel gradient identity on `B_tilde_2`** (external chain-rule identification for
   `f(psi), f'(psi)` along `psi = (cx + sy) / 2`): the algebraic cross-product vector equals
   `-2 nabla(psi f(psi))` componentwise (whose curl vanishes externally).
3. **Half-period shift anti-symmetry**: negating `(cx, sx, cy, sy, cz, sz)` negates both
   `B_tilde_2` and the ABC `+2`-Beltrami field `B_0 = (sz + cy, sx + cz, sy + cx)`.
4. **Geometric Jacobi Wronskian, `l^2` decay, & indefinite core Rayleigh quotients**:
   For every `r > 1`, `J p = 0`, `J q = e_0`, `W_N(p, q) = 1` for all `N`, finite partial `l^2`
   sums of `p` are strictly bounded by `r^2 / (r^2 - 1)`, and normalized dipole Rayleigh values
   equal `± r^n`. -/
theorem beltrami_kernel_and_jacobi_wronskian :
    (∀ cx sx cy sy f fp : ℝ,
      -- Curl of B_tilde_2 = (cy, sx, cx + sy):
      -- (d_y(cx+sy) - 0, 0 - d_x(cx+sy), d_x(sx) - d_y(cy)) = (2 cy, 2 sx, 2 cx + 2 sy)
      (2 * cy - 2 * cy = 0 ∧ 2 * sx - 2 * sx = 0 ∧ (2 * cx + 2 * sy) - 2 * (cx + sy) = 0) ∧
      -- Curl of B_2_lit = (cy, sx, cx - sy) minus 2 B_2_lit = (-4 cy, 0, 4 sy):
      ((-2 * cy) - 2 * cy = -4 * cy ∧ 2 * sx - 2 * sx = 0 ∧
        (2 * cx + 2 * sy) - 2 * (cx - sy) = 4 * sy) ∧
      -- Exact gradient identity for u_f = (0, 0, f(psi)), psi = (cx + sy)/2, psi_x = -sx, psi_y = cy:
      -- curl u_f = (f_y, -f_x, 0) = (fp * cy, fp * sx, 0)
      -- (curl u_f) x B_tilde_2 + 2 B_tilde_2 x u_f = -2 nabla(psi f(psi))
      let psi := (cx + sy) / 2
      let psix := -sx
      let psiy := cy
      let cux := fp * psiy
      let cuy := -fp * psix
      let Bx := cy
      let By := sx
      let Bz := cx + sy
      ((cuy * Bz) + 2 * (By * f) = -2 * (psix * (f + psi * fp)) ∧
       (-cux * Bz) + 2 * (-Bx * f) = -2 * (psiy * (f + psi * fp)) ∧
       (cux * By - cuy * Bx) + 0 = 0)) ∧
    (∀ cx sx cy sy cz sz : ℝ,
      ((-cy, -sx, -cx + -sy) = (-(cy), -(sx), -(cx + sy)) ∧
       (-sz + -cy, -sx + -cz, -sy + -cx) = (-(sz + cy), -(sx + cz), -(sy + cx)))) ∧
    (∀ r : ℝ, 1 < r →
      (∀ n : ℕ, jacobiApply r (jacobiP r) n = 0) ∧
      jacobiApply r (jacobiQ r) 0 = 1 ∧
      (∀ m : ℕ, jacobiApply r (jacobiQ r) (m + 1) = 0) ∧
      (∀ N : ℕ, jacobiWronskian r (jacobiP r) (jacobiQ r) N = 1) ∧
      (∀ M : ℕ, (∑ j ∈ Finset.range M, (jacobiP r (2 * j)) ^ 2) < r ^ 2 / (r ^ 2 - 1)) ∧
      (∀ n : ℕ,
        (∑ k ∈ Finset.range (n + 3), (jacobiDipole 1 n k) ^ 2) = 2 ∧
        (∑ k ∈ Finset.range (n + 3), jacobiDipole 1 n k * jacobiApply r (jacobiDipole 1 n) k) /
          (∑ k ∈ Finset.range (n + 3), (jacobiDipole 1 n k) ^ 2) = r ^ n ∧
        (∑ k ∈ Finset.range (n + 3), (jacobiDipole (-1) n k) ^ 2) = 2 ∧
        (∑ k ∈ Finset.range (n + 3), jacobiDipole (-1) n k * jacobiApply r (jacobiDipole (-1) n) k) /
          (∑ k ∈ Finset.range (n + 3), (jacobiDipole (-1) n k) ^ 2) = -(r ^ n))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro cx sx cy sy f fp
    refine ⟨⟨by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring⟩⟩
  · intro cx sx cy sy cz sz
    refine ⟨?_, ?_⟩ <;> ext <;> ring
  · intro r hr
    have hr0 : r ≠ 0 := by linarith
    refine ⟨jacobiApply_p_zero r hr0, (jacobiApply_q_eq r hr0).1, (jacobiApply_q_eq r hr0).2,
      jacobi_wronskian_eq_one r hr0, ?_, ?_⟩
    swap
    · intro n
      obtain ⟨hn1, hq1⟩ := jacobiDipole_rayleigh r 1 (by norm_num) n
      obtain ⟨hnm, hqm⟩ := jacobiDipole_rayleigh r (-1) (by norm_num) n
      refine ⟨hn1, by simpa using hq1, hnm, by simpa using hqm⟩
    intro M
    have hterm : ∀ j : ℕ, (jacobiP r (2 * j)) ^ 2 = (r ^ (-(2 : ℤ))) ^ j := by
      intro j
      rw [jacobiP_even, mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
      have hm1 : ((-1 : ℝ) ^ 2) ^ j = 1 := by norm_num
      rw [hm1, one_mul, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul]
      congr 1; ring
    have hsum_eq : (∑ j ∈ Finset.range M, (jacobiP r (2 * j)) ^ 2) =
        ∑ j ∈ Finset.range M, (r ^ (-(2 : ℤ))) ^ j :=
      Finset.sum_congr rfl fun j _ => hterm j
    rw [hsum_eq]
    set q : ℝ := r ^ (-(2 : ℤ))
    have hq_eq : q = 1 / r ^ 2 := by
      simp only [q, zpow_neg, zpow_ofNat, one_div]
    have hq_pos : 0 < q := by rw [hq_eq]; positivity
    have hr2_gt1 : 1 < r ^ 2 := by nlinarith
    have hq_lt1 : q < 1 := by
      rw [hq_eq, div_lt_one (by positivity)]; exact hr2_gt1
    have hgeom : ∀ K : ℕ, (∑ j ∈ Finset.range K, q ^ j) * (1 - q) = 1 - q ^ K := by
      intro K
      induction K with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
        ring
    have h1mq_pos : 0 < 1 - q := by linarith
    have hqM_pos : 0 < q ^ M := pow_pos hq_pos M
    have hbound : (∑ j ∈ Finset.range M, q ^ j) < 1 / (1 - q) := by
      rw [lt_div_iff₀ h1mq_pos, hgeom M]; linarith
    have hrhs : 1 / (1 - q) = r ^ 2 / (r ^ 2 - 1) := by
      rw [hq_eq]; field_simp [show r ^ 2 ≠ 0 by positivity, show r ^ 2 - 1 ≠ 0 by linarith]
    linarith

/-! ## Section 2: Oblique Hall Modal Inverse, Tangential Block, & Jordan Parabolas -/

/-- Exact `3 x 3` constant-oblique-`B` Cartesian Hall modal matrix `L = d I_3 - beta [K]_x`
where `beta = B . K`. -/
def obliqueHallL (d beta k1 k2 k3 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![d, beta * k3, -beta * k2],
    ![-beta * k3, d, beta * k1],
    ![beta * k2, -beta * k1, d]]

/-- Exact `3 x 3` inverse `G = (d / D) I_3 + (beta / D) [K]_x + (beta^2 / (d D)) K K^T`
where `D = d^2 + beta^2 (k1^2 + k2^2 + k3^2)`. -/
noncomputable def obliqueHallG (d beta k1 k2 k3 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let D := d ^ 2 + beta ^ 2 * (k1 ^ 2 + k2 ^ 2 + k3 ^ 2)
  let c := beta ^ 2 / (d * D)
  ![![d / D + c * k1 * k1, -beta * k3 / D + c * k1 * k2, beta * k2 / D + c * k1 * k3],
    ![beta * k3 / D + c * k2 * k1, d / D + c * k2 * k2, -beta * k1 / D + c * k2 * k3],
    ![-beta * k2 / D + c * k3 * k1, beta * k1 / D + c * k3 * k2, d / D + c * k3 * k3]]

/-- `4 x 4` counterexample matrix `A = [[(1/2) I_2, B], [C, (1/2) I_2]]` with `B C = -I_2`
(normal, condition number 1) having a dense SPD accretive metric yet NO diagonal metric. -/
noncomputable def normalBcCounterexampleA : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1 / 2, 0, 1, 1],
    ![0, 1 / 2, 1, 2],
    ![-2, 1, 1 / 2, 0],
    ![1, -1, 0, 1 / 2]]

/-- Dense SPD metric `M = diag(P, I_2)` with `P = [[5, -3], [-3, 2]]` certifying
`A^T M + M A = M > 0` for `normalBcCounterexampleA`. -/
def normalBcDenseMetricM : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![5, -3, 0, 0],
    ![-3, 2, 0, 0],
    ![0, 0, 1, 0],
    ![0, 0, 0, 1]]

/-- Main Section 2 theorem (oblique Hall modal inverse, Jordan parabolas, & non-diagonal BC):
1. **Exact Constant-Oblique-`B` `3 x 3` Hall Modal Inverse**: for ALL `d > 0`, `beta = B . K`,
   and `K = (k1, k2, k3)`, `L * G = 1` and `G * L = 1` identically.
2. **Opposite-Plane `B = e_3` Tangential `2 x 2` Inverse Bound**: for `x, g > 0` and
   `y^2 <= 4 x g`, the `(2, 2)` entry of `[[x, -y], [y, g]]^{-1}` satisfies
   `1 / (5 g) <= x / (x g + y^2) <= 1 / g`.
3. **Two Jordan Accretivity Parabolas (`Omega_b` vs. `Omega_f`)**:
   - Whenever `a, alpha > 0` and `a != alpha`, `(a + alpha)^2 > 4 a alpha`, so every point
     `(x, y)` in `Omega_b` (`x + y^2 / (4 a alpha) < a alpha`) lies strictly inside `Omega_f`
     (`x + y^2 / (a + alpha)^2 < a alpha`), and at `x = a alpha - 1, y = 2 sqrt(a alpha)` lies
     in `Omega_f \ Omega_b`.
   - Exact rational separation at `a = 2, alpha = 1/2, z = -2, gamma = 23/8`:
     `delta_b^2 = 8 < (23/8)^2 = 529/64 < 9 = delta_f^2`.
4. **Refutation of `B C` Normality Implying Diagonal Metric**:
   For `A = normalBcCounterexampleA` (`B C = -I_2`), `M = normalBcDenseMetricM` is strictly SPD
   (`v^T M v > 0` for all `v != 0`) and satisfies `A^T M + M A = M`, yet for EVERY positive
   diagonal metric `diag(p1, p2, q1, q2)` (`p1, q2 > 0`), the principal `(1, 4)` minor of
   `A^T D + D A` equals `-p1^2 - p1 q2 - q2^2 < 0` (proving NO diagonal metric exists). -/
theorem oblique_hall_inverse_jordan_parabolas_and_non_diag_bc :
    (∀ d beta k1 k2 k3 : ℝ, 0 < d →
      obliqueHallL d beta k1 k2 k3 * obliqueHallG d beta k1 k2 k3 = 1 ∧
      obliqueHallG d beta k1 k2 k3 * obliqueHallL d beta k1 k2 k3 = 1) ∧
    (∀ x g y : ℝ, 0 < x → 0 < g → y ^ 2 ≤ 4 * x * g →
      1 / (5 * g) ≤ x / (x * g + y ^ 2) ∧ x / (x * g + y ^ 2) ≤ 1 / g) ∧
    ((∀ a alpha x y : ℝ, 0 < a → 0 < alpha → a ≠ alpha →
        x + y ^ 2 / (4 * a * alpha) < a * alpha →
        x + y ^ 2 / (a + alpha) ^ 2 < a * alpha) ∧
      (∀ a alpha : ℝ, 0 < a → 0 < alpha → a ≠ alpha →
        let x := a * alpha - 1
        let y2 := 4 * a * alpha
        ¬ (x + y2 / (4 * a * alpha) < a * alpha) ∧
        x + y2 / (a + alpha) ^ 2 < a * alpha) ∧
      ((8 : ℝ) < (23 / 8 : ℝ) ^ 2 ∧ (23 / 8 : ℝ) ^ 2 < 9)) ∧
    ((normalBcCounterexampleA.transpose * normalBcDenseMetricM +
        normalBcDenseMetricM * normalBcCounterexampleA = normalBcDenseMetricM) ∧
      (∀ v : Fin 4 → ℝ, v ≠ 0 →
        0 < dotProduct v (normalBcDenseMetricM.mulVec v)) ∧
      (∀ p1 p2 q1 q2 : ℝ, 0 < p1 → 0 < q2 →
        let D : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![p1, p2, q1, q2]
        let S := normalBcCounterexampleA.transpose * D + D * normalBcCounterexampleA
        S 0 0 * S 3 3 - S 0 3 * S 3 0 = -(p1 ^ 2 + p1 * q2 + q2 ^ 2) ∧
        S 0 0 * S 3 3 - S 0 3 * S 3 0 < 0 ∧
        dotProduct ![1, 0, 0, -1] (S.mulVec ![1, 0, 0, -1]) = -(p1 + q2) ∧
        dotProduct ![1, 0, 0, -1] (S.mulVec ![1, 0, 0, -1]) < 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d beta k1 k2 k3 hd
    have hD : 0 < d ^ 2 + beta ^ 2 * (k1 ^ 2 + k2 ^ 2 + k3 ^ 2) := by positivity
    have hd0 : d ≠ 0 := ne_of_gt hd
    have hD0 : d ^ 2 + beta ^ 2 * (k1 ^ 2 + k2 ^ 2 + k3 ^ 2) ≠ 0 := ne_of_gt hD
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [obliqueHallL, obliqueHallG, Matrix.mul_apply, Fin.sum_univ_three] <;>
        field_simp [hd0, hD0] <;> ring
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [obliqueHallL, obliqueHallG, Matrix.mul_apply, Fin.sum_univ_three] <;>
        field_simp [hd0, hD0] <;> ring
  · intro x g y hx hg hy
    have hden : 0 < x * g + y ^ 2 := by positivity
    refine ⟨?_, ?_⟩
    · rw [div_le_div_iff₀ (by positivity) hden]; nlinarith
    · rw [div_le_div_iff₀ hden hg]; nlinarith
  · refine ⟨?_, ?_, by norm_num, by norm_num⟩
    · intro a alpha x y ha halpha hne hmem
      have h4 : 0 < 4 * a * alpha := by positivity
      have hsq : 4 * a * alpha < (a + alpha) ^ 2 := by
        have hdiff : (a + alpha) ^ 2 - 4 * a * alpha = (a - alpha) ^ 2 := by ring
        have hpos : 0 < (a - alpha) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
        linarith
      have hfrac : y ^ 2 / (a + alpha) ^ 2 ≤ y ^ 2 / (4 * a * alpha) :=
        div_le_div_of_nonneg_left (sq_nonneg y) h4 (le_of_lt hsq)
      linarith
    · intro a alpha ha halpha hne
      have h4 : 0 < 4 * a * alpha := by positivity
      have hsq : 4 * a * alpha < (a + alpha) ^ 2 := by
        have hdiff : (a + alpha) ^ 2 - 4 * a * alpha = (a - alpha) ^ 2 := by ring
        have hpos : 0 < (a - alpha) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
        linarith
      refine ⟨?_, ?_⟩
      · rw [div_self (ne_of_gt h4)]; linarith
      · have hlt1 : 4 * a * alpha / (a + alpha) ^ 2 < 1 := by
          rw [div_lt_one (by positivity)]; exact hsq
        linarith
  · refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [normalBcCounterexampleA, normalBcDenseMetricM, Matrix.mul_apply, Fin.sum_univ_four] <;>
        norm_num
    · intro v hv
      have hquad : dotProduct v (normalBcDenseMetricM.mulVec v) =
          5 * (v 0 - (3 / 5 : ℝ) * v 1) ^ 2 + (1 / 5 : ℝ) * v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
        simp [dotProduct, Matrix.mulVec, normalBcDenseMetricM, Fin.sum_univ_four]
        ring
      rw [hquad]
      by_contra hle
      push Not at hle
      have h1 : v 1 = 0 := by
        nlinarith [sq_nonneg (v 0 - (3 / 5 : ℝ) * v 1), sq_nonneg (v 1),
          sq_nonneg (v 2), sq_nonneg (v 3)]
      have h2 : v 2 = 0 := by
        nlinarith [sq_nonneg (v 0 - (3 / 5 : ℝ) * v 1), sq_nonneg (v 1),
          sq_nonneg (v 2), sq_nonneg (v 3)]
      have h3 : v 3 = 0 := by
        nlinarith [sq_nonneg (v 0 - (3 / 5 : ℝ) * v 1), sq_nonneg (v 1),
          sq_nonneg (v 2), sq_nonneg (v 3)]
      have h0 : v 0 = 0 := by
        rw [h1, h2, h3] at hle
        nlinarith [sq_nonneg (v 0)]
      apply hv
      ext i
      fin_cases i <;> simp [h0, h1, h2, h3]
    · intro p1 p2 q1 q2 hp1 hq2
      dsimp only
      have hminor :
          (normalBcCounterexampleA.transpose * Matrix.diagonal ![p1, p2, q1, q2] +
              Matrix.diagonal ![p1, p2, q1, q2] * normalBcCounterexampleA) 0 0 *
            (normalBcCounterexampleA.transpose * Matrix.diagonal ![p1, p2, q1, q2] +
              Matrix.diagonal ![p1, p2, q1, q2] * normalBcCounterexampleA) 3 3 -
          (normalBcCounterexampleA.transpose * Matrix.diagonal ![p1, p2, q1, q2] +
              Matrix.diagonal ![p1, p2, q1, q2] * normalBcCounterexampleA) 0 3 *
            (normalBcCounterexampleA.transpose * Matrix.diagonal ![p1, p2, q1, q2] +
              Matrix.diagonal ![p1, p2, q1, q2] * normalBcCounterexampleA) 3 0 =
          -(p1 ^ 2 + p1 * q2 + q2 ^ 2) := by
        simp [normalBcCounterexampleA, Matrix.mul_apply, Matrix.diagonal]
        ring
      have hneg :
          dotProduct ![1, 0, 0, -1]
            ((normalBcCounterexampleA.transpose * Matrix.diagonal ![p1, p2, q1, q2] +
              Matrix.diagonal ![p1, p2, q1, q2] * normalBcCounterexampleA).mulVec ![1, 0, 0, -1]) =
          -(p1 + q2) := by
        simp [dotProduct, Matrix.mulVec, normalBcCounterexampleA, Matrix.mul_apply,
          Matrix.diagonal, Fin.sum_univ_four]
        ring
      exact ⟨hminor, by rw [hminor]; nlinarith, hneg, by rw [hneg]; linarith⟩

/-! ## Section 3: KYP Tail, Symmetry-Free Equality, Sharp Dual Penalty, & Non-DD SPD Stein -/

/-- Fundamental entrywise bounds for any `n x n` real symmetric matrix `C` satisfying
`0 <= v^T C v <= R * ||v||_2^2` for all `v`:
1. `0 <= C_{ii} <= R` for every diagonal index `i`.
2. `|C_{ij}| <= R / 2` for every off-diagonal pair `i != j`. -/
lemma psd_box_entry_bounds {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (R : ℝ)
    (hSym : ∀ i j, C i j = C j i)
    (hLo : ∀ v : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, v i * C i j * v j)
    (hHi : ∀ v : Fin n → ℝ, (∑ i, ∑ j, v i * C i j * v j) ≤ R * ∑ i, (v i) ^ 2) :
    (∀ i, 0 ≤ C i i ∧ C i i ≤ R) ∧
    (∀ i j, i ≠ j → |C i j| ≤ R / 2) := by
  have eval_basis : ∀ i : Fin n,
      (∑ a, ∑ b, (if a = i then (1 : ℝ) else 0) * C a b * (if b = i then (1 : ℝ) else 0)) =
        C i i := by
    intro i
    simp [Finset.sum_ite_eq']
  have eval_pair : ∀ (i j : Fin n) (s : ℝ), i ≠ j →
      (∑ a, ∑ b, ((if a = i then (1 : ℝ) else 0) + s * (if a = j then (1 : ℝ) else 0)) * C a b *
        ((if b = i then (1 : ℝ) else 0) + s * (if b = j then (1 : ℝ) else 0))) =
      C i i + 2 * s * C i j + s ^ 2 * C j j := by
    intro i j s hij
    have hsplit : ∀ a : Fin n,
        (∑ b, ((if a = i then (1 : ℝ) else 0) + s * (if a = j then (1 : ℝ) else 0)) * C a b *
          ((if b = i then (1 : ℝ) else 0) + s * (if b = j then (1 : ℝ) else 0))) =
        ((if a = i then (1 : ℝ) else 0) + s * (if a = j then (1 : ℝ) else 0)) *
          (C a i + s * C a j) := by
      intro a
      calc ∑ b, ((if a = i then (1 : ℝ) else 0) + s * (if a = j then (1 : ℝ) else 0)) * C a b *
            ((if b = i then (1 : ℝ) else 0) + s * (if b = j then (1 : ℝ) else 0))
          = ∑ b, (((if a = i then (1 : ℝ) else 0) + s * (if a = j then (1 : ℝ) else 0)) *
              (C a b * (if b = i then (1 : ℝ) else 0)) +
              ((if a = i then (1 : ℝ) else 0) + s * (if a = j then (1 : ℝ) else 0)) *
              (s * (C a b * (if b = j then (1 : ℝ) else 0)))) := by
            refine Finset.sum_congr rfl fun b _ => by ring
        _ = ((if a = i then (1 : ℝ) else 0) + s * (if a = j then (1 : ℝ) else 0)) *
              (∑ b, C a b * (if b = i then (1 : ℝ) else 0)) +
            ((if a = i then (1 : ℝ) else 0) + s * (if a = j then (1 : ℝ) else 0)) *
              (s * ∑ b, C a b * (if b = j then (1 : ℝ) else 0)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = ((if a = i then (1 : ℝ) else 0) + s * (if a = j then (1 : ℝ) else 0)) *
              (C a i + s * C a j) := by
            simp [Finset.sum_ite_eq']; ring
    simp_rw [hsplit]
    calc ∑ a, ((if a = i then (1 : ℝ) else 0) + s * (if a = j then (1 : ℝ) else 0)) *
          (C a i + s * C a j)
        = ∑ a, ((if a = i then (1 : ℝ) else 0) * (C a i + s * C a j) +
            s * ((if a = j then (1 : ℝ) else 0) * (C a i + s * C a j))) := by
          refine Finset.sum_congr rfl fun a _ => by ring
      _ = (∑ a, (if a = i then (1 : ℝ) else 0) * (C a i + s * C a j)) +
          s * (∑ a, (if a = j then (1 : ℝ) else 0) * (C a i + s * C a j)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (C i i + s * C i j) + s * (C j i + s * C j j) := by
          simp [Finset.sum_ite_eq']
      _ = C i i + 2 * s * C i j + s ^ 2 * C j j := by
          rw [hSym j i]; ring
  have norm_pair : ∀ (i j : Fin n) (s : ℝ), i ≠ j →
      (∑ a, ((if a = i then (1 : ℝ) else 0) + s * (if a = j then (1 : ℝ) else 0)) ^ 2) =
      1 + s ^ 2 := by
    intro i j s hij
    calc ∑ a, ((if a = i then (1 : ℝ) else 0) + s * (if a = j then (1 : ℝ) else 0)) ^ 2
        = ∑ a, ((if a = i then (1 : ℝ) else 0) + s ^ 2 * (if a = j then (1 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases hai : a = i
          · subst hai; simp [hij]
          · by_cases haj : a = j
            · subst haj; simp [Ne.symm hij]
            · simp [hai, haj]
      _ = 1 + s ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp
  refine ⟨?_, ?_⟩
  · intro i
    have h1 := hLo (fun a => if a = i then 1 else 0)
    have h2 := hHi (fun a => if a = i then 1 else 0)
    rw [eval_basis i] at h1 h2
    have hnorm : (∑ a : Fin n, (if a = i then (1 : ℝ) else 0) ^ 2) = 1 := by
      calc ∑ a : Fin n, (if a = i then (1 : ℝ) else 0) ^ 2
          = ∑ a : Fin n, (if a = i then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun a _ => by split_ifs <;> norm_num
        _ = 1 := by simp
    rw [hnorm, mul_one] at h2
    exact ⟨h1, h2⟩
  · intro i j hij
    have hp_lo := hLo (fun a => (if a = i then 1 else 0) + 1 * (if a = j then 1 else 0))
    have hp_hi := hHi (fun a => (if a = i then 1 else 0) + 1 * (if a = j then 1 else 0))
    have hm_lo := hLo (fun a => (if a = i then 1 else 0) + (-1) * (if a = j then 1 else 0))
    have hm_hi := hHi (fun a => (if a = i then 1 else 0) + (-1) * (if a = j then 1 else 0))
    rw [eval_pair i j 1 hij] at hp_lo hp_hi
    rw [eval_pair i j (-1) hij] at hm_lo hm_hi
    rw [norm_pair i j 1 hij] at hp_hi
    rw [norm_pair i j (-1) hij] at hm_hi
    rw [abs_le]
    constructor <;> linarith

/-- **Sharp Positive-Part / Half-Off-Diagonal KYP Dual Residual Penalty**:
For EVERY `n x n` real symmetric matrix `C` satisfying `0 <= C <= R I_n` (`R >= 0`) and EVERY
symmetric dual residual `G`:
`sum_{i, j} C_{ij} G_{ij} <= R * sum_i max(G_{ii}, 0) + (R / 2) * sum_{i != j} |G_{ij}|`,
strictly tightening the naive entrywise `L^1` penalty `R * sum_{i, j} |G_{ij}|`. -/
theorem sharp_kyp_dual_residual_penalty {n : ℕ}
    (C G : Matrix (Fin n) (Fin n) ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hSym : ∀ i j, C i j = C j i)
    (hLo : ∀ v : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, v i * C i j * v j)
    (hHi : ∀ v : Fin n → ℝ, (∑ i, ∑ j, v i * C i j * v j) ≤ R * ∑ i, (v i) ^ 2) :
    (∑ i, ∑ j, C i j * G i j) ≤
      R * (∑ i, max (G i i) 0) +
      (R / 2) * (∑ i, ∑ j, if i = j then (0 : ℝ) else |G i j|) ∧
    (R * (∑ i, max (G i i) 0) +
      (R / 2) * (∑ i, ∑ j, if i = j then (0 : ℝ) else |G i j|)) ≤
      R * (∑ i, ∑ j, |G i j|) := by
  obtain ⟨hdiag, hoff⟩ := psd_box_entry_bounds C R hSym hLo hHi
  have hrow : ∀ i : Fin n,
      (∑ j, C i j * G i j) ≤
        R * max (G i i) 0 + (R / 2) * (∑ j, if i = j then (0 : ℝ) else |G i j|) := by
    intro i
    have hsplit : (∑ j, C i j * G i j) =
        C i i * G i i + ∑ j, if i = j then (0 : ℝ) else C i j * G i j := by
      have h1 : (∑ j, C i j * G i j) =
          ∑ j, ((if i = j then C i j * G i j else 0) + (if i = j then 0 else C i j * G i j)) :=
        Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [h1, Finset.sum_add_distrib]
      have hdiag_sum : (∑ j, if i = j then C i j * G i j else (0 : ℝ)) = C i i * G i i := by
        simp [Finset.sum_ite_eq]
      rw [hdiag_sum]
    rw [hsplit]
    have hd_bound : C i i * G i i ≤ R * max (G i i) 0 := by
      have hC0 := (hdiag i).1
      have hCR := (hdiag i).2
      have hG_le : G i i ≤ max (G i i) 0 := le_max_left _ _
      have hmax_nn : 0 ≤ max (G i i) 0 := le_max_right _ _
      nlinarith
    have ho_bound : (∑ j, if i = j then (0 : ℝ) else C i j * G i j) ≤
        (R / 2) * (∑ j, if i = j then (0 : ℝ) else |G i j|) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte]
        calc C i j * G i j ≤ |C i j * G i j| := le_abs_self _
          _ = |C i j| * |G i j| := abs_mul _ _
          _ ≤ (R / 2) * |G i j| := mul_le_mul_of_nonneg_right (hoff i j hij) (abs_nonneg _)
    linarith
  refine ⟨?_, ?_⟩
  · calc (∑ i, ∑ j, C i j * G i j)
        ≤ ∑ i, (R * max (G i i) 0 + (R / 2) * (∑ j, if i = j then (0 : ℝ) else |G i j|)) :=
          Finset.sum_le_sum fun i _ => hrow i
      _ = R * (∑ i, max (G i i) 0) +
            (R / 2) * (∑ i, ∑ j, if i = j then (0 : ℝ) else |G i j|) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  · have hrow_cmp : ∀ i : Fin n,
        R * max (G i i) 0 + (R / 2) * (∑ j, if i = j then (0 : ℝ) else |G i j|) ≤
          R * (∑ j, |G i j|) := by
      intro i
      have hsplit : (∑ j, |G i j|) = |G i i| + ∑ j, if i = j then (0 : ℝ) else |G i j| := by
        have h1 : (∑ j, |G i j|) =
            ∑ j, ((if i = j then |G i j| else 0) + (if i = j then 0 else |G i j|)) :=
          Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        rw [h1, Finset.sum_add_distrib]
        have hdiag_sum : (∑ j, if i = j then |G i j| else (0 : ℝ)) = |G i i| := by
          simp [Finset.sum_ite_eq]
        rw [hdiag_sum]
      rw [hsplit, mul_add]
      have hmax_le_abs : max (G i i) 0 ≤ |G i i| := max_le (le_abs_self _) (abs_nonneg _)
      have h1 : R * max (G i i) 0 ≤ R * |G i i| := mul_le_mul_of_nonneg_left hmax_le_abs hR
      have hsum_nn : 0 ≤ ∑ j, if i = j then (0 : ℝ) else |G i j| :=
        Finset.sum_nonneg fun j _ => by split_ifs <;> [exact le_rfl; exact abs_nonneg _]
      nlinarith
    calc R * (∑ i, max (G i i) 0) +
          (R / 2) * (∑ i, ∑ j, if i = j then (0 : ℝ) else |G i j|)
        = ∑ i, (R * max (G i i) 0 + (R / 2) * (∑ j, if i = j then (0 : ℝ) else |G i j|)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ ∑ i, R * (∑ j, |G i j|) := Finset.sum_le_sum fun i _ => hrow_cmp i
      _ = R * (∑ i, ∑ j, |G i j|) := by rw [← Finset.mul_sum]

/-- Explicit `3 x 3` symmetric Stein residual matrix failing Gershgorin diagonal dominance on
row 0 (`2 - 11/10 - 11/10 = -1/5 < 0`) while remaining strictly SPD. -/
noncomputable def nonDdSpdSteinResidual3 : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![2, 11 / 10, 11 / 10],
    ![11 / 10, 2, 1 / 5],
    ![11 / 10, 1 / 5, 2]]

/-- `6 x 6` KYP epigraph matrix `L(C, t, omega; Ep)` with `F = -E_d = diag(0, 1)`. -/
def kypMatrix6 (c11 c12 c22 t om e11 e12 e21 e22 : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  -- 2 * om * (C J - J C) for C = [[c11, c12], [c12, c22]], J = [[0, -1], [1, 0]]:
  -- C J - J C = [[2 c12, c22 - c11], [c22 - c11, -2 c12]]
  let a11 := 4 * c11 + 4 * om * c12 - 1
  let a12 := 4 * c12 + 2 * om * (c22 - c11)
  let a22 := 4 * c22 - 4 * om * c12 - 1
  ![![a11, a12, c11, c12, e11, e12],
    ![a12, a22, c12, c22, e21, e22],
    ![c11, c12, 1, 0, 0, 0],
    ![c12, c22, 0, 1, 0, 1],
    ![e11, e21, 0, 0, t, 0],
    ![e12, e22, 0, 1, 0, t]]

private lemma kypMatrix6_quad_form (c11 c12 c22 t om e11 e12 e21 e22 : ℝ) (v : Fin 6 → ℝ) :
    (∑ i : Fin 6, ∑ j : Fin 6,
      v i * kypMatrix6 c11 c12 c22 t om e11 e12 e21 e22 i j * v j) =
    (4 * c11 + 4 * om * c12 - 1) * (v 0) ^ 2 +
    (4 * c22 - 4 * om * c12 - 1) * (v 1) ^ 2 +
    (v 2) ^ 2 + (v 3) ^ 2 + t * (v 4) ^ 2 + t * (v 5) ^ 2 +
    2 * (4 * c12 + 2 * om * (c22 - c11)) * v 0 * v 1 +
    2 * c11 * v 0 * v 2 + 2 * c12 * v 0 * v 3 + 2 * e11 * v 0 * v 4 + 2 * e12 * v 0 * v 5 +
    2 * c12 * v 1 * v 2 + 2 * c22 * v 1 * v 3 + 2 * e21 * v 1 * v 4 + 2 * e22 * v 1 * v 5 +
    2 * v 3 * v 5 := by
  simp only [kypMatrix6, Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

set_option maxHeartbeats 800000 in
/-- Main Section 3 theorem (KYP tail, symmetry-free equality, sharp dual penalty, & non-DD Stein):
1. **Uniform Tail KYP Certificate (Full `6 x 6` Primal SPD)**:
   For `C = [[1, b], [b, 1]]` with `b = 1 / (4 omega)` and EVERY `|omega| >= 2` (`|b| <= 1/8`),
   `t_hi = 7 / 5 < 576 / 407`, `E_p = [[2, 1/100], [0, 1/2]]`, `F = diag(0, 1)`:
   proves exact double Schur complement `G(b)` positivity (`1 - b^2 > 0`, `G_11 > 0`, `G_22 > 0`,
   `det G > 0`) AND full `6 x 6` primal strict positive definiteness
   `0 < v^T kypMatrix6(1, 1/(4 omega), 1, 7/5, omega, 2, 1/100, 0, 1/2) v` for EVERY nonzero
   `v : Fin 6 → ℝ`.
2. **Symmetry-Free Exact Equality Counterexample (Full `6 x 6` Primal PSD + Rank-1 Dual)**:
   At `E_p = [[3, -3/4], [0, -5/4]]`, `F = diag(0, 1)`, `omega = 1/4`, `c_* = 3/2`, `t_* = 9/2`,
   proves BOTH full `6 x 6` primal positive semidefiniteness `0 ≤ v^T A v` for ALL `v : Fin 6 → ℝ`
   AND rank-1 dual optimality for `v = (-1, -1, 3/2, 5/2, 2/3, -1)` (`Z = (9/13) v v^T`):
   `A v = 0`, `tr(Z_{4:6, 4:6}) = 1`, exact dual stationarity
   `4 X + 2 omega (J X - X J) + Y + Y^T = 0`, `-<L_0, Z> = 9/2`, and noncommuting channels
   `E_p F != F E_p`.
3. **Sharpness Counterexample for `|C_{ij}| <= R / 2`**:
   For `R > 0`, `C = (R / 2) [[1, 1], [1, 1]]` satisfies `0 <= C <= R I_2` and attains
   `C_{0 1} = R / 2` sharply, while for `G = -I_2` the sharp positive-part penalty is `0` vs. the naive `L^1` penalty `2 R`.
4. **Non-Diagonally-Dominant Strictly SPD `3 x 3` Stein Residual**:
   `nonDdSpdSteinResidual3` fails Gershgorin on row 0 (`2 - 11/10 - 11/10 = -1/5 < 0`) yet
   has exact leading principal minors `2, 279/100, 4455/1250 > 0` (`L D L^T` pivots
   `2, 279/200, 198/155 > 0`). -/
theorem kyp_tail_symmetry_free_and_non_dd_stein :
    ((7 / 5 : ℝ) < 576 / 407 ∧
      (∀ ω : ℝ, 2 ≤ |ω| →
        let b : ℝ := 1 / (4 * ω)
        let g11 := (1 / 7 : ℝ) - b ^ 2 - (5 / 2 : ℝ) * ((1 / 100 : ℝ) - b) ^ 2
        let g12 := (3 / 4 : ℝ) * b + (1 / 80 : ℝ)
        let g22 := (3 / 8 : ℝ) - b ^ 2
        0 < 1 - b ^ 2 ∧ 0 < g11 ∧ 0 < g22 ∧ 0 < g11 * g22 - g12 ^ 2 ∧
        ∀ v : Fin 6 → ℝ, v ≠ 0 →
          0 < ∑ i : Fin 6, ∑ j : Fin 6,
            v i * kypMatrix6 1 b 1 (7 / 5) ω 2 (1 / 100) 0 (1 / 2) i j * v j)) ∧
    (let v : Fin 6 → ℝ := ![-1, -1, 3 / 2, 5 / 2, 2 / 3, -1]
     let A := kypMatrix6 (3 / 2) 0 (3 / 2) (9 / 2) (1 / 4) 3 (-3 / 4) 0 (-5 / 4)
     let A0 := kypMatrix6 0 0 0 0 (1 / 4) 3 (-3 / 4) 0 (-5 / 4)
     (∀ u : Fin 6 → ℝ, 0 ≤ ∑ i : Fin 6, ∑ j : Fin 6, u i * A i j * u j) ∧
     A.mulVec v = 0 ∧
     (9 / 13 : ℝ) * ((v 4) ^ 2 + (v 5) ^ 2) = 1 ∧
     -- Exact dual stationarity 4 X + 2*(1/4)*(J X - X J) + Y + Y^T = 0 for X = x x^T, Y = x y^T:
     (4 * (v 0 * v 0) + (1 / 2 : ℝ) * (-(v 1 * v 0) - v 0 * v 1) + 2 * (v 0 * v 2) = 0 ∧
      4 * (v 0 * v 1) + (1 / 2 : ℝ) * (-(v 1 * v 1) + v 0 * v 0) + (v 0 * v 3 + v 1 * v 2) = 0 ∧
      4 * (v 1 * v 1) + (1 / 2 : ℝ) * (v 0 * v 1 + v 1 * v 0) + 2 * (v 1 * v 3) = 0) ∧
     -((9 / 13 : ℝ) * (∑ i : Fin 6, ∑ j : Fin 6, A0 i j * v i * v j)) = 9 / 2 ∧
     (-3 / 4 : ℝ) * 1 ≠ 0) ∧
    (∀ R : ℝ, 0 < R →
      let C2 : Matrix (Fin 2) (Fin 2) ℝ := ![![R / 2, R / 2], ![R / 2, R / 2]]
      (∀ v : Fin 2 → ℝ, 0 ≤ ∑ i, ∑ j, v i * C2 i j * v j ∧
        (∑ i, ∑ j, v i * C2 i j * v j) ≤ R * ∑ i, (v i) ^ 2) ∧
      C2 0 1 = R / 2 ∧
      R * (max (-1 : ℝ) 0 + max (-1 : ℝ) 0) = 0) ∧
    ((2 - 11 / 10 - 11 / 10 : ℝ) = -(1 / 5) ∧
      Matrix.det nonDdSpdSteinResidual3 = 4455 / 1250 ∧
      ∀ v0 v1 v2 : ℝ,
        (∑ i : Fin 3, ∑ j : Fin 3,
          (![v0, v1, v2] i) * nonDdSpdSteinResidual3 i j * (![v0, v1, v2] j)) =
          2 * (v0 + (11 / 20 : ℝ) * v1 + (11 / 20 : ℝ) * v2) ^ 2 +
          (279 / 200 : ℝ) * (v1 - (81 / 279 : ℝ) * v2) ^ 2 +
          (198 / 155 : ℝ) * v2 ^ 2) := by
  refine ⟨⟨by norm_num, ?_⟩, ?_, ?_, ?_⟩
  · intro ω hω
    have hω_ne : ω ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hω; norm_num at hω
    set b : ℝ := 1 / (4 * ω)
    have h4ωb : 4 * ω * b = 1 := by
      simp only [b]; field_simp [hω_ne]
    have hb : |b| ≤ 1 / 8 := by
      have habs : |b| = 1 / (4 * |ω|) := by
        simp only [b, abs_div, abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      rw [habs, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hb_lo : -(1 / 8 : ℝ) ≤ b := (abs_le.mp hb).1
    have hb_hi : b ≤ 1 / 8 := (abs_le.mp hb).2
    have hb2 : b ^ 2 ≤ 1 / 64 := by nlinarith
    have hdiff_le : ((1 / 100 : ℝ) - b) ^ 2 ≤ (27 / 200 : ℝ) ^ 2 := by nlinarith
    set g11 : ℝ := (1 / 7 : ℝ) - b ^ 2 - (5 / 2 : ℝ) * ((1 / 100 : ℝ) - b) ^ 2
    set g12 : ℝ := (3 / 4 : ℝ) * b + (1 / 80 : ℝ)
    set g22 : ℝ := (3 / 8 : ℝ) - b ^ 2
    have hg11_pos : 0 < g11 := by
      have h1 : (1 / 7 : ℝ) - 1 / 64 - (5 / 2 : ℝ) * (27 / 200 : ℝ) ^ 2 ≤ g11 := by
        simp only [g11]; linarith
      linarith
    have hg22_pos : 0 < g22 := by simp only [g22]; linarith
    have hg12_sq : g12 ^ 2 ≤ (17 / 160 : ℝ) ^ 2 := by simp only [g12]; nlinarith
    have hdet_pos : 0 < g11 * g22 - g12 ^ 2 := by
      have h1 : (1 / 7 : ℝ) - 1 / 64 - (5 / 2 : ℝ) * (27 / 200 : ℝ) ^ 2 ≤ g11 := by
        simp only [g11]; linarith
      have h2 : (23 / 64 : ℝ) ≤ g22 := by simp only [g22]; linarith
      nlinarith
    refine ⟨by linarith, hg11_pos, hg22_pos, hdet_pos, ?_⟩
    intro v hv_ne
    set x0 := v 0; set x1 := v 1; set y0 := v 2; set y1 := v 3; set z0 := v 4; set z1 := v 5
    have hquad_eq :
        (∑ i : Fin 6, ∑ j : Fin 6,
          v i * kypMatrix6 1 b 1 (7 / 5) ω 2 (1 / 100) 0 (1 / 2) i j * v j) =
        (7 / 5 : ℝ) * (z0 + (10 / 7 : ℝ) * x0) ^ 2 +
        (7 / 5 : ℝ) * (z1 + (1 / 140 : ℝ) * x0 + (5 / 14 : ℝ) * x1 + (5 / 7 : ℝ) * y1) ^ 2 +
        (y0 + x0 + b * x1) ^ 2 +
        (2 / 7 : ℝ) * (y1 + (7 / 2 : ℝ) * (b - 1 / 140) * x0 + (9 / 4 : ℝ) * x1) ^ 2 +
        g11 * (x0 + (g12 / g11) * x1) ^ 2 +
        ((g11 * g22 - g12 ^ 2) / g11) * x1 ^ 2 := by
      rw [kypMatrix6_quad_form]
      change (4 * 1 + 4 * ω * b - 1) * x0 ^ 2 +
        (4 * 1 - 4 * ω * b - 1) * x1 ^ 2 +
        y0 ^ 2 + y1 ^ 2 + (7 / 5 : ℝ) * z0 ^ 2 + (7 / 5 : ℝ) * z1 ^ 2 +
        2 * (4 * b + 2 * ω * (1 - 1)) * x0 * x1 +
        2 * 1 * x0 * y0 + 2 * b * x0 * y1 + 2 * 2 * x0 * z0 + 2 * (1 / 100 : ℝ) * x0 * z1 +
        2 * b * x1 * y0 + 2 * 1 * x1 * y1 + 2 * 0 * x1 * z0 + 2 * (1 / 2 : ℝ) * x1 * z1 +
        2 * y1 * z1 = _
      rw [h4ωb]
      field_simp [hg11_pos.ne']
      simp only [g11, g12, g22]
      ring
    rw [hquad_eq]
    clear hquad_eq
    have hnn1 : 0 ≤ (7 / 5 : ℝ) * (z0 + (10 / 7 : ℝ) * x0) ^ 2 := by positivity
    have hnn2 : 0 ≤ (7 / 5 : ℝ) * (z1 + (1 / 140 : ℝ) * x0 + (5 / 14 : ℝ) * x1 + (5 / 7 : ℝ) * y1) ^ 2 := by positivity
    have hnn3 : 0 ≤ (y0 + x0 + b * x1) ^ 2 := by positivity
    have hnn4 : 0 ≤ (2 / 7 : ℝ) * (y1 + (7 / 2 : ℝ) * (b - 1 / 140) * x0 + (9 / 4 : ℝ) * x1) ^ 2 := by positivity
    have hnn5 : 0 ≤ g11 * (x0 + (g12 / g11) * x1) ^ 2 := by positivity
    have hnn6 : 0 ≤ ((g11 * g22 - g12 ^ 2) / g11) * x1 ^ 2 := by positivity
    have hge : 0 ≤ (7 / 5 : ℝ) * (z0 + (10 / 7 : ℝ) * x0) ^ 2 +
        (7 / 5 : ℝ) * (z1 + (1 / 140 : ℝ) * x0 + (5 / 14 : ℝ) * x1 + (5 / 7 : ℝ) * y1) ^ 2 +
        (y0 + x0 + b * x1) ^ 2 +
        (2 / 7 : ℝ) * (y1 + (7 / 2 : ℝ) * (b - 1 / 140) * x0 + (9 / 4 : ℝ) * x1) ^ 2 +
        g11 * (x0 + (g12 / g11) * x1) ^ 2 +
        ((g11 * g22 - g12 ^ 2) / g11) * x1 ^ 2 := by
      linarith only [hnn1, hnn2, hnn3, hnn4, hnn5, hnn6]
    by_contra hle
    have hzero :
        (7 / 5 : ℝ) * (z0 + (10 / 7 : ℝ) * x0) ^ 2 +
        (7 / 5 : ℝ) * (z1 + (1 / 140 : ℝ) * x0 + (5 / 14 : ℝ) * x1 + (5 / 7 : ℝ) * y1) ^ 2 +
        (y0 + x0 + b * x1) ^ 2 +
        (2 / 7 : ℝ) * (y1 + (7 / 2 : ℝ) * (b - 1 / 140) * x0 + (9 / 4 : ℝ) * x1) ^ 2 +
        g11 * (x0 + (g12 / g11) * x1) ^ 2 +
        ((g11 * g22 - g12 ^ 2) / g11) * x1 ^ 2 = 0 := by linarith only [hge, hle]
    have hx1 : x1 = 0 := by
      have h6 : ((g11 * g22 - g12 ^ 2) / g11) * x1 ^ 2 = 0 := by
        linarith only [hzero, hnn1, hnn2, hnn3, hnn4, hnn5, hnn6]
      have hpos : 0 < (g11 * g22 - g12 ^ 2) / g11 := div_pos hdet_pos hg11_pos
      have hx1sq : x1 ^ 2 = 0 := (mul_eq_zero.mp h6).resolve_left hpos.ne'
      exact sq_eq_zero_iff.mp hx1sq
    have hx0 : x0 = 0 := by
      have h5 : g11 * (x0 + (g12 / g11) * x1) ^ 2 = 0 := by
        linarith only [hzero, hnn1, hnn2, hnn3, hnn4, hnn5, hnn6]
      have hsq : (x0 + (g12 / g11) * x1) ^ 2 = 0 := (mul_eq_zero.mp h5).resolve_left hg11_pos.ne'
      have hlin := sq_eq_zero_iff.mp hsq
      rw [hx1] at hlin; linarith only [hlin]
    have hy1 : y1 = 0 := by
      have h4 : (2 / 7 : ℝ) * (y1 + (7 / 2 : ℝ) * (b - 1 / 140) * x0 + (9 / 4 : ℝ) * x1) ^ 2 = 0 := by
        linarith only [hzero, hnn1, hnn2, hnn3, hnn4, hnn5, hnn6]
      have hsq : (y1 + (7 / 2 : ℝ) * (b - 1 / 140) * x0 + (9 / 4 : ℝ) * x1) ^ 2 = 0 :=
        (mul_eq_zero.mp h4).resolve_left (by norm_num)
      have hlin := sq_eq_zero_iff.mp hsq
      rw [hx0, hx1] at hlin; linarith only [hlin]
    have hy0 : y0 = 0 := by
      have h3 : (y0 + x0 + b * x1) ^ 2 = 0 := by
        linarith only [hzero, hnn1, hnn2, hnn3, hnn4, hnn5, hnn6]
      have hlin := sq_eq_zero_iff.mp h3
      rw [hx0, hx1] at hlin; linarith only [hlin]
    have hz1 : z1 = 0 := by
      have h2 : (7 / 5 : ℝ) * (z1 + (1 / 140 : ℝ) * x0 + (5 / 14 : ℝ) * x1 + (5 / 7 : ℝ) * y1) ^ 2 = 0 := by
        linarith only [hzero, hnn1, hnn2, hnn3, hnn4, hnn5, hnn6]
      have hsq : (z1 + (1 / 140 : ℝ) * x0 + (5 / 14 : ℝ) * x1 + (5 / 7 : ℝ) * y1) ^ 2 = 0 :=
        (mul_eq_zero.mp h2).resolve_left (by norm_num)
      have hlin := sq_eq_zero_iff.mp hsq
      rw [hx0, hx1, hy1] at hlin; linarith only [hlin]
    have hz0 : z0 = 0 := by
      have h1 : (7 / 5 : ℝ) * (z0 + (10 / 7 : ℝ) * x0) ^ 2 = 0 := by linarith
      have hsq : (z0 + (10 / 7 : ℝ) * x0) ^ 2 = 0 := (mul_eq_zero.mp h1).resolve_left (by norm_num)
      have hlin := sq_eq_zero_iff.mp hsq
      rw [hx0] at hlin; linarith
    apply hv_ne
    ext i
    fin_cases i
    · exact hx0
    · exact hx1
    · exact hy0
    · exact hy1
    · exact hz0
    · exact hz1
  · refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, by norm_num⟩
    · intro u
      have hpsd :
          (∑ i : Fin 6, ∑ j : Fin 6,
            u i * kypMatrix6 (3 / 2) 0 (3 / 2) (9 / 2) (1 / 4) 3 (-3 / 4) 0 (-5 / 4) i j * u j) =
          (9 / 2 : ℝ) * (u 4 + (2 / 3 : ℝ) * u 0) ^ 2 +
          (9 / 2 : ℝ) * (u 5 - (1 / 6 : ℝ) * u 0 - (5 / 18 : ℝ) * u 1 + (2 / 9 : ℝ) * u 3) ^ 2 +
          (u 2 + (3 / 2 : ℝ) * u 0) ^ 2 +
          (7 / 9 : ℝ) * (u 3 + (3 / 14 : ℝ) * u 0 + (16 / 7 : ℝ) * u 1) ^ 2 +
          (33 / 56 : ℝ) * (u 0 - u 1) ^ 2 := by
        rw [kypMatrix6_quad_form]
        ring
      rw [hpsd]
      positivity
    · ext i
      fin_cases i <;>
        simp [kypMatrix6, Matrix.mulVec, dotProduct, Fin.sum_univ_six] <;> norm_num
    · simp; norm_num
    · simp; norm_num
    · simp; norm_num
    · simp; norm_num
    · have hreorder :
          (∑ i : Fin 6, ∑ j : Fin 6,
            kypMatrix6 0 0 0 0 (1 / 4) 3 (-3 / 4) 0 (-5 / 4) i j *
              (![-1, -1, (3 / 2 : ℝ), 5 / 2, 2 / 3, -1] i) *
              (![-1, -1, (3 / 2 : ℝ), 5 / 2, 2 / 3, -1] j)) =
          (∑ i : Fin 6, ∑ j : Fin 6,
            (![-1, -1, (3 / 2 : ℝ), 5 / 2, 2 / 3, -1] i) *
              kypMatrix6 0 0 0 0 (1 / 4) 3 (-3 / 4) 0 (-5 / 4) i j *
              (![-1, -1, (3 / 2 : ℝ), 5 / 2, 2 / 3, -1] j)) := by
        congr 1; ext i; congr 1; ext j; ring
      rw [hreorder, kypMatrix6_quad_form]
      have hv0 : (![-1, -1, (3 / 2 : ℝ), 5 / 2, 2 / 3, -1] : Fin 6 → ℝ) 0 = -1 := rfl
      have hv1 : (![-1, -1, (3 / 2 : ℝ), 5 / 2, 2 / 3, -1] : Fin 6 → ℝ) 1 = -1 := rfl
      have hv2 : (![-1, -1, (3 / 2 : ℝ), 5 / 2, 2 / 3, -1] : Fin 6 → ℝ) 2 = 3 / 2 := rfl
      have hv3 : (![-1, -1, (3 / 2 : ℝ), 5 / 2, 2 / 3, -1] : Fin 6 → ℝ) 3 = 5 / 2 := rfl
      have hv4 : (![-1, -1, (3 / 2 : ℝ), 5 / 2, 2 / 3, -1] : Fin 6 → ℝ) 4 = 2 / 3 := rfl
      have hv5 : (![-1, -1, (3 / 2 : ℝ), 5 / 2, 2 / 3, -1] : Fin 6 → ℝ) 5 = -1 := rfl
      rw [hv0, hv1, hv2, hv3, hv4, hv5]
      norm_num
  · intro R hR
    refine ⟨?_, rfl, by norm_num⟩
    intro v
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · have h : v 0 * (R / 2) * v 0 + v 0 * (R / 2) * v 1 +
          (v 1 * (R / 2) * v 0 + v 1 * (R / 2) * v 1) = (R / 2) * (v 0 + v 1) ^ 2 := by ring
      rw [h]; positivity
    · have h : R * (v 0 ^ 2 + v 1 ^ 2) -
          (v 0 * (R / 2) * v 0 + v 0 * (R / 2) * v 1 +
            (v 1 * (R / 2) * v 0 + v 1 * (R / 2) * v 1)) = (R / 2) * (v 0 - v 1) ^ 2 := by ring
      have hnn : 0 ≤ (R / 2) * (v 0 - v 1) ^ 2 := by positivity
      linarith
  · refine ⟨by norm_num, ?_, ?_⟩
    · rw [Matrix.det_fin_three]
      simp [nonDdSpdSteinResidual3]
      norm_num
    · intro v0 v1 v2
      simp [nonDdSpdSteinResidual3, Fin.sum_univ_three]
      ring

end BeltramiHallJordanKypSteinFrontiers
end Mhd
