import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primitive correctors and nearest-even feedback

The time weight `h` and energy normalization `1/h` cancel on full
windows. Thus the normalized energy below sums the physical cell energies
at the outgoing window starts. The spatial summation by parts uses each
actual cell width and both endpoint pins.
-/

namespace Navier.PathOccupation.ReachedEnergy

open Finset
open scoped BigOperators

noncomputable section

/-- With `n` interior nodes there are `n+1` cells. The time set can be
the benchmark bracket or any subset of its window starts. -/
def energy (times : Finset ℕ) (n : ℕ) (d e : ℕ → ℕ → ℝ) : ℝ :=
  ∑ j ∈ times, ∑ i ∈ range (n+1), d j i * (e j i)^2

def jumpEnergy (times : Finset ℕ) (n : ℕ) (e : ℕ → ℕ → ℝ) : ℝ :=
  ∑ j ∈ times, ∑ i ∈ range n, (e j (i+1) - e j i)^2

/-- The sign is taken after pairing all interior nodes and window starts. -/
def residualWork (times : Finset ℕ) (n : ℕ) (r e : ℕ → ℕ → ℝ) : ℝ :=
  -(∑ j ∈ times, ∑ i ∈ range n, r j (i+1) * (e j (i+1) - e j i))

private theorem pinned_parts (n : ℕ) (u v : ℕ → ℝ) (left : u 0 = 0) (right : u (n+1) = 0) :
    (∑ i ∈ range (n+1), (u (i+1)-u i) * v i) =
      -(∑ i ∈ range n, u (i+1) * (v (i+1)-v i)) := by
  have telescoped := sum_range_sub (fun i => u i * v i) (n+1)
  have term (i : ℕ) : u (i+1)*v (i+1) - u i*v i =
      (u (i+1)-u i)*v i + u (i+1)*(v (i+1)-v i) := by ring
  simp only [term, sum_add_distrib, left, right, zero_mul, sub_zero] at telescoped
  rw [sum_range_succ (fun i => u (i+1)*(v (i+1)-v i)), right, zero_mul, add_zero] at telescoped
  linarith

/-- Exact space-time identity for `z = r + h c`. Only the residual needs
zero endpoint traces. A slope times its own physical cell width equals
the increment of the unscaled error primitive. -/
theorem energy_parts (times : Finset ℕ) (n : ℕ) (d e r c : ℕ → ℕ → ℝ) (h : ℝ)
    (pins : ∀ j ∈ times, r j 0 = 0 ∧ r j (n+1) = 0)
    (increment : ∀ j ∈ times, ∀ i < n+1, d j i * e j i =
      r j (i+1)-r j i + h*(c j (i+1)-c j i)) :
    energy times n d e = residualWork times n r e +
      ∑ j ∈ times, ∑ i ∈ range (n+1), h*(c j (i+1)-c j i)*e j i := by
  unfold energy residualWork
  rw [← sum_neg_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  rw [← pinned_parts n (r j) (e j) (pins j hj).1 (pins j hj).2, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [pow_two, ← mul_assoc, increment j hj i (mem_range.mp hi), add_mul]

private theorem residualWork_bound (times : Finset ℕ) (n : ℕ) (r e : ℕ → ℕ → ℝ) :
    residualWork times n r e ≤
      Real.sqrt (∑ j ∈ times, ∑ i ∈ range n, (r j (i+1))^2) *
      Real.sqrt (jumpEnergy times n e) := by
  have cs := Real.sum_mul_le_sqrt_mul_sqrt (times ×ˢ range n)
    (fun p => -(r p.1 (p.2+1))) (fun p => e p.1 (p.2+1)-e p.1 p.2)
  simpa only [sum_product, neg_mul, sum_neg_distrib, neg_sq, residualWork, jumpEnergy] using cs

private theorem corrector_cell {h L d a e : ℝ} (hh : 0 ≤ h) (hd : 0 ≤ d)
    (ha : |a| ≤ L*d) :
    2*(h*a*e) ≤ d*e^2 + d*(h*L)^2 := by
  have hcross := mul_le_mul_of_nonneg_right ha (abs_nonneg e)
  have hsign := le_abs_self (a*e)
  rw [abs_mul] at hsign
  have hprod := mul_le_mul_of_nonneg_left (hsign.trans hcross) hh
  have square := mul_nonneg hd (sq_nonneg (|e|-h*L))
  rw [sub_sq, sq_abs] at square
  nlinarith

/-- Finite signed-work criterion. Corrector regularity costs only its
first spatial increments, and the time dependence is unrestricted. -/
theorem energy_le_work (times : Finset ℕ) (n : ℕ) (d e r c : ℕ → ℕ → ℝ) {h L : ℝ}
    (hh : 0 ≤ h) (width : ∀ j ∈ times, ∀ i < n+1, 0 ≤ d j i)
    (length : ∀ j ∈ times, (∑ i ∈ range (n+1), d j i) = 1)
    (pins : ∀ j ∈ times, r j 0 = 0 ∧ r j (n+1) = 0)
    (increment : ∀ j ∈ times, ∀ i < n+1, d j i * e j i =
      r j (i+1)-r j i + h*(c j (i+1)-c j i))
    (lip : ∀ j ∈ times, ∀ i < n+1, |c j (i+1)-c j i| ≤ L*d j i) :
    energy times n d e ≤ 2 * residualWork times n r e + times.card * (h*L)^2 := by
  have parts := energy_parts times n d e r c h pins increment
  have smooth : 2*(∑ j ∈ times, ∑ i ∈ range (n+1), h*(c j (i+1)-c j i)*e j i) ≤
      energy times n d e + times.card * (h*L)^2 := by
    calc
      _ = ∑ j ∈ times, ∑ i ∈ range (n+1), 2*(h*(c j (i+1)-c j i)*e j i) := by
        simp only [Finset.mul_sum]
      _ ≤ ∑ j ∈ times, ∑ i ∈ range (n+1), (d j i*(e j i)^2 + d j i*(h*L)^2) := by
        exact sum_le_sum fun j hj => sum_le_sum fun i hi =>
          corrector_cell hh (width j hj i (mem_range.mp hi)) (lip j hj i (mem_range.mp hi))
      _ = _ := by
        simp only [sum_add_distrib, ← sum_mul, energy]
        simp_rw [sum_congr rfl (fun j hj => length j hj)]
        simp
  linarith

/-- Mesh-scale interpolation. A primitive residual of size `h ε` after
subtracting an `h`-scaled `L`-Lipschitz corrector costs at most
`2 ε √D + h L²` for cumulative squared slope jump budget `D`. This
estimate admits the shifted endpoint widths and an empty window set. -/
theorem corrector_bound (times : Finset ℕ) (n : ℕ) (d e r c : ℕ → ℕ → ℝ) {h L ε D : ℝ}
    (mesh : h = 1 / (n+1 : ℕ)) (windows : times.card ≤ n+1) (eps : 0 ≤ ε)
    (width : ∀ j ∈ times, ∀ i < n+1, 0 ≤ d j i)
    (length : ∀ j ∈ times, (∑ i ∈ range (n+1), d j i) = 1)
    (pins : ∀ j ∈ times, r j 0 = 0 ∧ r j (n+1) = 0)
    (increment : ∀ j ∈ times, ∀ i < n+1, d j i * e j i =
      r j (i+1)-r j i + h*(c j (i+1)-c j i))
    (lip : ∀ j ∈ times, ∀ i < n+1, |c j (i+1)-c j i| ≤ L*d j i)
    (residual : ∀ j ∈ times, ∀ i < n, |r j (i+1)| ≤ h*ε)
    (dissipation : jumpEnergy times n e ≤ D) :
    energy times n d e ≤ 2*ε*Real.sqrt D + h*L^2 := by
  have hh : 0 < h := by rw [mesh]; positivity
  have scale : ((n+1 : ℕ) : ℝ)*h = 1 := by rw [mesh]; field_simp
  have timeCount : (times.card : ℝ) ≤ (n+1 : ℕ) := by exact_mod_cast windows
  have faceCount : (n : ℝ) ≤ (n+1 : ℕ) := by exact_mod_cast Nat.le_succ n
  have small : (∑ j ∈ times, ∑ i ∈ range n, (r j (i+1))^2) ≤ ε^2 := by
    calc
      _ ≤ ∑ _j ∈ times, ∑ _i ∈ range n, (h*ε)^2 := by
        apply sum_le_sum
        intro j hj
        apply sum_le_sum
        intro i hi
        simpa only [sq_abs] using
          pow_le_pow_left₀ (abs_nonneg _) (residual j hj i (mem_range.mp hi)) 2
      _ = times.card * (n:ℝ) * (h*ε)^2 := by simp [mul_assoc]
      _ ≤ ((n+1 : ℕ) : ℝ) * (n+1 : ℕ) * (h*ε)^2 := by gcongr
      _ = (((n+1 : ℕ) : ℝ)*h)^2 * ε^2 := by ring
      _ = ε^2 := by rw [scale]; ring
  have work := residualWork_bound times n r e
  have resNorm : Real.sqrt (∑ j ∈ times, ∑ i ∈ range n, (r j (i+1))^2) ≤ ε :=
    (Real.sqrt_le_sqrt small).trans_eq (Real.sqrt_sq eps)
  have work' := work.trans (mul_le_mul resNorm (Real.sqrt_le_sqrt dissipation)
    (Real.sqrt_nonneg _) eps)
  have cost : (times.card:ℝ)*(h*L)^2 ≤ h*L^2 := by
    calc
      _ ≤ ((n+1 : ℕ) : ℝ)*(h*L)^2 := by gcongr
      _ = (((n+1 : ℕ) : ℝ)*h) * (h*L^2) := by ring
      _ = _ := by rw [scale, one_mul]
  linarith [energy_le_work times n d e r c hh.le width length pins increment lip]

/-! ## The reached benchmark arrays -/

structure Parameters where
  a : ℝ
  b : ℝ
  strength : ℝ

def spacing (N : ℕ) : ℝ := 1 / N

def quantum (N : ℕ) : ℝ := 1 / 2 ^ Nat.clog 2 (4*N)

def nearestEven (x : ℝ) : ℤ :=
  let k := ⌊x⌋
  if x < (k:ℝ)+1/2 then k
  else if (k:ℝ)+1/2 < x then k+1
  else if k%2 = 0 then k else k+1

def offset (N j i : ℕ) : ℝ :=
  if j % 2 = 1 ∧ 0 < i ∧ i < N then 1/3 else 0

def node (N j i : ℕ) : ℝ := ((i:ℝ) + offset N j i) / N

def cellWidth (N j i : ℕ) : ℝ := node N j (i+1) - node N j i

private theorem node_left (N j : ℕ) : node N j 0 = 0 := by simp [node, offset]

private theorem node_right {N : ℕ} (hN : 0 < N) (j : ℕ) : node N j N = 1 := by
  simp [node, offset, Nat.ne_of_gt hN]

private theorem offset_bounds (N j k : ℕ) : 0 ≤ offset N j k ∧ offset N j k ≤ 1/3 := by
  unfold offset
  split_ifs <;> norm_num

theorem cellWidth_lower {N : ℕ} (hN : 0 < N) (j i : ℕ) : (2/3:ℝ)/N ≤ cellWidth N j i := by
  unfold cellWidth node
  rw [← sub_div, Nat.cast_succ]
  apply div_le_div_of_nonneg_right _ (Nat.cast_pos.mpr hN).le
  linarith [(offset_bounds N j i).2, (offset_bounds N j (i+1)).1]

theorem cellWidth_pos {N : ℕ} (hN : 0 < N) (j i : ℕ) : 0 < cellWidth N j i :=
  lt_of_lt_of_le (by positivity) (cellWidth_lower hN j i)

private theorem node_unit {N : ℕ} (hN : 0 < N) (j i : ℕ) (hi : i ≤ N) :
    0 ≤ node N j i ∧ node N j i ≤ 1 := by
  rcases hi.eq_or_lt with rfl | hlt
  · simp [node_right hN]
  have bound : (i:ℝ)+1 ≤ N := by exact_mod_cast hlt
  have pos : 0 < (N:ℝ) := by exact_mod_cast hN
  constructor
  · exact div_nonneg (add_nonneg (Nat.cast_nonneg _) (offset_bounds N j i).1) pos.le
  · change ((i:ℝ)+offset N j i) / N ≤ 1
    apply (div_le_iff₀ pos).mpr
    linarith [(offset_bounds N j i).2]

theorem totalWidth {N : ℕ} (hN : 0 < N) (j : ℕ) : (∑ i ∈ range N, cellWidth N j i) = 1 := by
  simp only [cellWidth, sum_range_sub, node_left, node_right hN, sub_zero]

def initial (θ : Parameters) (x : ℝ) : ℝ :=
  x + θ.a*(x^2-x) + θ.b*(2*x^3-3*x^2+x)

def cellMean (N j : ℕ) (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  (z (i+1)-z i) / cellWidth N j i

def shape (x : ℝ) : ℝ := x*(1-x)/2

def flux (θ : Parameters) (x l r : ℝ) : ℝ :=
  shape x * (1+θ.strength*((l-1)^2+(r-1)^2)/2) - θ.strength*(r-l)/4

def rawFlux (N : ℕ) (θ : Parameters) (j : ℕ) (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  flux θ (node N j i) (cellMean N j z (i-1)) (cellMean N j z i)

def frozenFlux (rounded : Bool) (N : ℕ) (θ : Parameters) (j : ℕ) (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 ∨ i = N then 0 else
    let g := rawFlux N θ j z i
    if rounded then quantum N * nearestEven (g / quantum N) else g

/-- Remap the incoming primitive to the next outgoing mesh. Even windows
start on the uniform mesh. Odd windows use B, including its exceptional first row. -/
def remap (N j : ℕ) (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 ∨ i = N then z i else
  if j % 2 = 0 then (2*z i + z (i+1))/3
  else if i = 1 then (z 0 + 3*z 1)/4 else (z (i-1) + 2*z i)/3

/-- Both recurrences evaluate their flux on their own outgoing primitive. -/
def start (rounded : Bool) (N : ℕ) (θ : Parameters) : ℕ → ℕ → ℝ
  | 0 => fun i => initial θ (node N 0 i)
  | j+1 =>
    let z := start rounded N θ j
    remap N j (fun i => z i - spacing N * frozenFlux rounded N θ j z i)

theorem start_pinned (rounded : Bool) {N : ℕ} (hN : 0 < N) (θ : Parameters) (j : ℕ) :
    start rounded N θ j 0 = 0 ∧ start rounded N θ j N = 1 := by
  induction j with
  | zero => norm_num [start, initial, node_left, node_right hN]
  | succ j ih => simp [start, remap, frozenFlux, ih]

/-- Physical reference sampled on the very same mesh and window start. -/
def sampled (N : ℕ) (U : ℝ → ℝ → ℝ) (j i : ℕ) : ℝ :=
  U (j * spacing N) (node N j i)

def primitiveError (N : ℕ) (θ : Parameters) (U : ℝ → ℝ → ℝ) (j i : ℕ) : ℝ :=
  (start true N θ j i + start false N θ j i)/2 - sampled N U j i

/-- Mean of the rounded and ideal cell means minus the physical cell mean. -/
def reachedSlope (N : ℕ) (θ : Parameters) (U : ℝ → ℝ → ℝ) (j i : ℕ) : ℝ :=
  (cellMean N j (start true N θ j) i + cellMean N j (start false N θ j) i)/2 -
    cellMean N j (sampled N U j) i

theorem reached_increment {N : ℕ} (hN : 0 < N) (θ : Parameters) (U : ℝ → ℝ → ℝ) (j i : ℕ) :
    cellWidth N j i * reachedSlope N θ U j i =
      primitiveError N θ U j (i+1) - primitiveError N θ U j i := by
  unfold primitiveError reachedSlope cellMean
  field_simp [(cellWidth_pos hN j i).ne']
  ring

/-- Feedback-specific acceptance test. The supplied jump budget enters at
`D=4560`. The additional hypothesis is a bound on the corrected mean
primitive of the exact rounded/ideal recurrence at its window starts. The
physical reference is needed only on the sampled nodes for this implication. -/
theorem reached_corrector_bound (n : ℕ) (times : Finset ℕ) (θ : Parameters)
    (U : ℝ → ℝ → ℝ) (c : ℕ → ℕ → ℝ) {L ε D : ℝ}
    (windows : times.card ≤ n+1) (eps : 0 ≤ ε)
    (boundary : ∀ j ∈ times, U (j*spacing (n+1)) 0 = 0 ∧ U (j*spacing (n+1)) 1 = 1)
    (pins : ∀ j ∈ times, c j 0 = 0 ∧ c j (n+1) = 0)
    (lip : ∀ j ∈ times, ∀ i < n+1, |c j (i+1)-c j i| ≤ L*cellWidth (n+1) j i)
    (residual : ∀ j ∈ times, ∀ i < n,
      |primitiveError (n+1) θ U j (i+1) - spacing (n+1)*c j (i+1)| ≤ spacing (n+1)*ε)
    (dissipation : jumpEnergy times n (reachedSlope (n+1) θ U) ≤ D) :
    energy times n (cellWidth (n+1)) (reachedSlope (n+1) θ U) ≤
      2*ε*Real.sqrt D + spacing (n+1)*L^2 := by
  let r := fun j i => primitiveError (n+1) θ U j i - spacing (n+1)*c j i
  apply corrector_bound times n _ _ r c rfl windows eps
    (fun j _ i _ => (cellWidth_pos (Nat.succ_pos n) j i).le)
    (fun j _ => totalWidth (Nat.succ_pos n) j) _ _ lip residual dissipation
  · intro j hj
    have hp := pins j hj
    have hb := boundary j hj
    have hR := start_pinned true (Nat.succ_pos n) θ j
    have hI := start_pinned false (Nat.succ_pos n) θ j
    simp [r, primitiveError, sampled, node_left, node_right (Nat.succ_pos n), hp, hb, hR, hI]
  · intro j _ i _
    rw [reached_increment (Nat.succ_pos n)]
    simp only [r, Nat.succ_eq_add_one, spacing]
    ring

/-! ## A test on critical-length intervals

Forward averages over `m` cells construct the corrector directly from the
observed primitive. Clamping at the right wall shortens the interval there.
Subtracting a linear function restores the left pin. The actual lower cell
width `2h/3` controls the Lipschitz cost on both meshes.
-/

private def forwardAverage (N m : ℕ) (v : ℕ → ℝ) (i : ℕ) : ℝ :=
  (∑ k ∈ range m, v (min (i+k) N)) / m

private theorem average_close {N m i : ℕ} (hm : 0 < m) (v : ℕ → ℝ) {ε : ℝ}
    (osc : ∀ k ≤ m, |v (min (i+k) N)-v i| ≤ ε) :
    |forwardAverage N m v i - v i| ≤ ε := by
  have pos : 0 < (m:ℝ) := by exact_mod_cast hm
  have bounded : |∑ k ∈ range m, (v (min (i+k) N)-v i)| ≤ m*ε := calc
    _ ≤ ∑ k ∈ range m, |v (min (i+k) N)-v i| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _k ∈ range m, ε := sum_le_sum fun k hk => osc k (mem_range.mp hk).le
    _ = _ := by simp
  have equal : forwardAverage N m v i - v i = (∑ k ∈ range m, (v (min (i+k) N)-v i)) / m := by
    simp only [forwardAverage, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    field_simp
  rw [equal, abs_div, abs_of_pos pos]
  exact (div_le_iff₀ pos).mpr (by linarith)

private theorem average_step {N m i : ℕ} (hm : 0 < m) (hi : i ≤ N) (v : ℕ → ℝ) {ε : ℝ}
    (osc : |v (min (i+m) N)-v i| ≤ ε) :
    |forwardAverage N m v (i+1) - forwardAverage N m v i| ≤ ε/m := by
  have pos : 0 < (m:ℝ) := by exact_mod_cast hm
  have tel := sum_range_sub (fun k => v (min (i+k) N)) m
  have shift (k : ℕ) : i+1+k = i+(k+1) := by omega
  simp only [forwardAverage, ← sub_div, ← sum_sub_distrib, shift, tel, Nat.add_zero,
    Nat.min_eq_left hi, abs_div, abs_of_pos pos]
  exact div_le_div_of_nonneg_right osc pos.le

private def boxCorrector (N m : ℕ) (x v : ℕ → ℝ) (i : ℕ) : ℝ :=
  forwardAverage N m v i - (1-x i)*forwardAverage N m v 0

private theorem box_bound {N m : ℕ} (hN : 0 < N) (hm : 0 < m) (j : ℕ) (v : ℕ → ℝ)
    {ε : ℝ} (eps : 0 ≤ ε) (left : v 0 = 0) (right : v N = 0)
    (osc : ∀ i ≤ N, ∀ k ≤ m, |v (min (i+k) N)-v i| ≤ ε) :
    let c := boxCorrector N m (node N j) v
    c 0 = 0 ∧ c N = 0 ∧
    (∀ i < N, |c (i+1)-c i| ≤ ε*(1+(3/2)*(N:ℝ)/m)*cellWidth N j i) ∧
    (∀ i ≤ N, |v i-c i| ≤ 2*ε) := by
  have posN : 0 < (N:ℝ) := by exact_mod_cast hN
  have posM : 0 < (m:ℝ) := by exact_mod_cast hm
  have cap : |forwardAverage N m v 0| ≤ ε := by
    simpa only [left, sub_zero] using average_close hm v (osc 0 (Nat.zero_le N))
  have endValue : forwardAverage N m v N = 0 := by
    simp [forwardAverage, right]
  refine ⟨by simp [boxCorrector, node_left], by simp [boxCorrector, node_right hN, endValue], ?_, ?_⟩
  · intro i hi
    let d := cellWidth N j i
    have dpos : 0 ≤ d := (cellWidth_pos hN j i).le
    have smooth := average_step hm hi.le v (osc i hi.le m le_rfl)
    have edge : ε/m ≤ (3/2*ε*N/m)*d := calc
      _ = (3/2*ε*N/m)*((2/3:ℝ)/N) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (cellWidth_lower hN j i) (by positivity)
    have shift : boxCorrector N m (node N j) v (i+1) - boxCorrector N m (node N j) v i =
        (forwardAverage N m v (i+1) - forwardAverage N m v i) + d*forwardAverage N m v 0 := by
      unfold boxCorrector
      dsimp only [d, cellWidth]
      ring
    rw [shift]
    calc
      _ ≤ |forwardAverage N m v (i+1) - forwardAverage N m v i| + |d*forwardAverage N m v 0| :=
        abs_add_le ..
      _ ≤ (3/2*ε*N/m)*d + d*ε := by
        rw [abs_mul, abs_of_nonneg dpos]
        exact add_le_add (smooth.trans edge) (mul_le_mul_of_nonneg_left cap dpos)
      _ = _ := by dsimp only [d]; ring
  · intro i hi
    have hx := node_unit hN j i hi
    have factor : |1-node N j i| ≤ 1 := by rw [abs_of_nonneg (by linarith [hx.2])]; linarith [hx.1]
    have e := average_close hm v (osc i hi)
    rw [abs_sub_comm] at e
    dsimp only [boxCorrector]
    rw [sub_sub_eq_add_sub, add_sub_right_comm]
    calc
      _ ≤ |v i-forwardAverage N m v i| + |(1-node N j i)*forwardAverage N m v 0| := abs_add_le ..
      _ ≤ ε + 1*ε := by
        rw [abs_mul]
        exact add_le_add e (mul_le_mul factor cap (abs_nonneg _) (by norm_num))
      _ = _ := by ring

/-- Oscillation of the first-order primitive error over spans of at most
`m` cells. Window starts may use different meshes. No time modulus is required. -/
def CriticalOscillation (N m : ℕ) (times : Finset ℕ) (θ : Parameters) (U : ℝ → ℝ → ℝ) (ε : ℝ) : Prop :=
  ∀ j ∈ times, ∀ i ≤ N, ∀ k ≤ m,
    |primitiveError N θ U j (min (i+k) N)/spacing N - primitiveError N θ U j i/spacing N| ≤ ε

/-- For `m=⌈√N⌉`, the hypothesis only tests physical separations of order
`√h`. The bound is uniform in width. The benchmark jump budget is
`D=4560`; uniform decay of this critical oscillation implies uniform decay
of normalized reached slope energy. -/
theorem energy_of_critical_oscillation (n m : ℕ) (times : Finset ℕ) (θ : Parameters)
    (U : ℝ → ℝ → ℝ) {ε D : ℝ} (scale : n+1 ≤ m^2) (windows : times.card ≤ n+1)
    (eps : 0 ≤ ε)
    (boundary : ∀ j ∈ times, U (j*spacing (n+1)) 0 = 0 ∧ U (j*spacing (n+1)) 1 = 1)
    (oscillation : CriticalOscillation (n+1) m times θ U ε)
    (dissipation : jumpEnergy times n (reachedSlope (n+1) θ U) ≤ D) :
    energy times n (cellWidth (n+1)) (reachedSlope (n+1) θ U) ≤ 4*ε*Real.sqrt D + 25/4*ε^2 := by
  let N := n+1
  let h := spacing N
  let v := fun j i => primitiveError N θ U j i / h
  let c := fun j => boxCorrector N m (node N j) (v j)
  let L : ℝ := ε*(1+(3/2)*(N:ℝ)/m)
  have hN : 0 < N := Nat.succ_pos n
  have hm : 0 < m := by by_contra! zero; simp [Nat.eq_zero_of_le_zero zero] at scale
  have posN : 0 < (N:ℝ) := by exact_mod_cast hN
  have posM : 0 < (m:ℝ) := by exact_mod_cast hm
  have posH : 0 < h := by dsimp [h, spacing]; positivity
  have certificate (j : ℕ) (hj : j ∈ times) :
      c j 0 = 0 ∧ c j N = 0 ∧
      (∀ i < N, |c j (i+1)-c j i| ≤ L * cellWidth N j i) ∧
      (∀ i ≤ N, |v j i-c j i| ≤ 2*ε) := by
    have hb := boundary j hj
    have hR := start_pinned true hN θ j
    have hI := start_pinned false hN θ j
    apply box_bound hN hm j (v j) eps _ _ (oscillation j hj)
    · simp [v, primitiveError, sampled, node_left, hb, hR, hI, N]
    · simp [v, primitiveError, sampled, node_right hN, hb, hR, hI, N]
  have approx (j : ℕ) (hj : j ∈ times) (i : ℕ) (hi : i < n) :
      |primitiveError N θ U j (i+1) - h*c j (i+1)| ≤ h*(2*ε) := by
    have bound := (certificate j hj).2.2.2 (i+1) (by dsimp [N]; omega)
    have exact : primitiveError N θ U j (i+1) - h*c j (i+1) = h*(v j (i+1)-c j (i+1)) := by
      dsimp only [v]
      field_simp
    rw [exact, abs_mul, abs_of_pos posH]
    exact mul_le_mul_of_nonneg_left bound posH.le
  have result := reached_corrector_bound n times θ U c (L := L) windows
    (show 0 ≤ 2*ε by positivity) boundary
    (fun j hj => ⟨(certificate j hj).1, (certificate j hj).2.1⟩)
    (fun j hj => (certificate j hj).2.2.1) approx dissipation
  have rootOne : 1 ≤ Real.sqrt (N:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  have rootM : Real.sqrt (N:ℝ) ≤ m := Real.sqrt_le_iff.mpr ⟨posM.le, by exact_mod_cast scale⟩
  have ratio : (N:ℝ)/m ≤ Real.sqrt (N:ℝ) := (div_le_iff₀ posM).mpr <| calc
    _ = Real.sqrt (N:ℝ)*Real.sqrt (N:ℝ) := (Real.mul_self_sqrt posN.le).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left rootM (Real.sqrt_nonneg _)
  have LipCap : L ≤ (5/2*ε)*Real.sqrt (N:ℝ) := by
    have aux : 1 + (3/2)*((N:ℝ)/m) ≤ (5/2)*Real.sqrt (N:ℝ) := by linarith
    calc
      L = ε*(1+(3/2)*((N:ℝ)/m)) := by dsimp only [L]; ring
      _ ≤ ε*((5/2)*Real.sqrt (N:ℝ)) := mul_le_mul_of_nonneg_left aux eps
      _ = _ := by ring
  have Lpos : 0 ≤ L := by dsimp [L]; positivity
  have cost : h*L^2 ≤ 25/4*ε^2 := calc
    _ ≤ h*((5/2*ε)*Real.sqrt (N:ℝ))^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Lpos LipCap 2) posH.le
    _ = _ := by rw [mul_pow, Real.sq_sqrt posN.le]; dsimp [h, spacing]; field_simp; ring
  change energy times n (cellWidth N) (reachedSlope N θ U) ≤ _ at result ⊢
  change _ ≤ 2*(2*ε)*Real.sqrt D + h*L^2 at result
  linarith

def Parameters.Admitted (θ : Parameters) : Prop :=
  |θ.a| ≤ 1/20 ∧ |θ.b| ≤ 1/100 ∧ 1/40 ≤ θ.strength ∧ θ.strength ≤ 1/20

def bracket (N : ℕ) : Finset ℕ := Ico (N/4) (5*N/8)

/-- Uniform acceptance criterion on the original parameter box and every
positive width divisible by eight. Here `N=n+1`, and
`m=1+⌊√n⌋=⌈√N⌉`. The new hypothesis concerns only spatial oscillations
of the actual mean primitive at the bracket's window starts. -/
theorem uniform_energy_of_critical_oscillation (U : Parameters → ℝ → ℝ → ℝ)
    (boundary : ∀ θ, θ.Admitted → ∀ t, U θ t 0 = 0 ∧ U θ t 1 = 1)
    (dissipation : ∀ n, 8 ∣ n+1 → ∀ θ, θ.Admitted →
      jumpEnergy (bracket (n+1)) n (reachedSlope (n+1) θ (U θ)) ≤ 4560)
    (oscillation : ∀ ε : ℝ, 0 < ε → ∃ cutoff : ℕ, ∀ n ≥ cutoff, 8 ∣ n+1 → ∀ θ, θ.Admitted →
      CriticalOscillation (n+1) (n.sqrt+1) (bracket (n+1)) θ (U θ) ε) :
    ∀ η : ℝ, 0 < η → ∃ cutoff : ℕ, ∀ n ≥ cutoff, 8 ∣ n+1 → ∀ θ, θ.Admitted →
      energy (bracket (n+1)) n (cellWidth (n+1)) (reachedSlope (n+1) θ (U θ)) ≤ η := by
  intro η target
  let ε := min 1 (η/300)
  have pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have small : ε ≤ 1 := min_le_left ..
  have margin : ε ≤ η/300 := min_le_right ..
  obtain ⟨cutoff, smallOsc⟩ := oscillation ε pos
  refine ⟨cutoff, ?_⟩
  intro n hn multiple θ box
  have count : (bracket (n+1)).card ≤ n+1 := by simp only [bracket, Nat.card_Ico]; omega
  have bound := energy_of_critical_oscillation n (n.sqrt+1) (bracket (n+1)) θ (U θ)
    (Nat.succ_le_succ_sqrt' n) count pos.le (fun j _ => boundary θ box _)
    (smallOsc n hn multiple θ box) (dissipation n multiple θ box)
  have root : Real.sqrt 4560 ≤ 68 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  nlinarith [mul_le_mul_of_nonneg_left root pos.le, mul_nonneg pos.le (sub_nonneg.mpr small)]

/-- The report's weighted energy uses the two endpoint values of `q²` on
each cell. The weight vanishes at a wall node, while the adjacent cell
still has its interior node's contribution. -/
def shapeWeight (N j i : ℕ) : ℝ := ((shape (node N j i))^2 + (shape (node N j (i+1)))^2)/2

theorem weighted_energy_le (n : ℕ) (times : Finset ℕ) (e : ℕ → ℕ → ℝ) :
    energy times n (fun j i => cellWidth (n+1) j i * shapeWeight (n+1) j i) e ≤
      (1/64)*energy times n (cellWidth (n+1)) e := by
  have qcap (j i : ℕ) (hi : i ≤ n+1) : (shape (node (n+1) j i))^2 ≤ 1/64 := by
    have hx := node_unit (Nat.succ_pos n) j i hi
    have lo : 0 ≤ shape (node (n+1) j i) := by
      unfold shape
      exact div_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (by norm_num)
    have up : shape (node (n+1) j i) ≤ 1/8 := by
      unfold shape
      nlinarith [sq_nonneg (node (n+1) j i-1/2)]
    nlinarith [mul_nonneg (sub_nonneg.mpr up) (show 0 ≤ 1/8+shape (node (n+1) j i) by linarith)]
  unfold energy
  simp only [Finset.mul_sum]
  apply sum_le_sum
  intro j _
  apply sum_le_sum
  intro i hi
  have idx := mem_range.mp hi
  have weight : shapeWeight (n+1) j i ≤ 1/64 := by
    unfold shapeWeight
    linarith [qcap j i idx.le, qcap j (i+1) (by omega)]
  nlinarith [mul_le_mul_of_nonneg_right weight (mul_nonneg (cellWidth_pos (Nat.succ_pos n) j i).le (sq_nonneg (e j i)))]

/-! ## A coherent family of actual initial ties -/

/-- Signed rounding residual in word units, evaluated before rounding on
the rounded branch's own input. Both endpoint injections vanish. -/
def reachedResidual (N : ℕ) (θ : Parameters) (j i : ℕ) : ℝ :=
  if i = 0 ∨ i = N then 0 else
    let g := rawFlux N θ j (start true N θ j) i / quantum N
    (nearestEven g : ℝ) - g

theorem frozenFlux_eq_raw_add_residual (N : ℕ) (θ : Parameters) (j i : ℕ)
    (interior : ¬ (i = 0 ∨ i = N)) :
    frozenFlux true N θ j (start true N θ j) i =
      rawFlux N θ j (start true N θ j) i + quantum N * reachedResidual N θ j i := by
  have pos : 0 < quantum N := by unfold quantum; positivity
  simp only [frozenFlux, reachedResidual, if_neg interior, if_true]
  field_simp [pos.ne']
  ring

private theorem flat_flux {N : ℕ} (hN : 0 < N) (lam : ℝ) (i : ℕ) :
    rawFlux N ⟨0,0,lam⟩ 0 (start true N ⟨0,0,lam⟩ 0) i = shape ((i:ℝ)/N) := by
  have flat : start true N ⟨0,0,lam⟩ 0 = node N 0 := by funext k; simp [start, initial]
  have mean (k : ℕ) : cellMean N 0 (node N 0) k = 1 :=
    div_self (cellWidth_pos hN 0 k).ne'
  simp [rawFlux, flat, mean, flux, node, offset]

private theorem round_lower_half_of_even (w : ℤ) :
    nearestEven (((2*w : ℤ):ℝ)-1/2) = 2*w := by
  have floorEq : ⌊((2*w : ℤ):ℝ)-1/2⌋ = 2*w-1 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  have middle : ((2*w-1 : ℤ):ℝ) + 1/2 = ((2*w : ℤ):ℝ)-1/2 := by push_cast; ring
  have odd : (2*w-1)%2 ≠ 0 := by omega
  simp only [nearestEven, floorEq, middle, lt_irrefl, if_false, if_neg odd, sub_add_cancel]

/-- The physical period is `2K/N = 1/(2K) = √h` when `N = (2K)²`. -/
def tieNode (K r : ℕ) : ℕ := K*(2*r+1)

private def halfPeriod (k : ℕ) : ℕ := 2^(k+1)

private theorem square_quantum (k : ℕ) :
    quantum ((2*halfPeriod k)^2) = 1 / (4 * (((2*halfPeriod k)^2 : ℕ):ℝ)) := by
  have bits : 4*(2*halfPeriod k)^2 = 2^(4+(k+1)*2) := by
    rw [pow_add, pow_mul]
    simp only [halfPeriod, mul_pow]
    ring
  have bits' : 4 * (((2*halfPeriod k)^2 : ℕ):ℝ) = (2:ℝ)^(4+(k+1)*2) := by exact_mod_cast bits
  rw [quantum, bits, Nat.clog_pow 2 _ (by decide), bits']

private theorem tie_operand (K r : ℕ) (hK : 0 < K) (lam : ℝ)
    (hq : quantum ((2*K)^2) = 1 / (4 * (((2*K)^2 : ℕ):ℝ))) :
    rawFlux ((2*K)^2) ⟨0,0,lam⟩ 0 (start true ((2*K)^2) ⟨0,0,lam⟩ 0) (tieNode K r) /
        quantum ((2*K)^2) =
      ((2 * ((tieNode K r : ℤ) - (r:ℤ)*(r+1)) : ℤ):ℝ) - 1/2 := by
  rw [flat_flux (by positivity) lam _, hq]
  unfold shape tieNode
  push_cast
  have pos : 0 < (K:ℝ) := by exact_mod_cast hK
  field_simp [pos.ne']
  ring

/-- At every dyadic square width `N=M²`, `M=2^(k+2)`, the smooth flat
initial triple has an interior half-integer operand at every odd multiple
of `M/2` cells. Every one rounds upward to its even neighbor. These are
ties in the actual initial window for any admitted strength. -/
theorem first_window_ties (k r : ℕ) (lam : ℝ) (hr : r < 2*(2^(k+1))) :
    let K := 2^(k+1)
    reachedResidual ((2*K)^2) ⟨0,0,lam⟩ 0 (tieNode K r) = 1/2 := by
  let K := halfPeriod k
  have hK : 0 < K := by dsimp [K, halfPeriod]; positivity
  have hsmall : 2*r+1 < 2*(2*K) := by change r < 2*K at hr; omega
  have hupper : tieNode K r < (2*K)^2 := calc
    K*(2*r+1) < K*(2*(2*K)) := Nat.mul_lt_mul_of_pos_left hsmall hK
    _ = (2*K)^2 := by ring
  have hlower : 0 < tieNode K r := by unfold tieNode; positivity
  change reachedResidual ((2*K)^2) _ 0 (tieNode K r) = _
  rw [reachedResidual, if_neg (show ¬ (tieNode K r = 0 ∨ tieNode K r = (2*K)^2) by omega)]
  dsimp only
  rw [tie_operand K r hK lam (square_quantum k), round_lower_half_of_even]
  ring

/-- Counting only the displayed ties, their signed spatial charge in word
units is exactly `√h / 2`. It vanishes in this single initial window despite
the coherent signs. Other words and later windows are outside this sum. -/
theorem first_window_tie_charge (k : ℕ) (lam : ℝ) :
    let K := 2^(k+1)
    let M := 2*K
    spacing (M^2) * (∑ r ∈ range M, reachedResidual (M^2) ⟨0,0,lam⟩ 0 (tieNode K r)) =
      1 / (2*(M:ℝ)) := by
  dsimp only
  rw [sum_congr rfl (fun r hr => first_window_ties k r lam (mem_range.mp hr))]
  simp only [sum_const, card_range, nsmul_eq_mul, spacing, Nat.cast_pow]
  have hM : (0:ℝ) < ((2 * 2^(k+1) : ℕ):ℝ) := by positivity
  field_simp [hM.ne']

end
end Navier.PathOccupation.ReachedEnergy
