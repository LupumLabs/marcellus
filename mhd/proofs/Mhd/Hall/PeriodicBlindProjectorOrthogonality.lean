import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 3D Periodic Blind-Mode Kernel Characterization and Global Rank-1 Projector Orthogonality

Mechanizes the discrete 3D periodic Yee-grid calculus underlying the global rank-1 orientation
projector `Q_a^glob` for staggered Constrained-Transport Hall-MHD, without complex Fourier analysis:

1. **Shift-Square Kernel Collapse (`ker_one_add_shift_sq_eq`)**:
   On any periodic 1D index set `Fin n` (`n > 0`), `ker((I + S)^2) = ker(I + S)` via a 5-line real
   summation-by-parts proof.
2. **Exact Hall Pairing Kernel Equivalence (`ker_hall_pairing_eq_ker_cell_avg`)**:
   On any 3D periodic grid `Fin nx × Fin ny × Fin nz` (`nx, ny, nz > 0`), the axis-dependent
   Hall pairing stencil `W_a = T_+ ∘ T_- ∘ F_+` satisfies `W_a u = 0 ↔ A_cell u = 0`, where
   `A_cell = (I + S_x)(I + S_y)(I + S_z)` is the isotropic 8-corner cell-average operator.
   In particular, `ker(W_0) = ker(W_1) = ker(W_2) = ker(A_cell)`.
3. **Exact Global Rank-1 Blind Orthogonality (`blind_curl_orthogonality_to_cell_avg`,
   `global_rank1_projector_preserves_blind_curl`)**:
   For every blind face flux `c ∈ ker(W)`, every anisotropic cell spacing `(h_0, h_1, h_2)`,
   every axis `a : Fin 3`, and every spatially varying orientation vector `p_a ∈ im(A_cell)`
   (in particular `p_a = W_a b_bg` for any background flux `b_bg`), the discrete weighted curl
   `J c = C^*(H_2 c)` satisfies `⟨p_a, (J c)_a⟩ = 0`, so `Q_a^glob((J c)_a) = (J c)_a` identically.
4. **Odd-Extent Nonexistence of Blind Modes (`odd_grid_no_blind_modes`)**:
   If `nx`, `ny`, and `nz` are all odd, then `W c = 0 → c = 0`.
5. **Two Sharp Falsifying Counterexamples**:
   - `omitting_normal_avg_breaks_blind_orthogonality`: On `2 × 3 × 1`, an explicit strictly
     divergence-free blind flux `c` (`div c = 0`, `W c = 0`) and background `b_bg` give
     `⟨T_+ T_- b_bg, (J c)_0⟩ = 24 ≠ 0` when normal face-averaging `F_+` is omitted.
   - `pointwise_projector_corrupts_blind_curl`: On `4 × 3 × 1`, an explicit `p_0 ∈ im(A_cell)`
     is globally orthogonal to `(J c)_0` (`⟨p_0, (J c)_0⟩ = 0`), yet the pointwise inner-product
     weight `q ↦ p_0(q) * (J c)_0(q)` is nonzero, showing pointwise local projection corrupts
     divergence-free blind modes via quadratic Nyquist aliasing.
-/

namespace Mhd.PeriodicBlindProjectorOrthogonality

open scoped BigOperators

section Periodic1D

/-- Periodic forward shift `x ↦ x + 1 (mod n)` on `Fin n` for `n > 0`. -/
def shift1 {n : ℕ} [NeZero n] (x : Fin n) : Fin n :=
  ⟨(x.1 + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩

/-- Periodic backward shift `x ↦ x - 1 (mod n)` on `Fin n` for `n > 0`. -/
def unshift1 {n : ℕ} [NeZero n] (x : Fin n) : Fin n :=
  ⟨(x.1 + n - 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩

lemma shift1_unshift1 {n : ℕ} [NeZero n] (x : Fin n) : shift1 (unshift1 x) = x := by
  have hn : 0 < n := NeZero.pos n
  ext
  simp only [shift1, unshift1]
  rw [Nat.mod_add_mod]
  have h1 : x.1 + n - 1 + 1 = x.1 + n := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt x.2]

lemma unshift1_shift1 {n : ℕ} [NeZero n] (x : Fin n) : unshift1 (shift1 x) = x := by
  have hn : 0 < n := NeZero.pos n
  ext
  simp only [shift1, unshift1]
  have hle : 1 ≤ (x.1 + 1) % n + n := by omega
  have hsub : ((x.1 + 1) % n + n - 1) % n = ((x.1 + 1) + n - 1) % n := by
    have hmod : ((x.1 + 1) % n + (n - 1)) % n = ((x.1 + 1) + (n - 1)) % n := by
      rw [Nat.mod_add_mod]
    have hA : (x.1 + 1) % n + n - 1 = (x.1 + 1) % n + (n - 1) := by omega
    have hB : x.1 + 1 + n - 1 = (x.1 + 1) + (n - 1) := by omega
    rw [hA, hB, hmod]
  rw [hsub]
  have h2 : x.1 + 1 + n - 1 = x.1 + n := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt x.2]

/-- Periodic shift equivalence on `Fin n`. -/
def shiftEquiv (n : ℕ) [NeZero n] : Fin n ≃ Fin n where
  toFun := shift1
  invFun := unshift1
  left_inv := unshift1_shift1
  right_inv := shift1_unshift1

lemma sum_shift1 {n : ℕ} [NeZero n] (f : Fin n → ℝ) :
    ∑ x : Fin n, f (shift1 x) = ∑ x : Fin n, f x :=
  Equiv.sum_comp (shiftEquiv n) f

lemma sum_unshift1 {n : ℕ} [NeZero n] (f : Fin n → ℝ) :
    ∑ x : Fin n, f (unshift1 x) = ∑ x : Fin n, f x :=
  Equiv.sum_comp (shiftEquiv n).symm f

/-- 1D forward averaging operator `(I + S) u (x) = u(x) + u(x + 1)`. -/
def avg1 {n : ℕ} [NeZero n] (u : Fin n → ℝ) : Fin n → ℝ :=
  fun x => u x + u (shift1 x)

/-- 1D backward averaging operator `(I + S⁻¹) u (x) = u(x) + u(x - 1)`. -/
def bavg1 {n : ℕ} [NeZero n] (u : Fin n → ℝ) : Fin n → ℝ :=
  fun x => u x + u (unshift1 x)

lemma avg1_inner_adj {n : ℕ} [NeZero n] (u v : Fin n → ℝ) :
    ∑ x : Fin n, v x * avg1 u x = ∑ x : Fin n, bavg1 v x * u x := by
  calc
    ∑ x : Fin n, v x * avg1 u x
        = ∑ x : Fin n, (v x * u x + v x * u (shift1 x)) := by
            refine Finset.sum_congr rfl fun x _ => by simp [avg1, mul_add]
    _ = (∑ x : Fin n, v x * u x) + ∑ x : Fin n, v x * u (shift1 x) :=
          Finset.sum_add_distrib
    _ = (∑ x : Fin n, v x * u x) + ∑ x : Fin n, v (unshift1 x) * u x := by
          congr 1
          calc
            ∑ x : Fin n, v x * u (shift1 x)
                = ∑ x : Fin n, v (unshift1 (shift1 x)) * u (shift1 x) := by
                    refine Finset.sum_congr rfl fun x _ => by rw [unshift1_shift1]
            _ = ∑ x : Fin n, v (unshift1 x) * u x :=
                  sum_shift1 (fun y => v (unshift1 y) * u y)
    _ = ∑ x : Fin n, (v x * u x + v (unshift1 x) * u x) :=
          (Finset.sum_add_distrib).symm
    _ = ∑ x : Fin n, bavg1 v x * u x := by
          refine Finset.sum_congr rfl fun x _ => by simp [bavg1, add_mul]

/-- Pure real inner-product proof that `ker((I + S)^2) = ker(I + S)` on `Fin n`. -/
theorem ker_one_add_shift_sq_eq {n : ℕ} [NeZero n] (u : Fin n → ℝ) :
    avg1 (avg1 u) = 0 ↔ avg1 u = 0 := by
  constructor
  · intro hsq
    set v : Fin n → ℝ := avg1 u
    have hv_bavg : bavg1 v = 0 := by
      funext x
      have hx := congrFun hsq (unshift1 x)
      simp only [avg1, Pi.zero_apply, shift1_unshift1] at hx
      simp only [bavg1, Pi.zero_apply]
      linarith
    have hsum : ∑ x : Fin n, (v x) ^ 2 = 0 := by
      calc
        ∑ x : Fin n, (v x) ^ 2
            = ∑ x : Fin n, v x * avg1 u x := by
                refine Finset.sum_congr rfl fun x _ => by ring
        _ = ∑ x : Fin n, bavg1 v x * u x := avg1_inner_adj u v
        _ = ∑ x : Fin n, (0 : ℝ) * u x := by rw [hv_bavg]; simp
        _ = 0 := by simp
    funext x
    have hle : (v x) ^ 2 ≤ ∑ y : Fin n, (v y) ^ 2 :=
      Finset.single_le_sum (fun y _ => sq_nonneg (v y)) (Finset.mem_univ x)
    have hsq0 : (v x) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  · intro h
    rw [h]
    funext x
    simp [avg1]

/-- On an odd periodic cycle `Fin n`, `I + S` is injective (`ker(I + S) = {0}`). -/
theorem ker_avg1_eq_zero_of_odd {n : ℕ} [NeZero n] (hodd : Odd n) (u : Fin n → ℝ)
    (h : avg1 u = 0) : u = 0 := by
  have hn : 0 < n := NeZero.pos n
  have hstep : ∀ x : Fin n, u (shift1 x) = -u x := by
    intro x
    have hx := congrFun h x
    simp only [avg1, Pi.zero_apply] at hx
    linarith
  have hpow : ∀ k : ℕ, u ⟨k % n, Nat.mod_lt k hn⟩ = (-1 : ℝ) ^ k * u ⟨0, hn⟩ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have heq : (⟨(k + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) =
          shift1 ⟨k % n, Nat.mod_lt k hn⟩ := by
        ext
        simp only [shift1]
        rw [Nat.mod_add_mod]
      rw [heq, hstep, ih, pow_succ]
      ring
  have hwrap : u ⟨0, hn⟩ = (-1 : ℝ) ^ n * u ⟨0, hn⟩ := by
    have := hpow n
    simpa [Nat.mod_self] using this
  have hneg : (-1 : ℝ) ^ n = -1 := hodd.neg_one_pow
  rw [hneg] at hwrap
  have hu0 : u ⟨0, hn⟩ = 0 := by linarith
  funext x
  have hfin : (⟨x.1 % n, Nat.mod_lt x.1 hn⟩ : Fin n) = x := Fin.ext (Nat.mod_eq_of_lt x.2)
  have hx := hpow x.1
  rw [hfin, hu0, mul_zero] at hx
  exact hx

end Periodic1D

section Periodic3D

variable {nx ny nz : ℕ} [NeZero nx] [NeZero ny] [NeZero nz]

/-- 3D periodic Yee grid site `(x, y, z) ∈ Fin nx × Fin ny × Fin nz`. -/
abbrev Grid (nx ny nz : ℕ) := Fin nx × Fin ny × Fin nz

/-- Forward periodic shift along axis `a : Fin 3`. -/
def shiftAxis (a : Fin 3) (q : Grid nx ny nz) : Grid nx ny nz :=
  match a with
  | ⟨0, _⟩ => (shift1 q.1, q.2.1, q.2.2)
  | ⟨1, _⟩ => (q.1, shift1 q.2.1, q.2.2)
  | ⟨2, _⟩ => (q.1, q.2.1, shift1 q.2.2)

/-- Backward periodic shift along axis `a : Fin 3`. -/
def unshiftAxis (a : Fin 3) (q : Grid nx ny nz) : Grid nx ny nz :=
  match a with
  | ⟨0, _⟩ => (unshift1 q.1, q.2.1, q.2.2)
  | ⟨1, _⟩ => (q.1, unshift1 q.2.1, q.2.2)
  | ⟨2, _⟩ => (q.1, q.2.1, unshift1 q.2.2)

lemma shiftAxis_unshiftAxis (a : Fin 3) (q : Grid nx ny nz) :
    shiftAxis a (unshiftAxis a q) = q := by
  fin_cases a <;> simp [shiftAxis, unshiftAxis, shift1_unshift1]

lemma unshiftAxis_shiftAxis (a : Fin 3) (q : Grid nx ny nz) :
    unshiftAxis a (shiftAxis a q) = q := by
  fin_cases a <;> simp [shiftAxis, unshiftAxis, unshift1_shift1]

/-- Periodic shift equivalence along axis `a : Fin 3`. -/
def shiftAxisEquiv (a : Fin 3) : Grid nx ny nz ≃ Grid nx ny nz where
  toFun := shiftAxis a
  invFun := unshiftAxis a
  left_inv := unshiftAxis_shiftAxis a
  right_inv := shiftAxis_unshiftAxis a

lemma shiftAxis_comm (a b : Fin 3) (q : Grid nx ny nz) :
    shiftAxis a (shiftAxis b q) = shiftAxis b (shiftAxis a q) := by
  fin_cases a <;> fin_cases b <;> rfl

lemma shiftAxis_unshiftAxis_comm (a b : Fin 3) (q : Grid nx ny nz) :
    shiftAxis a (unshiftAxis b q) = unshiftAxis b (shiftAxis a q) := by
  fin_cases a <;> fin_cases b <;>
    simp [shiftAxis, unshiftAxis, shift1_unshift1, unshift1_shift1]

/-- Forward averaging `(I + S_a) u` along axis `a : Fin 3`. -/
def avgAxis (a : Fin 3) (u : Grid nx ny nz → ℝ) : Grid nx ny nz → ℝ :=
  fun q => u q + u (shiftAxis a q)

/-- Backward averaging `(I + S_a⁻¹) u` along axis `a : Fin 3`. -/
def bavgAxis (a : Fin 3) (u : Grid nx ny nz → ℝ) : Grid nx ny nz → ℝ :=
  fun q => u q + u (unshiftAxis a q)

lemma avgAxis_comm (a b : Fin 3) (u : Grid nx ny nz → ℝ) :
    avgAxis a (avgAxis b u) = avgAxis b (avgAxis a u) := by
  funext q
  simp only [avgAxis, shiftAxis_comm a b q]
  ring

lemma avgAxis_shift_comm (a b : Fin 3) (u : Grid nx ny nz → ℝ) :
    avgAxis a (fun q => u (shiftAxis b q)) = fun q => avgAxis a u (shiftAxis b q) := by
  funext q
  simp only [avgAxis, shiftAxis_comm a b q]

lemma avgAxis_unshift_comm (a b : Fin 3) (u : Grid nx ny nz → ℝ) :
    avgAxis a (fun q => u (unshiftAxis b q)) = fun q => avgAxis a u (unshiftAxis b q) := by
  funext q
  simp only [avgAxis, shiftAxis_unshiftAxis_comm a b q]

lemma bavgAxis_eq_unshift_avgAxis (a : Fin 3) (u : Grid nx ny nz → ℝ) :
    bavgAxis a u = fun q => avgAxis a u (unshiftAxis a q) := by
  funext q
  simp only [bavgAxis, avgAxis, shiftAxis_unshiftAxis]
  ring

lemma avgAxis_inner_adj (a : Fin 3) (u v : Grid nx ny nz → ℝ) :
    ∑ q : Grid nx ny nz, v q * avgAxis a u q =
      ∑ q : Grid nx ny nz, bavgAxis a v q * u q := by
  calc
    ∑ q, v q * avgAxis a u q
        = (∑ q, v q * u q) + ∑ q, v q * u (shiftAxis a q) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun q _ => by simp [avgAxis, mul_add]
    _ = (∑ q, v q * u q) + ∑ q, v (unshiftAxis a q) * u q := by
          congr 1
          calc
            ∑ q, v q * u (shiftAxis a q)
                = ∑ q, v (unshiftAxis a (shiftAxis a q)) * u (shiftAxis a q) := by
                    refine Finset.sum_congr rfl fun q _ => by rw [unshiftAxis_shiftAxis]
            _ = ∑ q, v (unshiftAxis a q) * u q :=
                  Equiv.sum_comp (shiftAxisEquiv a) (fun y => v (unshiftAxis a y) * u y)
    _ = ∑ q, bavgAxis a v q * u q := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => by simp [bavgAxis, add_mul]

/-- 3D axis version of `ker((I + S_a)^2) = ker(I + S_a)`. -/
lemma ker_avgAxis_sq_eq (a : Fin 3) (u : Grid nx ny nz → ℝ) :
    avgAxis a (avgAxis a u) = 0 ↔ avgAxis a u = 0 := by
  constructor
  · intro hsq
    set v := avgAxis a u
    have hv_bavg : bavgAxis a v = 0 := by
      funext q
      have hq := congrFun hsq (unshiftAxis a q)
      simp only [avgAxis, Pi.zero_apply, shiftAxis_unshiftAxis] at hq
      simp only [bavgAxis, Pi.zero_apply]
      linarith
    have hsum : ∑ q : Grid nx ny nz, (v q) ^ 2 = 0 := by
      calc
        ∑ q, (v q) ^ 2 = ∑ q, v q * avgAxis a u q := by
            refine Finset.sum_congr rfl fun q _ => by ring
        _ = ∑ q, bavgAxis a v q * u q := avgAxis_inner_adj a u v
        _ = 0 := by rw [hv_bavg]; simp
    funext q
    have hle : (v q) ^ 2 ≤ ∑ y : Grid nx ny nz, (v y) ^ 2 :=
      Finset.single_le_sum (fun y _ => sq_nonneg (v y)) (Finset.mem_univ q)
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  · intro h
    rw [h]
    funext q
    simp [avgAxis]

/-- Isotropic 8-corner cell average `A_cell = (I + S_0)(I + S_1)(I + S_2)`. -/
def cellAvg (u : Grid nx ny nz → ℝ) : Grid nx ny nz → ℝ :=
  avgAxis 0 (avgAxis 1 (avgAxis 2 u))

/-- Adjoint 8-corner cell average `A_cellᵀ = (I + S_2⁻¹)(I + S_1⁻¹)(I + S_0⁻¹)`. -/
def cellBavg (u : Grid nx ny nz → ℝ) : Grid nx ny nz → ℝ :=
  bavgAxis 2 (bavgAxis 1 (bavgAxis 0 u))

lemma cellAvg_inner_adj (u v : Grid nx ny nz → ℝ) :
    ∑ q : Grid nx ny nz, cellAvg u q * v q =
      ∑ q : Grid nx ny nz, u q * cellBavg v q := by
  calc
    ∑ q, cellAvg u q * v q
        = ∑ q, v q * avgAxis 0 (avgAxis 1 (avgAxis 2 u)) q := by
            refine Finset.sum_congr rfl fun q _ => by simp [cellAvg, mul_comm]
    _ = ∑ q, bavgAxis 0 v q * avgAxis 1 (avgAxis 2 u) q := avgAxis_inner_adj 0 _ _
    _ = ∑ q, bavgAxis 1 (bavgAxis 0 v) q * avgAxis 2 u q := avgAxis_inner_adj 1 _ _
    _ = ∑ q, bavgAxis 2 (bavgAxis 1 (bavgAxis 0 v)) q * u q := avgAxis_inner_adj 2 _ _
    _ = ∑ q, u q * cellBavg v q := by
          refine Finset.sum_congr rfl fun q _ => by simp [cellBavg, mul_comm]

lemma unshiftAxis_comm (a b : Fin 3) (q : Grid nx ny nz) :
    unshiftAxis a (unshiftAxis b q) = unshiftAxis b (unshiftAxis a q) := by
  fin_cases a <;> fin_cases b <;> rfl

lemma cellBavg_eq_unshift_cellAvg (u : Grid nx ny nz → ℝ) :
    cellBavg u = fun q => cellAvg u (unshiftAxis 2 (unshiftAxis 1 (unshiftAxis 0 q))) := by
  have h0 : bavgAxis 0 u = fun q => avgAxis 0 u (unshiftAxis 0 q) := bavgAxis_eq_unshift_avgAxis 0 u
  have h1 : bavgAxis 1 (bavgAxis 0 u) =
      fun q => avgAxis 1 (avgAxis 0 u) (unshiftAxis 1 (unshiftAxis 0 q)) := by
    rw [bavgAxis_eq_unshift_avgAxis 1, h0, avgAxis_unshift_comm 1 0]
    funext q
    dsimp only
    rw [unshiftAxis_comm 0 1]
  have h2 : bavgAxis 2 (bavgAxis 1 (bavgAxis 0 u)) =
      fun q => avgAxis 2 (avgAxis 1 (avgAxis 0 u)) (unshiftAxis 2 (unshiftAxis 1 (unshiftAxis 0 q))) := by
    rw [bavgAxis_eq_unshift_avgAxis 2, h1]
    have hpull : avgAxis 2 (fun q => avgAxis 1 (avgAxis 0 u) (unshiftAxis 1 (unshiftAxis 0 q))) =
        fun q => avgAxis 2 (avgAxis 1 (avgAxis 0 u)) (unshiftAxis 1 (unshiftAxis 0 q)) := by
      have ha := avgAxis_unshift_comm 2 0 (fun r => avgAxis 1 (avgAxis 0 u) (unshiftAxis 1 r))
      have hb := avgAxis_unshift_comm 2 1 (avgAxis 1 (avgAxis 0 u))
      rw [ha, hb]
    rw [hpull]
    funext q
    dsimp only
    rw [unshiftAxis_comm 0 2, unshiftAxis_comm 1 2]
  rw [cellBavg, h2]
  have hc : avgAxis 2 (avgAxis 1 (avgAxis 0 u)) = cellAvg u := by
    unfold cellAvg
    rw [avgAxis_comm 1 0, avgAxis_comm 2 0, avgAxis_comm 2 1]
  rw [hc]

/-- Next cyclic axis `(a + 1) mod 3`. -/
def nextAxis (a : Fin 3) : Fin 3 :=
  match a with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 0

/-- Second cyclic axis `(a + 2) mod 3`. -/
def prevAxis (a : Fin 3) : Fin 3 :=
  match a with
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1

/-- Forward transverse averaging `T_+` on axis `a`: `(I + S_j)(I + S_k)`. -/
def transPlus (a : Fin 3) (u : Grid nx ny nz → ℝ) : Grid nx ny nz → ℝ :=
  avgAxis (nextAxis a) (avgAxis (prevAxis a) u)

/-- Backward transverse averaging `T_-` on axis `a`: `(I + S_j⁻¹)(I + S_k⁻¹)`. -/
def transMinus (a : Fin 3) (u : Grid nx ny nz → ℝ) : Grid nx ny nz → ℝ :=
  bavgAxis (nextAxis a) (bavgAxis (prevAxis a) u)

/-- Exact Hall pairing stencil `W_a = T_+ ∘ T_- ∘ F_+` on component `a`. -/
def hallPairing (a : Fin 3) (u : Grid nx ny nz → ℝ) : Grid nx ny nz → ℝ :=
  transPlus a (transMinus a (avgAxis a u))

lemma avgAxis_cyclic_eq_cellAvg (a : Fin 3) (u : Grid nx ny nz → ℝ) :
    avgAxis (nextAxis a) (avgAxis (prevAxis a) (avgAxis a u)) = cellAvg u := by
  fin_cases a
  · change avgAxis 1 (avgAxis 2 (avgAxis 0 u)) = avgAxis 0 (avgAxis 1 (avgAxis 2 u))
    rw [avgAxis_comm 2 0, avgAxis_comm 1 0]
  · change avgAxis 2 (avgAxis 0 (avgAxis 1 u)) = avgAxis 0 (avgAxis 1 (avgAxis 2 u))
    rw [avgAxis_comm 2 0, avgAxis_comm 2 1]
  · rfl

lemma hallPairing_eq_shifted (a : Fin 3) (u : Grid nx ny nz → ℝ) :
    hallPairing a u =
      fun q => avgAxis (nextAxis a) (avgAxis (prevAxis a) (cellAvg u))
        (unshiftAxis (nextAxis a) (unshiftAxis (prevAxis a) q)) := by
  set j := nextAxis a
  set k := prevAxis a
  unfold hallPairing transPlus transMinus
  change avgAxis j (avgAxis k (bavgAxis j (bavgAxis k (avgAxis a u)))) = _
  rw [bavgAxis_eq_unshift_avgAxis j, bavgAxis_eq_unshift_avgAxis k]
  rw [avgAxis_unshift_comm j k]
  have h1 :
      avgAxis j (avgAxis k (fun q => avgAxis j (avgAxis k (avgAxis a u)) (unshiftAxis k (unshiftAxis j q)))) =
      fun q => avgAxis j (avgAxis k (avgAxis j (avgAxis k (avgAxis a u))))
        (unshiftAxis k (unshiftAxis j q)) := by
    have ha := avgAxis_unshift_comm k j (fun r => avgAxis j (avgAxis k (avgAxis a u)) (unshiftAxis k r))
    have hb := avgAxis_unshift_comm k k (avgAxis j (avgAxis k (avgAxis a u)))
    have hc := avgAxis_unshift_comm j j (fun r => avgAxis k (avgAxis j (avgAxis k (avgAxis a u))) (unshiftAxis k r))
    have hd := avgAxis_unshift_comm j k (avgAxis k (avgAxis j (avgAxis k (avgAxis a u))))
    rw [ha, hb, hc, hd]
  dsimp only
  rw [h1, avgAxis_cyclic_eq_cellAvg a u]
  funext q
  rw [unshiftAxis_comm j k]

/-- **Theorem 1 (Hall Pairing Blind-Kernel Characterization)**:
On any 3D periodic Yee grid `Fin nx × Fin ny × Fin nz`, `W_a u = 0 ↔ A_cell u = 0` for every
axis `a : Fin 3`. Hence all three Hall pairing stencils share the exact same blind kernel
`ker(W_0) = ker(W_1) = ker(W_2) = ker(A_cell)`. -/
theorem ker_hall_pairing_eq_ker_cell_avg (a : Fin 3) (u : Grid nx ny nz → ℝ) :
    hallPairing a u = 0 ↔ cellAvg u = 0 := by
  set j := nextAxis a
  set k := prevAxis a
  have hperm := avgAxis_cyclic_eq_cellAvg a u
  rw [hallPairing_eq_shifted a u]
  constructor
  · intro hW
    have hjk : avgAxis j (avgAxis k (cellAvg u)) = 0 := by
      funext q
      have hq := congrFun hW (shiftAxis k (shiftAxis j q))
      simp only [Pi.zero_apply] at hq
      rwa [unshiftAxis_shiftAxis k, unshiftAxis_shiftAxis j] at hq
    rw [← hperm] at hjk
    have hsq_j : avgAxis j (avgAxis j (avgAxis k (avgAxis k (avgAxis a u)))) = 0 := by
      calc
        avgAxis j (avgAxis j (avgAxis k (avgAxis k (avgAxis a u))))
            = avgAxis j (avgAxis k (avgAxis j (avgAxis k (avgAxis a u)))) := by
                rw [avgAxis_comm j k]
        _ = 0 := hjk
    have hj1 : avgAxis j (avgAxis k (avgAxis k (avgAxis a u))) = 0 :=
      (ker_avgAxis_sq_eq j _).mp hsq_j
    have hsq_k : avgAxis k (avgAxis k (avgAxis j (avgAxis a u))) = 0 := by
      calc
        avgAxis k (avgAxis k (avgAxis j (avgAxis a u)))
            = avgAxis k (avgAxis j (avgAxis k (avgAxis a u))) := by rw [avgAxis_comm k j]
        _ = avgAxis j (avgAxis k (avgAxis k (avgAxis a u))) := by rw [avgAxis_comm k j]
        _ = 0 := hj1
    have hk1 : avgAxis k (avgAxis j (avgAxis a u)) = 0 :=
      (ker_avgAxis_sq_eq k _).mp hsq_k
    rw [avgAxis_comm k j] at hk1
    rw [← hperm]
    exact hk1
  · intro hcell
    rw [hcell]
    funext q
    simp [avgAxis]

/-- Discrete anisotropic weighted adjoint curl `J c = C^*(H_2 c)` on edges. -/
def weightedCurl (h2 : Fin 3 → ℝ) (c : Grid nx ny nz → Fin 3 → ℝ)
    (a : Fin 3) (q : Grid nx ny nz) : ℝ :=
  let j := nextAxis a
  let k := prevAxis a
  h2 k * (c q k - c (unshiftAxis j q) k) - h2 j * (c q j - c (unshiftAxis k q) j)

/-- Discrete face flux divergence `(div c)(q) = ∑_a (c(q + e_a, a) - c(q, a))`. -/
def discreteDiv (c : Grid nx ny nz → Fin 3 → ℝ) (q : Grid nx ny nz) : ℝ :=
  ∑ a : Fin 3, (c (shiftAxis a q) a - c q a)

lemma cellAvg_sub (u v : Grid nx ny nz → ℝ) :
    cellAvg (fun q => u q - v q) = fun q => cellAvg u q - cellAvg v q := by
  funext q
  simp only [cellAvg, avgAxis]
  ring

lemma cellAvg_smul (α : ℝ) (u : Grid nx ny nz → ℝ) :
    cellAvg (fun q => α * u q) = fun q => α * cellAvg u q := by
  funext q
  simp only [cellAvg, avgAxis]
  ring

lemma cellAvg_unshift (b : Fin 3) (u : Grid nx ny nz → ℝ) :
    cellAvg (fun q => u (unshiftAxis b q)) = fun q => cellAvg u (unshiftAxis b q) := by
  unfold cellAvg
  rw [avgAxis_unshift_comm 2 b, avgAxis_unshift_comm 1 b, avgAxis_unshift_comm 0 b]

/-- `cellAvg` commutes with the anisotropic discrete weighted curl `J = C^*(H_2 ·)`. -/
lemma cellAvg_weightedCurl (h2 : Fin 3 → ℝ) (c : Grid nx ny nz → Fin 3 → ℝ) (a : Fin 3) :
    cellAvg (weightedCurl h2 c a) =
      weightedCurl h2 (fun q b => cellAvg (fun r => c r b) q) a := by
  set j := nextAxis a
  set k := prevAxis a
  change cellAvg (fun q => h2 k * (c q k - c (unshiftAxis j q) k) -
      h2 j * (c q j - c (unshiftAxis k q) j)) = _
  rw [cellAvg_sub, cellAvg_smul, cellAvg_smul, cellAvg_sub, cellAvg_sub]
  rw [cellAvg_unshift j (fun r => c r k), cellAvg_unshift k (fun r => c r j)]
  rfl

/-- **Theorem 2 (Exact Global Rank-1 Blind Orthogonality on 3D Periodic Grids)**:
For any blind magnetic flux `c ∈ ker(W)`, any anisotropic spacing weights `h2 : Fin 3 → ℝ`,
any axis `a : Fin 3`, and any spatially varying orientation vector `p_a = A_cell u` in the
image of the 8-corner cell average (in particular `p_a = W_a b_bg` for any background flux),
`⟨p_a, (J c)_a⟩ = 0` identically. -/
theorem blind_curl_orthogonality_to_cell_avg (h2 : Fin 3 → ℝ)
    (c : Grid nx ny nz → Fin 3 → ℝ)
    (hblind : ∀ b : Fin 3, hallPairing b (fun q => c q b) = 0)
    (a : Fin 3) (u : Grid nx ny nz → ℝ) :
    ∑ q : Grid nx ny nz, cellAvg u q * weightedCurl h2 c a q = 0 := by
  have hcell_c : ∀ b : Fin 3, cellAvg (fun q => c q b) = 0 := fun b =>
    (ker_hall_pairing_eq_ker_cell_avg b _).mp (hblind b)
  have hcell_J : cellAvg (weightedCurl h2 c a) = 0 := by
    rw [cellAvg_weightedCurl]
    funext q
    simp [weightedCurl, hcell_c]
  rw [cellAvg_inner_adj, cellBavg_eq_unshift_cellAvg]
  simp [hcell_J]

lemma avgAxis_cellAvg_comm (d : Fin 3) (v : Grid nx ny nz → ℝ) :
    avgAxis d (cellAvg v) = cellAvg (avgAxis d v) := by
  unfold cellAvg
  rw [avgAxis_comm d 0, avgAxis_comm d 1, avgAxis_comm d 2]

/-- Every Hall-paired background orientation field `W_a b_bg` lies in `im(A_cell)`. -/
lemma hallPairing_mem_range_cellAvg (a : Fin 3) (b : Grid nx ny nz → ℝ) :
    ∃ u : Grid nx ny nz → ℝ, hallPairing a b = cellAvg u := by
  set j := nextAxis a
  set k := prevAxis a
  refine ⟨fun q => avgAxis j (avgAxis k b) (unshiftAxis j (unshiftAxis k q)), ?_⟩
  rw [hallPairing_eq_shifted a b]
  have h1 :
      cellAvg (fun q => avgAxis j (avgAxis k b) (unshiftAxis j (unshiftAxis k q))) =
      fun q => cellAvg (avgAxis j (avgAxis k b)) (unshiftAxis j (unshiftAxis k q)) := by
    have hk := cellAvg_unshift k (fun r => avgAxis j (avgAxis k b) (unshiftAxis j r))
    have hj := cellAvg_unshift j (avgAxis j (avgAxis k b))
    rw [hk, hj]
  rw [h1, ← avgAxis_cellAvg_comm j, ← avgAxis_cellAvg_comm k]

/-- Corollary: `Q_a^glob((J c)_a) = (J c)_a` identically for any spatially varying background
field `b_bg` paired through `W_a`. -/
theorem global_rank1_projector_preserves_blind_curl (h2 : Fin 3 → ℝ)
    (c : Grid nx ny nz → Fin 3 → ℝ)
    (hblind : ∀ b : Fin 3, hallPairing b (fun q => c q b) = 0)
    (a : Fin 3) (b_bg : Grid nx ny nz → ℝ) :
    let p := hallPairing a b_bg
    let denom := ∑ q : Grid nx ny nz, (p q) ^ 2
    ∀ q : Grid nx ny nz,
      weightedCurl h2 c a q -
        ((∑ r : Grid nx ny nz, p r * weightedCurl h2 c a r) / denom) * p q =
        weightedCurl h2 c a q := by
  intro p denom q
  obtain ⟨u, hu⟩ := hallPairing_mem_range_cellAvg a b_bg
  have horth : ∑ r : Grid nx ny nz, p r * weightedCurl h2 c a r = 0 := by
    rw [show p = cellAvg u from hu]
    exact blind_curl_orthogonality_to_cell_avg h2 c hblind a u
  rw [horth, zero_div, zero_mul, sub_zero]

/-- **Theorem 3 (Odd-Extent Periodic Grids Have No Nonzero Blind Modes)**:
If `nx`, `ny`, `nz` are all odd, then `W c = 0 → c = 0`. -/
theorem odd_grid_no_blind_modes (hx : Odd nx) (hy : Odd ny) (hz : Odd nz)
    (c : Grid nx ny nz → Fin 3 → ℝ)
    (hblind : ∀ b : Fin 3, hallPairing b (fun q => c q b) = 0) :
    c = 0 := by
  have hker0 : ∀ v : Grid nx ny nz → ℝ, avgAxis 0 v = 0 → v = 0 := by
    intro v hv
    funext ⟨x, y, z⟩
    have h1d : avg1 (fun i : Fin nx => v (i, y, z)) = 0 := by
      funext i; exact congrFun hv (i, y, z)
    exact congrFun (ker_avg1_eq_zero_of_odd hx _ h1d) x
  have hker1 : ∀ v : Grid nx ny nz → ℝ, avgAxis 1 v = 0 → v = 0 := by
    intro v hv
    funext ⟨x, y, z⟩
    have h1d : avg1 (fun j : Fin ny => v (x, j, z)) = 0 := by
      funext j; exact congrFun hv (x, j, z)
    exact congrFun (ker_avg1_eq_zero_of_odd hy _ h1d) y
  have hker2 : ∀ v : Grid nx ny nz → ℝ, avgAxis 2 v = 0 → v = 0 := by
    intro v hv
    funext ⟨x, y, z⟩
    have h1d : avg1 (fun k : Fin nz => v (x, y, k)) = 0 := by
      funext k; exact congrFun hv (x, y, k)
    exact congrFun (ker_avg1_eq_zero_of_odd hz _ h1d) z
  funext q b
  have hcell : cellAvg (fun r => c r b) = 0 :=
    (ker_hall_pairing_eq_ker_cell_avg b _).mp (hblind b)
  have h1 := hker0 _ hcell
  have h2 := hker1 _ h1
  have h3 := hker2 _ h2
  exact congrFun h3 q

end Periodic3D

/-! ## Sharp Counterexamples Testing Exact Hypotheses -/

section Counterexamples

/-- Helper alternating sign `(-1)^x` on `Fin n`. -/
def altSign {n : ℕ} (x : Fin n) : ℝ :=
  if x.1 % 2 = 0 then 1 else -1

/-- Zero-mean non-Nyquist profile `f = (1, 0, -1)` on `Fin 3`. -/
def profF (y : Fin 3) : ℝ :=
  match y with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => -1

/-- Zero-mean non-Nyquist profile `g = (1, -1, 0)` on `Fin 3`. -/
def profG (y : Fin 3) : ℝ :=
  match y with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -1
  | ⟨2, _⟩ => 0

/-- **Counterexample 1 (Omitting Normal `F_+`-Averaging Breaks Blind Orthogonality)**:
On the minimal `2 × 3 × 1` periodic grid with unit spacings, there exist a strictly
divergence-free blind magnetic flux `c` (`div c = 0`, `W c = 0`) and a background field `b_bg`
whose transverse-only average `p_noF = T_+ T_- b_bg` has inner product `24 ≠ 0` with `(J c)_0`. -/
theorem omitting_normal_avg_breaks_blind_orthogonality :
    ∃ (c : Grid 2 3 1 → Fin 3 → ℝ) (b_bg : Grid 2 3 1 → ℝ),
      (∀ q, discreteDiv c q = 0) ∧
      (∀ b : Fin 3, hallPairing b (fun q => c q b) = 0) ∧
      (∑ q : Grid 2 3 1, transPlus 0 (transMinus 0 b_bg) q *
        weightedCurl (fun _ => (1 : ℝ)) c 0 q) = 24 := by
  let c : Grid 2 3 1 → Fin 3 → ℝ := fun q b =>
    match b with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => altSign q.1 * profF q.2.1
  let b_bg : Grid 2 3 1 → ℝ := fun q => altSign q.1 * profG q.2.1
  refine ⟨c, b_bg, ?_, ?_, ?_⟩
  · intro ⟨x, y, z⟩
    fin_cases x <;> fin_cases y <;> fin_cases z <;>
      simp [discreteDiv, c, shiftAxis, shift1, Fin.sum_univ_three]
  · intro b
    rw [ker_hall_pairing_eq_ker_cell_avg]
    funext ⟨x, y, z⟩
    fin_cases b <;> fin_cases x <;> fin_cases y <;> fin_cases z <;>
      simp [cellAvg, avgAxis, shiftAxis, shift1, c, altSign, profF]
  · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_one]
    simp [transPlus, transMinus, weightedCurl, avgAxis, bavgAxis, shiftAxis, unshiftAxis,
      shift1, unshift1, nextAxis, prevAxis, b_bg, c, altSign, profF, profG]
    norm_num

/-- `k_x = π/2` profile `u = (1, 1, -1, -1)` on `Fin 4`, whose cell average is `(2, 0, -2, 0)`. -/
def quarterWave (x : Fin 4) : ℝ :=
  match x with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => -1

/-- **Counterexample 2 (Pointwise Local Projection Corrupts Divergence-Free Blind Modes)**:
On the `4 × 3 × 1` periodic grid, `p_0 = A_cell u` is globally orthogonal to `(J c)_0` for an
explicit strictly divergence-free blind flux `c` (`⟨p_0, (J c)_0⟩ = 0`, so `Q_0^glob` preserves
`(J c)_0` identically), yet `p_0(0, 0, 0) * (J c)_0(0, 0, 0) ≠ 0` (quadratic Nyquist aliasing
`cos²(π x / 2) = 1/2 + (1/2) (-1)^x` leaks into the blind mode, so pointwise projection
`q ↦ (p_0(q) (J c)_0(q)) p_0(q)` alters `(J c)_0`). -/
theorem pointwise_projector_corrupts_blind_curl :
    ∃ (c : Grid 4 3 1 → Fin 3 → ℝ) (u : Grid 4 3 1 → ℝ),
      (∀ q, discreteDiv c q = 0) ∧
      (∀ b : Fin 3, hallPairing b (fun q => c q b) = 0) ∧
      (∑ q : Grid 4 3 1, cellAvg u q * weightedCurl (fun _ => (1 : ℝ)) c 0 q) = 0 ∧
      cellAvg u (0, 1, 0) * weightedCurl (fun _ => (1 : ℝ)) c 0 (0, 1, 0) = 4 := by
  let c : Grid 4 3 1 → Fin 3 → ℝ := fun q b =>
    match b with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => altSign q.1 * profF q.2.1
  let u : Grid 4 3 1 → ℝ := fun q => quarterWave q.1 * profG q.2.1
  have hdiv : ∀ q, discreteDiv c q = 0 := by
    intro ⟨x, y, z⟩
    fin_cases x <;> fin_cases y <;> fin_cases z <;>
      simp [discreteDiv, c, shiftAxis, shift1, Fin.sum_univ_three]
  have hblind : ∀ b : Fin 3, hallPairing b (fun q => c q b) = 0 := by
    intro b
    rw [ker_hall_pairing_eq_ker_cell_avg]
    funext ⟨x, y, z⟩
    fin_cases b <;> fin_cases x <;> fin_cases y <;> fin_cases z <;>
      simp [cellAvg, avgAxis, shiftAxis, shift1, c, altSign, profF]
  refine ⟨c, u, hdiv, hblind,
    blind_curl_orthogonality_to_cell_avg (fun _ => (1 : ℝ)) c hblind 0 u, ?_⟩
  simp [cellAvg, avgAxis, shiftAxis, unshiftAxis, shift1, unshift1, weightedCurl,
    nextAxis, prevAxis, u, c, quarterWave, altSign, profF, profG]
  norm_num

end Counterexamples

end Mhd.PeriodicBlindProjectorOrthogonality
