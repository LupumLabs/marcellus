import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scaled Motzkin Non-SOS Obstruction and Scheiderer Rational Multiplier Repair

Mechanizes the scalar and matrix-slice non-SOS obstruction on the scaled Motzkin
sextic (`x^4 y^2 + x^2 y^4 + 64 z^6 - 12 x^2 y^2 z^2`): nonnegative everywhere
by elementary AM-GM, not any finite sum of squares of real homogeneous cubics,
and therefore impossible as a constant-vector quadratic slice of any real cubic
matrix SOS decomposition `∑_r L_r^T L_r`. Paired with Scheiderer's exact rational
quadratic multiplier repair certifying global nonnegativity of `scheidererQuartic`.
-/

namespace Max.Hypotheses.NonSos.MotzkinAndScheiderer

open scoped BigOperators

set_option autoImplicit false

noncomputable section

/-- Scaled Motzkin sextic used as the non-SOS obstruction target. -/
def motzkinScaled (x y z : ℝ) : ℝ :=
  x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 + 64 * z ^ 6 - 12 * x ^ 2 * y ^ 2 * z ^ 2

/-- Elementary 3-variable AM-GM in polynomial form: `(a + b + c)^3 >= 27 a b c`. -/
private lemma am_gm3_cubed {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27 * a * b * c ≤ (a + b + c) ^ 3 := by
  have hident :
      (a + b + c) ^ 3 - 27 * a * b * c =
        (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 +
          3 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by ring
  have hnonneg :
      0 ≤ (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 +
        3 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  linarith

/-- The scaled Motzkin sextic is nonnegative on all of `ℝ^3`, with zero at `(1, 1, 1/2)`. -/
theorem motzkin_scaled_nonneg (x y z : ℝ) : 0 ≤ motzkinScaled x y z := by
  unfold motzkinScaled
  set a := x ^ 4 * y ^ 2
  set b := x ^ 2 * y ^ 4
  set c := 64 * z ^ 6
  set t := 12 * x ^ 2 * y ^ 2 * z ^ 2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hcube : t ^ 3 ≤ (a + b + c) ^ 3 := by
    have h27 : t ^ 3 = 27 * a * b * c := by dsimp [a, b, c, t]; ring
    rw [h27]
    exact am_gm3_cubed ha hb hc
  have hdiff : (a + b + c - t) * ((a + b + c) ^ 2 + (a + b + c) * t + t ^ 2) =
      (a + b + c) ^ 3 - t ^ 3 := by ring
  by_contra hlt
  push Not at hlt
  have hlt' : a + b + c < t := by linarith
  have hpos_fac : 0 < (a + b + c) ^ 2 + (a + b + c) * t + t ^ 2 := by
    nlinarith [sq_nonneg (a + b + c), sq_nonneg t]
  have hneg : (a + b + c) ^ 3 - t ^ 3 < 0 := by
    rw [← hdiff]
    nlinarith
  linarith

theorem motzkin_scaled_zero_at_contact : motzkinScaled 1 1 (1 / 2) = 0 := by
  unfold motzkinScaled
  norm_num

/-- A homogeneous real cubic form in three variables (10 monomials). -/
structure Cubic3 where
  c300 : ℝ
  c030 : ℝ
  c003 : ℝ
  c210 : ℝ
  c120 : ℝ
  c201 : ℝ
  c102 : ℝ
  c021 : ℝ
  c012 : ℝ
  c111 : ℝ

/-- Evaluation of a homogeneous cubic form at `(x, y, z)`. -/
def Cubic3.eval (g : Cubic3) (x y z : ℝ) : ℝ :=
  g.c300 * x ^ 3 + g.c030 * y ^ 3 + g.c003 * z ^ 3 +
    g.c210 * x ^ 2 * y + g.c120 * x * y ^ 2 +
    g.c201 * x ^ 2 * z + g.c102 * x * z ^ 2 +
    g.c021 * y ^ 2 * z + g.c012 * y * z ^ 2 +
    g.c111 * x * y * z

/-- H4 refutation: the scaled Motzkin sextic is NOT equal to any finite sum of
squares of real homogeneous cubics. -/
theorem motzkin_scaled_not_real_sos_cubics {ι : Type*} [Fintype ι] (g : ι → Cubic3) :
    ¬ (∀ x y z : ℝ, (∑ i, ((g i).eval x y z) ^ 2) = motzkinScaled x y z) := by
  intro h
  have sum_sq_eq_zero : ∀ {f : ι → ℝ}, (∑ i, (f i) ^ 2) = 0 → ∀ i, f i = 0 := by
    intro f hf i
    have hle : (f i) ^ 2 ≤ ∑ j, (f j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (f j)) (Finset.mem_univ i)
    have hsq0 : (f i) ^ 2 = 0 := le_antisymm (hf ▸ hle) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  -- 1. Evaluate at `(1, 0, 0)` and `(0, 1, 0)` to kill `c300` and `c030`.
  have hc300 : ∀ i, (g i).c300 = 0 := by
    have h1 := h 1 0 0
    have h0 : (∑ i, ((g i).c300) ^ 2) = 0 := by
      simpa [Cubic3.eval, motzkinScaled] using h1
    exact sum_sq_eq_zero h0
  have hc030 : ∀ i, (g i).c030 = 0 := by
    have h1 := h 0 1 0
    have h0 : (∑ i, ((g i).c030) ^ 2) = 0 := by
      simpa [Cubic3.eval, motzkinScaled] using h1
    exact sum_sq_eq_zero h0
  -- 2. Evaluate at `(x, 0, 1)` and `(0, y, 1)`: RHS is constantly `64`, so all
  -- `x`- and `y`-dependent coefficients (`c201, c102, c021, c012`) must vanish!
  have hxz : ∀ x : ℝ, (∑ i, ((g i).c003 + (g i).c201 * x ^ 2 + (g i).c102 * x) ^ 2) = 64 := by
    intro x
    have hx := h x 0 1
    have hlhs : (∑ i, ((g i).eval x 0 1) ^ 2) =
        ∑ i, ((g i).c003 + (g i).c201 * x ^ 2 + (g i).c102 * x) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Cubic3.eval, hc300 i]
    rw [hlhs] at hx
    simpa [motzkinScaled] using hx
  have hc003_sq : (∑ i, ((g i).c003) ^ 2) = 64 := by
    simpa using hxz 0
  -- Average `hxz x + hxz (-x) - 2 * hxz 0` at `x = 1` and `x = 2`:
  have hxz_even : ∀ x : ℝ,
      ∑ i, (2 * (g i).c003 * (g i).c201 * x ^ 2 +
        ((g i).c201 * x ^ 2) ^ 2 + ((g i).c102 * x) ^ 2) = 0 := by
    intro x
    have hpos := hxz x
    have hneg := hxz (-x)
    have hcomb :
        (∑ i, ((g i).c003 + (g i).c201 * x ^ 2 + (g i).c102 * x) ^ 2) +
          (∑ i, ((g i).c003 + (g i).c201 * (-x) ^ 2 + (g i).c102 * (-x)) ^ 2) -
          2 * (∑ i, ((g i).c003) ^ 2) = 0 := by linarith
    have hrew :
        (∑ i, ((g i).c003 + (g i).c201 * x ^ 2 + (g i).c102 * x) ^ 2) +
          (∑ i, ((g i).c003 + (g i).c201 * (-x) ^ 2 + (g i).c102 * (-x)) ^ 2) -
          2 * (∑ i, ((g i).c003) ^ 2) =
        2 * ∑ i, (2 * (g i).c003 * (g i).c201 * x ^ 2 +
          ((g i).c201 * x ^ 2) ^ 2 + ((g i).c102 * x) ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    linarith
  have hc201 : ∀ i, (g i).c201 = 0 := by
    have h1 := hxz_even 1
    have h2 := hxz_even 2
    -- Eliminate the `x^2` coefficient via `h2 - 4 * h1 = 12 * ∑ c201^2 = 0`.
    have h12 : (∑ i, ((g i).c201) ^ 2) = 0 := by
      have hcomb :
          (∑ i, (2 * (g i).c003 * (g i).c201 * (2 : ℝ) ^ 2 +
              ((g i).c201 * (2 : ℝ) ^ 2) ^ 2 + ((g i).c102 * (2 : ℝ)) ^ 2)) -
            4 * (∑ i, (2 * (g i).c003 * (g i).c201 * (1 : ℝ) ^ 2 +
              ((g i).c201 * (1 : ℝ) ^ 2) ^ 2 + ((g i).c102 * (1 : ℝ)) ^ 2)) =
            12 * ∑ i, ((g i).c201) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      linarith
    exact sum_sq_eq_zero h12
  have hc102 : ∀ i, (g i).c102 = 0 := by
    have h1 := hxz_even 1
    have h0 : (∑ i, ((g i).c102) ^ 2) = 0 := by
      have hrew :
          (∑ i, (2 * (g i).c003 * (g i).c201 * (1 : ℝ) ^ 2 +
              ((g i).c201 * (1 : ℝ) ^ 2) ^ 2 + ((g i).c102 * (1 : ℝ)) ^ 2)) =
            ∑ i, ((g i).c102) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [hc201 i]
      linarith
    exact sum_sq_eq_zero h0
  -- Symmetrically at `(0, y, 1)` to kill `c021` and `c012`.
  have hyz : ∀ y : ℝ, (∑ i, ((g i).c003 + (g i).c021 * y ^ 2 + (g i).c012 * y) ^ 2) = 64 := by
    intro y
    have hy := h 0 y 1
    have hlhs : (∑ i, ((g i).eval 0 y 1) ^ 2) =
        ∑ i, ((g i).c003 + (g i).c021 * y ^ 2 + (g i).c012 * y) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Cubic3.eval, hc030 i]
    rw [hlhs] at hy
    simpa [motzkinScaled] using hy
  have hyz_even : ∀ y : ℝ,
      ∑ i, (2 * (g i).c003 * (g i).c021 * y ^ 2 +
        ((g i).c021 * y ^ 2) ^ 2 + ((g i).c012 * y) ^ 2) = 0 := by
    intro y
    have hpos := hyz y
    have hneg := hyz (-y)
    have hcomb :
        (∑ i, ((g i).c003 + (g i).c021 * y ^ 2 + (g i).c012 * y) ^ 2) +
          (∑ i, ((g i).c003 + (g i).c021 * (-y) ^ 2 + (g i).c012 * (-y)) ^ 2) -
          2 * (∑ i, ((g i).c003) ^ 2) = 0 := by linarith
    have hrew :
        (∑ i, ((g i).c003 + (g i).c021 * y ^ 2 + (g i).c012 * y) ^ 2) +
          (∑ i, ((g i).c003 + (g i).c021 * (-y) ^ 2 + (g i).c012 * (-y)) ^ 2) -
          2 * (∑ i, ((g i).c003) ^ 2) =
        2 * ∑ i, (2 * (g i).c003 * (g i).c021 * y ^ 2 +
          ((g i).c021 * y ^ 2) ^ 2 + ((g i).c012 * y) ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    linarith
  have hc021 : ∀ i, (g i).c021 = 0 := by
    have h1 := hyz_even 1
    have h2 := hyz_even 2
    have h12 : (∑ i, ((g i).c021) ^ 2) = 0 := by
      have hcomb :
          (∑ i, (2 * (g i).c003 * (g i).c021 * (2 : ℝ) ^ 2 +
              ((g i).c021 * (2 : ℝ) ^ 2) ^ 2 + ((g i).c012 * (2 : ℝ)) ^ 2)) -
            4 * (∑ i, (2 * (g i).c003 * (g i).c021 * (1 : ℝ) ^ 2 +
              ((g i).c021 * (1 : ℝ) ^ 2) ^ 2 + ((g i).c012 * (1 : ℝ)) ^ 2)) =
            12 * ∑ i, ((g i).c021) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      linarith
    exact sum_sq_eq_zero h12
  have hc012 : ∀ i, (g i).c012 = 0 := by
    have h1 := hyz_even 1
    have h0 : (∑ i, ((g i).c012) ^ 2) = 0 := by
      have hrew :
          (∑ i, (2 * (g i).c003 * (g i).c021 * (1 : ℝ) ^ 2 +
              ((g i).c021 * (1 : ℝ) ^ 2) ^ 2 + ((g i).c012 * (1 : ℝ)) ^ 2)) =
            ∑ i, ((g i).c012) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [hc021 i]
      linarith
    exact sum_sq_eq_zero h0
  -- 3. Now `eval x y z = c003 * z^3 + c210 * x^2 * y + c120 * x * y^2 + c111 * x * y * z`.
  -- Extract the `z^2` coefficient at `(1, 1, z)` vs `(1, -1, z)` to expose `∑ c111^2 = -12`.
  have h11 : ∀ z : ℝ,
      (∑ i, ((g i).c003 * z ^ 3 + ((g i).c210 + (g i).c120) + (g i).c111 * z) ^ 2) =
        2 + 64 * z ^ 6 - 12 * z ^ 2 := by
    intro z
    have hz := h 1 1 z
    have hlhs : (∑ i, ((g i).eval 1 1 z) ^ 2) =
        ∑ i, ((g i).c003 * z ^ 3 + ((g i).c210 + (g i).c120) + (g i).c111 * z) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Cubic3.eval, hc300 i, hc030 i, hc201 i, hc102 i, hc021 i, hc012 i]
      ring
    rw [hlhs] at hz
    have hrhs : motzkinScaled 1 1 z = 2 + 64 * z ^ 6 - 12 * z ^ 2 := by
      unfold motzkinScaled; ring
    linarith
  have h11_zero : (∑ i, ((g i).c210 + (g i).c120) ^ 2) = 2 := by
    simpa using h11 0
  -- Combine `h11 z + h11 (-z) - 2 * h11 0` at `z = 1` and `z = 2` to isolate `z^2` vs `z^4`!
  have h11_even : ∀ z : ℝ,
      ∑ i, (2 * (g i).c003 * (g i).c111 * z ^ 4 + ((g i).c111) ^ 2 * z ^ 2) = -12 * z ^ 2 := by
    intro z
    have hp := h11 z
    have hm :
        (∑ i, ((g i).c003 * (-z) ^ 3 + ((g i).c210 + (g i).c120) + (g i).c111 * (-z)) ^ 2) =
          2 + 64 * z ^ 6 - 12 * z ^ 2 := by
      rw [h11 (-z)]
      ring
    have hrew :
        (∑ i, ((g i).c003 * z ^ 3 + ((g i).c210 + (g i).c120) + (g i).c111 * z) ^ 2) +
          (∑ i, ((g i).c003 * (-z) ^ 3 + ((g i).c210 + (g i).c120) + (g i).c111 * (-z)) ^ 2) -
          2 * (∑ i, ((g i).c210 + (g i).c120) ^ 2) -
          2 * z ^ 6 * (∑ i, ((g i).c003) ^ 2) =
        2 * ∑ i, (2 * (g i).c003 * (g i).c111 * z ^ 4 + ((g i).c111) ^ 2 * z ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib,
        Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hp, hm, h11_zero, hc003_sq] at hrew
    linarith
  have he1 := h11_even 1
  have he2 := h11_even 2
  -- `16 * he1 - he2 = 12 * ∑ c111^2 = -144`, hence `∑ c111^2 = -12`!
  have hcontrad : (∑ i, ((g i).c111) ^ 2) = -12 := by
    have hcomb :
        16 * (∑ i, (2 * (g i).c003 * (g i).c111 * (1 : ℝ) ^ 4 + ((g i).c111) ^ 2 * (1 : ℝ) ^ 2)) -
          (∑ i, (2 * (g i).c003 * (g i).c111 * (2 : ℝ) ^ 4 + ((g i).c111) ^ 2 * (2 : ℝ) ^ 2)) =
          12 * ∑ i, ((g i).c111) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    linarith
  have hnonneg : (0 : ℝ) ≤ ∑ i, ((g i).c111) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

/-- Linear combination of homogeneous cubic forms weighted by a constant vector `v`. -/
def Cubic3.dotVec {n : ℕ} (row : Fin n → Cubic3) (v : Fin n → ℝ) : Cubic3 where
  c300 := ∑ j, (row j).c300 * v j
  c030 := ∑ j, (row j).c030 * v j
  c003 := ∑ j, (row j).c003 * v j
  c210 := ∑ j, (row j).c210 * v j
  c120 := ∑ j, (row j).c120 * v j
  c201 := ∑ j, (row j).c201 * v j
  c102 := ∑ j, (row j).c102 * v j
  c021 := ∑ j, (row j).c021 * v j
  c012 := ∑ j, (row j).c012 * v j
  c111 := ∑ j, (row j).c111 * v j

private lemma Cubic3.dotVec_eval {n : ℕ} (row : Fin n → Cubic3) (v : Fin n → ℝ)
    (x y z : ℝ) :
    (Cubic3.dotVec row v).eval x y z = ∑ j, (row j).eval x y z * v j := by
  unfold Cubic3.eval Cubic3.dotVec
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Matrix-SOS slice corollary: if a matrix polynomial `M(x, y, z)` admits a
constant-vector quadratic slice `v^T M(x, y, z) v = motzkinScaled x y z`, then
`M` cannot admit a finite real cubic matrix SOS representation
`M(x, y, z) = ∑_r L_r(x, y, z)^T L_r(x, y, z)`. -/
theorem no_cubic_matrix_sos_if_slice_is_motzkin {ι : Type*} [Fintype ι] {m n : ℕ}
    (M : ℝ → ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (hslice : ∀ x y z : ℝ, dotProduct v ((M x y z).mulVec v) = motzkinScaled x y z)
    (L : ι → Fin m → Fin n → Cubic3) :
    ¬ (∀ x y z : ℝ,
      M x y z = ∑ r : ι,
        (Matrix.of fun a j => (L r a j).eval x y z).transpose *
          (Matrix.of fun a j => (L r a j).eval x y z)) := by
  intro hM
  let g : ι × Fin m → Cubic3 := fun p => Cubic3.dotVec (L p.1 p.2) v
  refine motzkin_scaled_not_real_sos_cubics g ?_
  intro x y z
  have h1 := hslice x y z
  rw [hM x y z] at h1
  rw [← h1]
  rw [Fintype.sum_prod_type]
  dsimp [g]
  have hquad :
      dotProduct v
          ((∑ r : ι,
              (Matrix.of fun a j => (L r a j).eval x y z).transpose *
                (Matrix.of fun a j => (L r a j).eval x y z)).mulVec v) =
        ∑ r : ι, ∑ a : Fin m, ((Cubic3.dotVec (L r a) v).eval x y z) ^ 2 := by
    have hstep : ∀ A : Matrix (Fin m) (Fin n) ℝ,
        dotProduct v ((A.transpose * A).mulVec v) = ∑ a : Fin m, (A.mulVec v a) ^ 2 := by
      intro A
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [dotProduct, sq]
    have hsum_quad : ∀ (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) ℝ),
        dotProduct v ((∑ r ∈ s, f r).mulVec v) = ∑ r ∈ s, dotProduct v ((f r).mulVec v) := by
      intro s f
      classical
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, dotProduct_add, ih]
    calc
      dotProduct v
          ((∑ r : ι,
              (Matrix.of fun a j => (L r a j).eval x y z).transpose *
                (Matrix.of fun a j => (L r a j).eval x y z)).mulVec v)
          = ∑ r : ι,
              dotProduct v
                (((Matrix.of fun a j => (L r a j).eval x y z).transpose *
                  (Matrix.of fun a j => (L r a j).eval x y z)).mulVec v) :=
            hsum_quad Finset.univ _
      _ = ∑ r : ι, ∑ a : Fin m, ((Cubic3.dotVec (L r a) v).eval x y z) ^ 2 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [hstep]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Cubic3.dotVec_eval]
            simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact hquad.symm

/-- Scheiderer's norm quartic paired with its exact rational quadratic multiplier. -/
def scheidererQuartic (x y z : ℝ) : ℝ :=
  x ^ 4 + x * y ^ 3 + y ^ 4 - 3 * x ^ 2 * y * z - 4 * x * y ^ 2 * z +
    2 * x ^ 2 * z ^ 2 + x * z ^ 3 + y * z ^ 3 + z ^ 4

/-- Positive-definite rational quadratic multiplier `A(x, y, z)` repairing rational SOS. -/
def scheidererMultiplier (x y z : ℝ) : ℝ :=
  32 * x ^ 2 + 24 * x * y - 8 * x * z + 26 * y ^ 2 + 16 * y * z + 26 * z ^ 2

/-- Positive repair for H4: Scheiderer's quadratic multiplier identities prove
global nonnegativity `scheidererQuartic x y z >= 0` for all `(x, y, z) ∈ ℝ^3`
purely over `ℚ`, using the positive-definite rational multiplier
`scheidererMultiplier` whose unique real zero is `(0, 0, 0)`. -/
theorem scheiderer_multiplier_identities (x y z : ℝ) :
    let fx := 4 * x ^ 3 + y ^ 3 - 6 * x * y * z - 4 * y ^ 2 * z + 4 * x * z ^ 2 + z ^ 3
    let fy := 3 * x * y ^ 2 + 4 * y ^ 3 - 3 * x ^ 2 * z - 8 * x * y * z + z ^ 3
    let fz := -3 * x ^ 2 * y - 4 * x * y ^ 2 + 4 * x ^ 2 * z + 3 * x * z ^ 2 + 3 * y * z ^ 2 + 4 * z ^ 3
    scheidererMultiplier x y z * scheidererQuartic x y z =
        fx ^ 2 + (fz + fy - fx) ^ 2 + (fz - fy) ^ 2 ∧
      86 * scheidererMultiplier x y z =
        43 * (8 * x + 3 * y - z) ^ 2 + (43 * y + 19 * z) ^ 2 + 1832 * z ^ 2 := by
  dsimp only [scheidererMultiplier, scheidererQuartic]
  constructor <;> ring

theorem scheiderer_multiplier_pos_off_zero {x y z : ℝ}
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) : 0 < scheidererMultiplier x y z := by
  have h86 := (scheiderer_multiplier_identities x y z).2
  have hge : 0 ≤ scheidererMultiplier x y z := by
    nlinarith [sq_nonneg (8 * x + 3 * y - z), sq_nonneg (43 * y + 19 * z), sq_nonneg z]
  by_contra hle
  have h0 : scheidererMultiplier x y z = 0 := le_antisymm (not_lt.mp hle) hge
  rw [h0] at h86
  have hz : z = 0 := by
    have : 1832 * z ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg (8 * x + 3 * y - z), sq_nonneg (43 * y + 19 * z)]
    have : z ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg z)
    exact sq_eq_zero_iff.mp this
  subst hz
  have hy : y = 0 := by
    have : (43 * y) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (8 * x + 3 * y)]
    have : (43 * y) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    have : 43 * y = 0 := sq_eq_zero_iff.mp this
    linarith
  subst hy
  have hx : x = 0 := by
    have : (8 * x) ^ 2 = 0 := by nlinarith
    have : 8 * x = 0 := sq_eq_zero_iff.mp this
    linarith
  rcases hne with h | h | h <;> contradiction

theorem scheiderer_quartic_nonneg (x y z : ℝ) : 0 ≤ scheidererQuartic x y z := by
  by_cases h0 : x = 0 ∧ y = 0 ∧ z = 0
  · rcases h0 with ⟨rfl, rfl, rfl⟩
    unfold scheidererQuartic
    norm_num
  · have hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 := by
      by_contra hall
      push Not at hall
      exact h0 hall
    have hApos : 0 < scheidererMultiplier x y z := scheiderer_multiplier_pos_off_zero hne
    have hprod : 0 ≤ scheidererMultiplier x y z * scheidererQuartic x y z := by
      have hid := (scheiderer_multiplier_identities x y z).1
      rw [hid]
      positivity
    exact nonneg_of_mul_nonneg_right hprod hApos

end

end Max.Hypotheses.NonSos.MotzkinAndScheiderer
