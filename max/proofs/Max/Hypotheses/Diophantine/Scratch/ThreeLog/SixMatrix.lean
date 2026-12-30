import Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneClear

/-! # Clearing denominators in arbitrary dimension

The last exponent is the shear pivot. Each additive coordinate has its
pivot denominator cleared. Rational multiplicative bases are compensated
one at a time to a common column exponent R, so the entire denominator
factor depends only on the row. This works also for bases below one.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixMatrix

set_option autoImplicit false
noncomputable section

abbrev Keys (d : ℕ) := Fin (d + 1) → ℤ
abbrev Roots (d : ℕ) := Fin (d + 1) → ℚ
abbrev Input (d : ℕ) := Fin (d + 1) → ℕ

variable {d K L R : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def form (γ : Roots d) (c : Keys d) : ℚ := ∏ i, γ i ^ c i

def nodes (γ : Roots d) (m : Input d) : ℚ := ∏ i, γ i ^ m i

def coord (c : Keys d) (m : Input d) (i : Fin d) : ℤ :=
  c (Fin.last d) * m i.castSucc - c i.castSucc * m (Fin.last d)

def value (γ : Roots d) (c : Keys d) (k : Fin d → ℕ) (l : ℕ) (m : Input d) : ℚ :=
  (∏ i, (coord c m i : ℚ) ^ k i) * nodes γ m ^ l

def den (γ : Roots d) (R : ℕ) : ℤ := ∏ i, (γ i).den ^ R

def paid (γ : Roots d) (R : ℕ) (m : Input d) : ℤ :=
  ∏ i, OneClear.compensated (γ i) R (m i)

def entry (γ : Roots d) (c : Keys d) (R : ℕ) (k : Fin d → ℕ) (l : ℕ) (m : Input d) : ℤ :=
  (∏ i, coord c m i ^ k i) * paid γ R m ^ l

def matrix (γ : Roots d) (c : Keys d) (R : ℕ) (k : I → Fin d → ℕ) (l : I → ℕ)
    (m : I → Input d) : Matrix I I ℤ := Matrix.of fun i j => entry γ c R (k i) (l i) (m j)

structure Shape (d K L R : ℕ) (k : I → Fin d → ℕ) (l : I → ℕ) (m : I → Input d) : Prop where
  lower : L * K ^ d ≤ 6 * Fintype.card I
  upper : Fintype.card I ≤ L * K ^ d
  additive : ∀ i, (∑ j, k i j) < K
  exponential : ∀ i, l i < L
  width : ∀ i j, m i j ≤ R

/-- A sample of the indicated size, with an actual nonzero integer determinant. -/
def Selected (K L R : ℕ) (γ : Roots d) (c : Keys d) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
    (k : I → Fin d → ℕ) (l : I → ℕ) (m : I → Input d),
    Shape d K L R k l m ∧ (matrix γ c R k l m).det ≠ 0

theorem den_pos (γ : Roots d) (R : ℕ) : 0 < den γ R := by
  exact Finset.prod_pos fun i _ => pow_pos (Nat.cast_pos.mpr (γ i).den_pos) _

theorem cast_paid (γ : Roots d) {m : Input d} (h : ∀ i, m i ≤ R) :
    (paid γ R m : ℚ) = den γ R * nodes γ m := by
  simp only [paid, den, nodes, Int.cast_prod, Int.cast_pow, Int.cast_natCast,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => OneClear.cast (γ i) (h i)

theorem cast_entry (γ : Roots d) (c : Keys d) (k : Fin d → ℕ) (l : ℕ)
    {m : Input d} (h : ∀ i, m i ≤ R) :
    (entry γ c R k l m : ℚ) = (den γ R : ℚ) ^ l * value γ c k l m := by
  simp only [entry, value, Int.cast_mul, Int.cast_pow, Int.cast_prod, cast_paid γ h, mul_pow]
  ring

theorem selected {γ : Roots d} {c : Keys d} {k : I → Fin d → ℕ} {l : I → ℕ}
    {m : I → Input d} (h : Shape d K L R k l m)
    (det : (Matrix.of fun i j => value γ c (k i) (l i) (m j)).det ≠ 0) :
    Selected K L R γ c := by
  let A := Matrix.of fun i j => value γ c (k i) (l i) (m j)
  let v (i) := (den γ R : ℚ) ^ l i
  have eq : (Int.castRingHom ℚ).mapMatrix (matrix γ c R k l m) =
      Matrix.of fun i j => v i * A i j := by
    ext i j
    exact cast_entry γ c _ _ (h.width j)
  have nz : ∏ i, v i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ =>
    pow_ne_zero _ (Int.cast_ne_zero.mpr (den_pos γ R).ne')
  refine ⟨I, inferInstance, inferInstance, k, l, m, h, fun bad => ?_⟩
  have g := congrArg (Int.castRingHom ℚ) bad
  rw [RingHom.map_det, eq, Matrix.det_mul_column, map_zero] at g
  exact mul_ne_zero nz det g

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixMatrix
