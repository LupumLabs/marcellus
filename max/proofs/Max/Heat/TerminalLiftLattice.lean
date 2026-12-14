import Max.Heat.SteadyDyadicReplay
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Integral terminal data for harmonic extension

After clearing rows write the free equations as `A y = B x`. A rational
terminal response forgets which x allow integral y. Certify generators
of the graph together with integral coordinate maps on the stacked columns.
The basis certificate needs no adjugates. A subsequent divisibility query
uses only the terminal block.
-/

namespace Max.TerminalLiftLattice

open Matrix CurrentCertificate SteadyDyadicReplay

set_option autoImplicit false

variable {m n : ℕ}

/-- A proposed basis of the terminal lattice and its lifts, with two blocks
of a left inverse. The terminal block need not be unimodular. -/
structure Basis (m n : ℕ) where
  V : Matrix (Fin n) (Fin n) ℤ
  U : Matrix (Fin m) (Fin n) ℤ
  L : Matrix (Fin n) (Fin n) ℤ
  R : Matrix (Fin n) (Fin m) ℤ

variable {A : Matrix (Fin m) (Fin m) ℤ} {B : Matrix (Fin m) (Fin n) ℤ}
  {P : Basis m n}

/-- The first identity checks every proposed lift. The second excludes
proper sublattices even when each individual column is primitive. -/
structure Valid (P : Basis m n) (A : Matrix (Fin m) (Fin m) ℤ)
    (B : Matrix (Fin m) (Fin n) ℤ) : Prop where
  unique : A.det ≠ 0
  lifts : A * P.U = B * P.V
  inverse : P.L * P.V + P.R * P.U = 1

theorem Valid.full_rank (h : Valid P A B) : P.V.det ≠ 0 := by
  have he : (A.det • P.L + P.R * (A.adjugate * B)) * P.V =
      A.det • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← h.lifts,
      ← Matrix.mul_assoc A.adjugate, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, ← smul_add, h.inverse]
  have hd := congrArg Matrix.det he
  rw [Matrix.det_mul, det_smul, det_one, mul_one] at hd
  intro hz
  rw [hz, mul_zero] at hd
  exact pow_ne_zero _ h.unique hd.symm

private lemma cancel {x y : Fin m → ℤ} (ha : A.det ≠ 0)
    (h : A *ᵥ x = A *ᵥ y) : x = y := by
  have he := congrArg (fun v => A.adjugate *ᵥ v) h
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec] at he
  exact smul_right_injective _ ha he

/-- Recover the exact integer coordinates of every solution, without division. -/
theorem Valid.recover (h : Valid P A B) {x : Fin n → ℤ} {y : Fin m → ℤ}
    (hy : A *ᵥ y = B *ᵥ x) :
    let c := P.L *ᵥ x + P.R *ᵥ y
    P.V *ᵥ c = x ∧ P.U *ᵥ c = y := by
  intro c
  let w := P.V.adjugate *ᵥ x
  have hv : P.V *ᵥ w = P.V.det • x := by
    unfold w
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  have hu : P.U *ᵥ w = P.V.det • y := by
    apply cancel h.unique
    rw [mulVec_mulVec, h.lifts, ← mulVec_mulVec, hv, mulVec_smul, mulVec_smul, hy]
  have hw : P.V.det • c = w := by
    unfold c
    rw [smul_add, ← mulVec_smul, ← mulVec_smul, ← hv, ← hu,
      mulVec_mulVec w P.L, mulVec_mulVec w P.R, ← add_mulVec, h.inverse, one_mulVec]
  constructor
  · apply smul_right_injective _ h.full_rank
    dsimp only
    rw [← mulVec_smul, hw, hv]
  · apply smul_right_injective _ h.full_rank
    dsimp only
    rw [← mulVec_smul, hw, hu]

theorem Valid.integral_iff (h : Valid P A B) (x : Fin n → ℤ) :
    (∃ y, A *ᵥ y = B *ᵥ x) ↔ ∃ c, P.V *ᵥ c = x := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨_, (h.recover hy).1⟩
  · rintro ⟨c, rfl⟩
    exact ⟨P.U *ᵥ c, by rw [mulVec_mulVec, h.lifts, mulVec_mulVec]⟩

private lemma in_basis_iff (h : Valid P A B) (x : Fin n → ℤ) :
    (∃ c, P.V *ᵥ c = x) ↔ ∀ i, P.V.det ∣ (P.V.adjugate *ᵥ x) i := by
  constructor
  · rintro ⟨c, rfl⟩
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    exact fun i => ⟨c i, rfl⟩
  · intro hv
    choose c hc using hv
    refine ⟨c, smul_right_injective _ h.full_rank ?_⟩
    have he : P.V.adjugate *ᵥ x = P.V.det • c := funext hc
    dsimp only
    rw [← mulVec_smul, ← he, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]

/-- An integer query on the terminal lattice at any specified precision. -/
theorem Valid.fixed_iff (h : Valid P A B) (e : ℕ) (x : Fin n → ℤ) :
    (∃ y, A *ᵥ y = (2 : ℤ) ^ e • (B *ᵥ x)) ↔
      ∀ i, P.V.det ∣ 2 ^ e * (P.V.adjugate *ᵥ x) i := by
  rw [← mulVec_smul, h.integral_iff, in_basis_iff h, mulVec_smul]
  rfl

/-- Split the terminal determinant once. The odd part decides acceptance
for every drive, and the power of two supplies a sufficient precision. -/
theorem Valid.dyadic_iff {k : ℕ} {d : ℤ} (h : Valid P A B) (hd : Odd d)
    (hf : P.V.det = 2 ^ k * d) (x : Fin n → ℤ) :
    (∃ e : ℕ, ∃ y, A *ᵥ y = (2 : ℤ) ^ e • (B *ᵥ x)) ↔
      ∀ i, d ∣ (P.V.adjugate *ᵥ x) i := by
  simp only [h.fixed_iff, hf]
  constructor
  · rintro ⟨e, he⟩ i
    exact (Int.isCoprime_two_right.mpr hd).pow_right.dvd_of_dvd_mul_left
      ((dvd_mul_left _ _).trans (he i))
  · exact fun h => ⟨k, fun i => mul_dvd_mul dvd_rfl (h i)⟩

/-- Two patches sharing a terminal drive can use the same dyadic precision.
No common denominator needs to be guessed by the caller. -/
theorem Valid.shared_iff {m' : ℕ} {A' : Matrix (Fin m') (Fin m') ℤ}
    {B' : Matrix (Fin m') (Fin n) ℤ} {P' : Basis m' n}
    (h : Valid P A B) (h' : Valid P' A' B') {k k' : ℕ} {d d' : ℤ}
    (hd : Odd d) (hf : P.V.det = 2 ^ k * d)
    (hd' : Odd d') (hf' : P'.V.det = 2 ^ k' * d') (x : Fin n → ℤ) :
    (∃ e : ℕ, (∃ y, A *ᵥ y = (2 : ℤ) ^ e • (B *ᵥ x)) ∧
      ∃ y', A' *ᵥ y' = (2 : ℤ) ^ e • (B' *ᵥ x)) ↔
      (∀ i, d ∣ (P.V.adjugate *ᵥ x) i) ∧ (∀ i, d' ∣ (P'.V.adjugate *ᵥ x) i) := by
  constructor
  · rintro ⟨e, he, he'⟩
    exact ⟨(h.dyadic_iff hd hf x).mp ⟨e, he⟩, (h'.dyadic_iff hd' hf' x).mp ⟨e, he'⟩⟩
  · rintro ⟨hx, hx'⟩
    refine ⟨max k k', (h.fixed_iff _ _).mpr fun i => ?_, (h'.fixed_iff _ _).mpr fun i => ?_⟩
    · rw [hf]
      exact mul_dvd_mul (pow_dvd_pow 2 (le_max_left _ _)) (hx i)
    · rw [hf']
      exact mul_dvd_mul (pow_dvd_pow 2 (le_max_right _ _)) (hx' i)

/-- Bind the family of right-hand sides back to the original circuit.
Only terminal coordinates are needed to test the requested drive. -/
theorem Valid.steady_iff {electrodes faces : ℕ} {c : Circuit m electrodes faces}
    {rows : ClearedRows m} (valid : rows.ValidFor c) (h : Valid P rows.matrix B)
    {k : ℕ} {d : ℤ} (hd : Odd d) (hf : P.V.det = 2 ^ k * d)
    {x : Fin n → ℤ} (drive : B *ᵥ x = rows.rhs) :
    (∃ e : ℕ, ∃ y, c.Steady (dyadicPotential e y)) ↔ ∀ i, d ∣ (P.V.adjugate *ᵥ x) i := by
  rw [← h.dyadic_iff hd hf x, drive]
  simp only [rows.steady_iff_numerator c valid]
  rfl

end Max.TerminalLiftLattice
