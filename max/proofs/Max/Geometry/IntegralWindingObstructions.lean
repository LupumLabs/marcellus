import Max.Geometry.WindingTopology
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Projective
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Integral fillings of finite winding equations

A scaled generalized inverse gives a finite test for whether an integer matrix has an
integer potential for a given target. Its numerator and positive denominator certify
two integer identities. The remaining test is solvability in one residue ring, or
equivalently in the residue rings at the prime powers in that denominator.

A signed four-column matrix realizes a rationally filled pair with unit cut. Its target
has a solution in every prime field and a separating row modulo four. This example
specifies algebraic coordinates. Realization by a geometric cell complex is a separate input.
-/

namespace Max.IntegralWindingObstructions

open Matrix

set_option autoImplicit false

variable {m n : Type*} [Fintype n]

/-- The given integer coefficients and target, interpreted in a coefficient ring. -/
def SolvableOver (R : Type*) [CommRing R] (A : Matrix m n ℤ) (b : m → ℤ) : Prop :=
  ∃ x : n → R, A.map (Int.castRingHom R) *ᵥ x = fun i => (b i : R)

private theorem cast_mulVec (R : Type*) [CommRing R] (A : Matrix m n ℤ) (x : n → ℤ) :
    A.map (Int.castRingHom R) *ᵥ (fun j => (x j : R)) = fun i => ((A *ᵥ x) i : R) :=
  funext fun i => ((Int.castRingHom R).map_mulVec A x i).symm

omit [Fintype n] in
private theorem cast_smul_matrix (R : Type*) [CommRing R] (A : Matrix m n ℤ) (d : ℕ) :
    ((d : ℤ) • A).map (Int.castRingHom R) = (d : R) • A.map (Int.castRingHom R) := by
  ext i j
  simp

private theorem cast_smul_vector (R : Type*) [CommRing R] (b : m → ℤ) (d : ℕ) :
    (fun i => (((d : ℤ) • b) i : R)) = (d : R) • (fun i => (b i : R)) := by
  funext i
  simp

/-- An integral solution reduces to a solution in every coefficient ring. -/
theorem solvableOver_of_integral (R : Type*) [CommRing R] (A : Matrix m n ℤ) (b : m → ℤ)
    (sol : ∃ x, A *ᵥ x = b) : SolvableOver R A b := by
  obtain ⟨x, rfl⟩ := sol
  exact ⟨_, cast_mulVec R A x⟩

/-- A modular solution is exactly an integer potential with a residual divisible by the modulus. -/
theorem modular_iff_residual (A : Matrix m n ℤ) (b : m → ℤ) (d : ℕ) :
    SolvableOver (ZMod d) A b ↔ ∃ (x : n → ℤ) (z : m → ℤ), b = A *ᵥ x + (d : ℤ) • z := by
  constructor
  · rintro ⟨y, hy⟩
    choose x hx using fun j => ZMod.intCast_surjective (y j)
    have reduced : (fun i => ((A *ᵥ x) i : ZMod d)) = fun i => (b i : ZMod d) := by
      rw [← cast_mulVec, funext hx, hy]
    have dvd (i : m) : (d : ℤ) ∣ b i - (A *ᵥ x) i := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [Int.cast_sub, congrFun reduced i, sub_self]
    choose z hz using dvd
    refine ⟨x, z, funext fun i => ?_⟩
    simpa [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, add_comm] using
      (sub_eq_iff_eq_add.mp (hz i))
  · rintro ⟨x, z, rfl⟩
    refine ⟨fun j => (x j : ZMod d), ?_⟩
    rw [cast_mulVec]
    funext i
    simp [zsmul_eq_mul]

variable [Fintype m]

/-- An integer numerator for a rational generalized inverse, with positive denominator. -/
structure ScaledInverse (A : Matrix m n ℤ) where
  modulus : ℕ
  positive : 0 < modulus
  numerator : Matrix n m ℤ
  identity : A * numerator * A = (modulus : ℤ) • A

namespace ScaledInverse

variable {A : Matrix m n ℤ} (C : ScaledInverse A) (b : m → ℤ)

/-- Test rational image membership by evaluating the supplied numerator on the target. -/
def OnRange : Prop := (A * C.numerator) *ᵥ b = (C.modulus : ℤ) • b

private theorem cast_range_identity (R : Type*) [CommRing R] (sol : SolvableOver R A b) :
    (fun i => (((A * C.numerator) *ᵥ b) i : R)) = fun i => (((C.modulus : ℤ) • b) i : R) := by
  obtain ⟨x, hx⟩ := sol
  let f := Int.castRingHom R
  have split : (A * C.numerator).map f * A.map f = (C.modulus : R) • A.map f := by
    rw [← Matrix.map_mul (f := f), C.identity, cast_smul_matrix]
  rw [← cast_mulVec, cast_smul_vector, ← hx, mulVec_mulVec, split, smul_mulVec]

/-- This integer range test is exact over any characteristic-zero field. -/
theorem onRange_iff (K : Type*) [Field K] [CharZero K] : C.OnRange b ↔ SolvableOver K A b := by
  have scalar : (C.modulus : K) ≠ 0 := Nat.cast_ne_zero.mpr C.positive.ne'
  constructor
  · intro h
    refine ⟨(C.modulus : K)⁻¹ • (fun j => ((C.numerator *ᵥ b) j : K)), ?_⟩
    rw [mulVec_smul, cast_mulVec, mulVec_mulVec, show (A * C.numerator) *ᵥ b = _ from h,
      cast_smul_vector, inv_smul_smul₀ scalar]
  · intro sol
    exact funext fun i => Int.cast_injective (α := K) (congrFun (C.cast_range_identity b K sol) i)

/-- The displayed integer correction fills the target. -/
theorem lift (target : C.OnRange b) (x : n → ℤ) (z : m → ℤ)
    (residual : b = A *ᵥ x + (C.modulus : ℤ) • z) : A *ᵥ (x + C.numerator *ᵥ z) = b := by
  have scaled : (C.modulus : ℤ) • (A *ᵥ (x + C.numerator *ᵥ z)) = (C.modulus : ℤ) • b := by
    calc
      _ = (C.modulus : ℤ) • (A *ᵥ x) + (C.modulus : ℤ) • ((A * C.numerator) *ᵥ z) := by
        rw [mulVec_add, smul_add, mulVec_mulVec]
      _ = (A * C.numerator) *ᵥ (A *ᵥ x + (C.modulus : ℤ) • z) := by
        rw [mulVec_add, mulVec_mulVec, C.identity, smul_mulVec, mulVec_smul]
      _ = _ := by
        rw [← residual]
        exact target
  have nonzero : (C.modulus : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr C.positive.ne'
  exact funext fun i => mul_left_cancel₀ nonzero (congrFun scaled i)

/-- On the rational image, one finite residue ring suffices for integral solvability. -/
theorem integral_iff_modular (target : C.OnRange b) :
    (∃ x, A *ᵥ x = b) ↔ SolvableOver (ZMod C.modulus) A b := by
  refine ⟨solvableOver_of_integral _ A b, ?_⟩
  intro h
  obtain ⟨x, z, residual⟩ := (modular_iff_residual A b C.modulus).mp h
  exact ⟨_, C.lift b target x z residual⟩

/-- The range check and one modular solve give a complete criterion for every integer target. -/
theorem integral_iff_range_and_modular :
    (∃ x, A *ᵥ x = b) ↔ C.OnRange b ∧ SolvableOver (ZMod C.modulus) A b := by
  constructor
  · intro sol
    exact ⟨(C.onRange_iff b ℚ).mpr (solvableOver_of_integral _ A b sol),
      solvableOver_of_integral _ A b sol⟩
  · rintro ⟨range, modular⟩
    exact (C.integral_iff_modular b range).mpr modular

end ScaledInverse

/-- Replay the two integer identities for a supplied numerator, modulus, and target. -/
def checkRangeCertificate (A : Matrix m n ℤ) (B : Matrix n m ℤ) (d : ℕ) (b : m → ℤ) : Bool :=
  decide (0 < d ∧ A * B * A = (d : ℤ) • A ∧ (A * B) *ᵥ b = (d : ℤ) • b)

/-- A successful replay reduces integral solvability to solving the supplied residue system. -/
theorem integral_iff_of_checkRangeCertificate (A : Matrix m n ℤ) (B : Matrix n m ℤ) (d : ℕ)
    (b : m → ℤ) (checked : checkRangeCertificate A B d b = true) :
    (∃ x, A *ᵥ x = b) ↔ SolvableOver (ZMod d) A b := by
  obtain ⟨positive, split, range⟩ := of_decide_eq_true checked
  let C : ScaledInverse A := ⟨d, positive, B, split⟩
  exact C.integral_iff_modular b range

private theorem exists_rational_inner_inverse (Q : Matrix m n ℚ) :
    ∃ G : Matrix n m ℚ, Q * G * Q = Q := by
  classical
  let F := Q.toLin'
  obtain ⟨s, hs⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  obtain ⟨r, hr⟩ := F.range.subtype.exists_leftInverse_of_injective F.range.ker_subtype
  refine ⟨LinearMap.toMatrix' (s.comp r), ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro x
  change F (s (r (F x))) = F x
  have proj : r (F x) = F.rangeRestrict x := LinearMap.congr_fun hr (F.rangeRestrict x)
  rw [proj]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (F.rangeRestrict x))

/-- Every finite integer matrix admits a scaled inverse by splitting the rational map at its image
and clearing the entry denominators of its generalized inverse. -/
theorem scaledInverse_nonempty (A : Matrix m n ℤ) : Nonempty (ScaledInverse A) := by
  let f := Int.castRingHom ℚ
  obtain ⟨G, hg⟩ := exists_rational_inner_inverse (A.map f)
  refine ⟨⟨G.den, Nat.pos_of_ne_zero G.den_ne_zero, G.num, ?_⟩⟩
  have hnum : G.num.map f = (G.den : ℚ) • G := by
    ext i j
    simpa [f, mul_comm] using (div_eq_iff (Nat.cast_ne_zero.mpr G.den_ne_zero)).mp
      (G.num_div_den i j)
  apply Matrix.map_injective (f := f) (Int.cast_injective (α := ℚ))
  change (A * G.num * A).map f = ((G.den : ℤ) • A).map f
  rw [Matrix.map_mul (f := f), Matrix.map_mul (f := f), hnum, Matrix.mul_smul, Matrix.smul_mul,
    hg, cast_smul_matrix]

/-- A single positive modulus works for every integer target in the rational image.
The modulus can be chosen using the coefficient matrix alone. -/
theorem exists_uniform_modulus (A : Matrix m n ℤ) :
    ∃ d : ℕ, 0 < d ∧ ∀ b : m → ℤ,
      (∃ x, A *ᵥ x = b) ↔ SolvableOver ℚ A b ∧ SolvableOver (ZMod d) A b := by
  obtain ⟨C⟩ := scaledInverse_nonempty A
  refine ⟨C.modulus, C.positive, fun b => ?_⟩
  rw [← C.onRange_iff b ℚ]
  exact C.integral_iff_range_and_modular b

/-- A row which annihilates every column but reads a nonzero target excludes a solution. -/
theorem not_solvableOver_of_row (R : Type*) [CommRing R] (A : Matrix m n ℤ) (b : m → ℤ)
    (r : m → R) (annihilates : r ᵥ* A.map (Int.castRingHom R) = 0)
    (separates : r ⬝ᵥ (fun i => (b i : R)) ≠ 0) : ¬ SolvableOver R A b := by
  rintro ⟨x, hx⟩
  exact separates (by rw [← hx, dotProduct_mulVec, annihilates, zero_dotProduct])

/-- A modular annihilating row certifies infeasibility over the integers. -/
theorem no_integral_of_modular_row (A : Matrix m n ℤ) (b : m → ℤ) (d : ℕ) (r : m → ZMod d)
    (annihilates : r ᵥ* A.map (Int.castRingHom (ZMod d)) = 0)
    (separates : r ⬝ᵥ (fun i => (b i : ZMod d)) ≠ 0) : ¬ ∃ x, A *ᵥ x = b := by
  intro sol
  exact not_solvableOver_of_row _ A b r annihilates separates (solvableOver_of_integral _ A b sol)

/-- Replay a row in the supplied residue ring against every column and the target. -/
def checkModularRow (A : Matrix m n ℤ) (b : m → ℤ) (d : ℕ) (r : m → ZMod d) : Bool :=
  decide (r ᵥ* A.map (Int.castRingHom (ZMod d)) = 0 ∧ r ⬝ᵥ (fun i => (b i : ZMod d)) ≠ 0)

theorem checkModularRow_sound (A : Matrix m n ℤ) (b : m → ℤ) (d : ℕ) (r : m → ZMod d)
    (checked : checkModularRow A b d r = true) : ¬ ∃ x, A *ᵥ x = b := by
  obtain ⟨annihilates, separates⟩ := of_decide_eq_true checked
  exact no_integral_of_modular_row A b d r annihilates separates

omit [Fintype m] in
private theorem map_row {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix m n ℤ) (x : n → R) (i : m) :
    f ((A.map (Int.castRingHom R) *ᵥ x) i) =
      (A.map (Int.castRingHom S) *ᵥ (f ∘ x)) i := by
  simp [mulVec, dotProduct]

omit [Fintype m] in
/-- The prime powers in the factorization of a positive modulus give exactly the same test. -/
theorem modular_iff_prime_powers (A : Matrix m n ℤ) (b : m → ℤ) (d : ℕ) (hd : 0 < d) :
    SolvableOver (ZMod d) A b ↔
      ∀ p : d.primeFactors, SolvableOver (ZMod ((p : ℕ) ^ d.factorization p)) A b := by
  let e := ZMod.equivPi d hd.ne'
  let component (p : d.primeFactors) := (Pi.evalRingHom _ p).comp e.toRingHom
  constructor
  · rintro ⟨x, hx⟩ p
    refine ⟨component p ∘ x, funext fun i => ?_⟩
    rw [← map_row, hx, map_intCast]
  · intro h
    choose y hy using h
    let x (j : n) := e.symm fun p => y p j
    refine ⟨x, funext fun i => e.injective (funext fun p => ?_)⟩
    change component p ((A.map (Int.castRingHom (ZMod d)) *ᵥ x) i) = component p (b i)
    rw [map_row, map_intCast]
    have images : component p ∘ x = y p := funext fun j => congrFun (e.apply_symm_apply _) p
    rw [images, hy p]

/-- Solvability over all prime powers characterizes integral solvability even with no range
hypothesis. Applying all positive moduli also detects a nonzero integer range residual. -/
theorem integral_iff_all_prime_powers (A : Matrix m n ℤ) (b : m → ℤ) :
    (∃ x, A *ᵥ x = b) ↔
      ∀ (p : ℕ), p.Prime → ∀ k : ℕ, 0 < k → SolvableOver (ZMod (p ^ k)) A b := by
  refine ⟨fun sol p _ k _ => solvableOver_of_integral _ A b sol, ?_⟩
  intro h
  obtain ⟨C⟩ := scaledInverse_nonempty A
  have every (d : ℕ) (hd : 0 < d) : SolvableOver (ZMod d) A b :=
    (modular_iff_prime_powers A b d hd).mpr fun p =>
      let hp := Nat.prime_of_mem_primeFactors p.2
      h p hp _ (hp.factorization_pos_of_dvd hd.ne' (Nat.dvd_of_mem_primeFactors p.2))
  apply (C.integral_iff_range_and_modular b).mpr
  refine ⟨funext fun i => ?_, every _ C.positive⟩
  let t := ((A * C.numerator) *ᵥ b) i - ((C.modulus : ℤ) • b) i
  let q := t.natAbs + 1
  have eqmod := congrFun (C.cast_range_identity b (ZMod q) (every q (Nat.succ_pos _))) i
  have dvd : (q : ℤ) ∣ t := (ZMod.intCast_zmod_eq_zero_iff_dvd t q).mp (by
    change ((_ - _ : ℤ) : ZMod q) = 0
    rw [Int.cast_sub, eqmod, sub_self])
  apply sub_eq_zero.mp
  change t = 0
  by_contra nonzero
  have le := Nat.le_of_dvd (Int.natAbs_pos.mpr nonzero) (Int.natAbs_dvd_natAbs.mpr dvd)
  exact (Nat.not_succ_le_self t.natAbs) le

namespace FourColumn

/-- A common cut row, three adjacent differences, and the sum of all four potentials. -/
def curl : Matrix (Fin 5) (Fin 4) ℤ :=
  ![![0, 0, 0, 0], ![1, -1, 0, 0], ![0, 1, -1, 0], ![0, 0, 1, -1], ![1, 1, 1, 1]]

def target : Fin 5 → ℤ := ![0, 0, 0, 0, 2]

/-- Both currents have cut one. Their difference has two units in the sum row. -/
def pair : WindingTopology.PairCertificate (Fin 5) (Fin 4) (Fin 1) where
  curl := curl.map (Int.castRingHom ℚ)
  divergence := 0
  cut := ![1, 0, 0, 0, 0]
  thin := ![1, 0, 0, 0, 2]
  broad := ![1, 0, 0, 0, 0]
  filling := fun _ => 1 / 2

theorem rational_pair : pair.check = true ∧ pair.thin - pair.broad = fun i => (target i : ℚ) := by
  decide +kernel

theorem rational_fills : SolvableOver ℚ curl target :=
  ⟨pair.filling, ((WindingTopology.PairCertificate.check_iff pair).mp
    rational_pair.1).fills.symm.trans rational_pair.2⟩

/-- The four rows recover each potential multiplied by four from the given differences and sum. -/
def scaledInverse : ScaledInverse curl where
  modulus := 4
  positive := by decide
  numerator := ![![0, 3, 2, 1, 1], ![0, -1, 2, 1, 1], ![0, -1, -2, 1, 1], ![0, -1, -2, -3, 1]]
  identity := by decide +kernel

private theorem constant_fills {R : Type*} [CommRing R] (a : R) (sum : a + a + a + a = 2) :
    SolvableOver R curl target := by
  refine ⟨fun _ => a, funext fun i => ?_⟩
  fin_cases i <;> simp [curl, target, mulVec, dotProduct, Fin.sum_univ_four, sum]

/-- Modulo two the target vanishes. At every other prime the constant half is a solution. -/
theorem every_prime_field (p : ℕ) [Fact p.Prime] : SolvableOver (ZMod p) curl target := by
  by_cases zero : (2 : ZMod p) = 0
  · exact constant_fills 0 (by simp [zero])
  · let a := (2 : ZMod p)⁻¹
    have half : (2 : ZMod p) * a = 1 := mul_inv_cancel₀ zero
    apply constant_fills a
    calc
      _ = 2 * (2 * a) := by ring
      _ = 2 := by rw [half, mul_one]

def row : Fin 5 → ZMod 4 := ![0, 3, 2, 1, 1]

/-- The same row evaluates to zero on every column and to two on the target modulo four. -/
theorem mod_four_row : row ᵥ* curl.map (Int.castRingHom (ZMod 4)) = 0 ∧
    row ⬝ᵥ (fun i => (target i : ZMod 4)) = 2 := by decide +kernel

/-- Four is the least possible positive modulus of a scaled inverse for this matrix. -/
theorem four_dvd_modulus (C : ScaledInverse curl) : 4 ∣ C.modulus := by
  let unitSum : Fin 5 → ℤ := ![0, 0, 0, 0, 1]
  have q : SolvableOver ℚ curl unitSum := ⟨fun _ => 1 / 4, by decide +kernel⟩
  have range := (C.onRange_iff unitSum ℚ).mpr q
  have filled : ∃ x, curl *ᵥ x = (C.modulus : ℤ) • unitSum := by
    refine ⟨C.numerator *ᵥ unitSum, ?_⟩
    rw [mulVec_mulVec]
    exact range
  obtain ⟨x, hx⟩ := solvableOver_of_integral (ZMod 4) curl _ filled
  have zero : row ⬝ᵥ (fun i => (((C.modulus : ℤ) • unitSum) i : ZMod 4)) = 0 := by
    rw [← hx, dotProduct_mulVec, mod_four_row.1, zero_dotProduct]
  have one : row ⬝ᵥ (fun i => (unitSum i : ZMod 4)) = 1 := by decide +kernel
  rw [cast_smul_vector, dotProduct_smul, one, smul_eq_mul, mul_one] at zero
  exact (ZMod.natCast_eq_zero_iff _ _).mp zero

theorem mod_four_obstruction :
    ¬ SolvableOver (ZMod 4) curl target ∧ ¬ ∃ x, curl *ᵥ x = target := by
  have separates : row ⬝ᵥ (fun i => (target i : ZMod 4)) ≠ 0 := by
    rw [mod_four_row.2]
    decide
  exact ⟨not_solvableOver_of_row _ _ _ row mod_four_row.1 separates,
    no_integral_of_modular_row _ _ 4 row mod_four_row.1 separates⟩

/-- This target agrees with zero modulo four and has nonzero value in the zero row. -/
def outside : Fin 5 → ℤ := ![4, 0, 0, 0, 0]

/-- Even the certified modulus can accept a target outside the rational image. -/
theorem range_test_required :
    SolvableOver (ZMod 4) curl outside ∧ ¬ scaledInverse.OnRange outside ∧
      ¬ SolvableOver ℚ curl outside ∧ ¬ ∃ x, curl *ᵥ x = outside := by
  have fails : ¬ scaledInverse.OnRange outside := by
    change (curl * scaledInverse.numerator) *ᵥ outside ≠ (4 : ℤ) • outside
    decide +kernel
  have noRat := fun h => fails ((scaledInverse.onRange_iff outside ℚ).mpr h)
  exact ⟨⟨0, by decide +kernel⟩, fails, noRat,
    fun sol => noRat (solvableOver_of_integral _ _ _ sol)⟩

/-- The same numerator passes both identities for the rationally filled target. The row certifies
its integral obstruction, and the integer range test rejects the zero-row counterexample. -/
theorem certificate_replays :
    checkRangeCertificate curl scaledInverse.numerator 4 target = true ∧
      checkModularRow curl target 4 row = true ∧
      checkRangeCertificate curl scaledInverse.numerator 4 outside = false := by decide +kernel

end FourColumn

end Max.IntegralWindingObstructions

/-- info: 'Max.IntegralWindingObstructions.solvableOver_of_integral' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IntegralWindingObstructions.solvableOver_of_integral

/-- info: 'Max.IntegralWindingObstructions.modular_iff_residual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IntegralWindingObstructions.modular_iff_residual

/-- info: 'Max.IntegralWindingObstructions.ScaledInverse.onRange_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IntegralWindingObstructions.ScaledInverse.onRange_iff

/-- info: 'Max.IntegralWindingObstructions.ScaledInverse.lift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IntegralWindingObstructions.ScaledInverse.lift

/-- info: 'Max.IntegralWindingObstructions.ScaledInverse.integral_iff_modular' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IntegralWindingObstructions.ScaledInverse.integral_iff_modular

/-- info: 'Max.IntegralWindingObstructions.ScaledInverse.integral_iff_range_and_modular' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IntegralWindingObstructions.ScaledInverse.integral_iff_range_and_modular

/-- info: 'Max.IntegralWindingObstructions.integral_iff_of_checkRangeCertificate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IntegralWindingObstructions.integral_iff_of_checkRangeCertificate

/-- info: 'Max.IntegralWindingObstructions.scaledInverse_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IntegralWindingObstructions.scaledInverse_nonempty

/-- info: 'Max.IntegralWindingObstructions.exists_uniform_modulus' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IntegralWindingObstructions.exists_uniform_modulus

/-- info: 'Max.IntegralWindingObstructions.not_solvableOver_of_row' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IntegralWindingObstructions.not_solvableOver_of_row

/-- info: 'Max.IntegralWindingObstructions.no_integral_of_modular_row' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IntegralWindingObstructions.no_integral_of_modular_row

/-- info: 'Max.IntegralWindingObstructions.checkModularRow_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IntegralWindingObstructions.checkModularRow_sound

/-- info: 'Max.IntegralWindingObstructions.modular_iff_prime_powers' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IntegralWindingObstructions.modular_iff_prime_powers

/-- info: 'Max.IntegralWindingObstructions.integral_iff_all_prime_powers' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IntegralWindingObstructions.integral_iff_all_prime_powers

/-- info: 'Max.IntegralWindingObstructions.FourColumn.rational_pair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IntegralWindingObstructions.FourColumn.rational_pair

/-- info: 'Max.IntegralWindingObstructions.FourColumn.rational_fills' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IntegralWindingObstructions.FourColumn.rational_fills

/-- info: 'Max.IntegralWindingObstructions.FourColumn.every_prime_field' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IntegralWindingObstructions.FourColumn.every_prime_field

/-- info: 'Max.IntegralWindingObstructions.FourColumn.mod_four_row' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IntegralWindingObstructions.FourColumn.mod_four_row

/-- info: 'Max.IntegralWindingObstructions.FourColumn.four_dvd_modulus' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IntegralWindingObstructions.FourColumn.four_dvd_modulus

/-- info: 'Max.IntegralWindingObstructions.FourColumn.mod_four_obstruction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IntegralWindingObstructions.FourColumn.mod_four_obstruction

/-- info: 'Max.IntegralWindingObstructions.FourColumn.range_test_required' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IntegralWindingObstructions.FourColumn.range_test_required

/-- info: 'Max.IntegralWindingObstructions.FourColumn.certificate_replays' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IntegralWindingObstructions.FourColumn.certificate_replays
