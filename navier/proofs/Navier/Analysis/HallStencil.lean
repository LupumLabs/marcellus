import Navier.Analysis.HallTrial
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Physical Hall stencils on the periodic cycle

All matrix entries are on the original sites, including the two deleted
frequencies. A signed integer offset records both the length bound and the
parity of a path before reduction modulo the number of sites.
-/

namespace Navier.Analysis.Hall.Stencil

open Matrix
open scoped Polynomial

set_option autoImplicit false
noncomputable section

abbrev Block (n : ℕ) := Matrix (ZMod n) (ZMod n) ℝ

variable {n : ℕ} [NeZero n]

def distance (i j : ZMod n) : ℕ := min (j - i).val (i - j).val

/-- Every nonzero coefficient has an offset of the given parity with
absolute value at most R. This also allows wraparound and coincident paths. -/
def Offsets (A : Block n) (R : ℕ) (parity : ℤ) : Prop :=
  ∀ i j, A i j ≠ 0 → ∃ k : ℤ, k.natAbs ≤ R ∧ k % 2 = parity ∧ j - i = (k : ZMod n)

def Radius (A : Block n) (R : ℕ) : Prop := ∀ i j, R < distance i j → A i j = 0

omit [NeZero n] in
theorem Offsets.radius {A : Block n} {R : ℕ} {e : ℤ} (h : Offsets A R e) : Radius A R := by
  intro i j far
  by_contra ne
  obtain ⟨k, hk, _, he⟩ := h i j ne
  apply (not_le.mpr far)
  unfold distance
  refine le_trans ?_ hk
  rcases le_total 0 k with hpos | hneg
  · apply min_le_of_left_le
    rw [he, show (k : ZMod n) = (k.natAbs : ZMod n) by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hpos], ZMod.val_natCast]
    exact Nat.mod_le _ _
  · apply min_le_of_right_le
    rw [← neg_sub, he, ← Int.cast_neg, show ((-k : ℤ) : ZMod n) = (k.natAbs : ZMod n) by
      rw [← Int.natAbs_neg, ← Int.cast_natCast, Int.natAbs_of_nonneg (neg_nonneg.mpr hneg)],
      ZMod.val_natCast]
    exact Nat.mod_le _ _

/-- On cycles of even order the offset parity is intrinsic to the sites. -/
theorem Offsets.parity {A : Block n} {R : ℕ} {e : ℤ} (h : Offsets A R e) (hn : 2 ∣ n)
    {i j : ZMod n} (hij : A i j ≠ 0) : ((j.val : ℤ) - i.val) % 2 = e := by
  obtain ⟨k, _, hk, he⟩ := h i j hij
  have eq : (((j.val : ℤ) - i.val : ℤ) : ZMod n) = (k : ZMod n) := by
    simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, he]
  have eq' := congrArg (ZMod.castHom hn (ZMod 2)) eq
  rw [map_intCast, map_intCast] at eq'
  exact ((ZMod.intCast_eq_intCast_iff' _ _ 2).mp eq').trans hk

private theorem offsets_mul {A B : Block n} {r t : ℕ} {e f : ℤ}
    (ha : Offsets A r e) (hb : Offsets B t f) : Offsets (A * B) (r + t) ((e + f) % 2) := by
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  obtain ⟨a, har, hae, ha'⟩ := ha i l (left_ne_zero_of_mul hl)
  obtain ⟨b, hbt, hbf, hb'⟩ := hb l j (right_ne_zero_of_mul hl)
  refine ⟨a + b, (Int.natAbs_add_le a b).trans (Nat.add_le_add har hbt), ?_, ?_⟩
  · rw [Int.add_emod, hae, hbf]
  · rw [Int.cast_add, ← ha', ← hb']
    abel

/-- Centered first difference on the ambient periodic sites. -/
def C (n : ℕ) : Block n := Matrix.of fun i j =>
  (if j = i + 1 then 1 / 2 else 0) - (if j = i - 1 then 1 / 2 else 0)

def H (n : ℕ) [NeZero n] : Block n := -(C n ^ 2)

def even (n : ℕ) [NeZero n] (p : ℝ[X]) : Block n := Polynomial.aeval (H n) p

def odd (n : ℕ) [NeZero n] (p : ℝ[X]) : Block n := C n * even n p

theorem C_apply (x : ZMod n → ℝ) (i : ZMod n) :
    (C n *ᵥ x) i = (x (i + 1) - x (i - 1)) / 2 := by
  simp [mulVec, dotProduct, C, sub_mul, ite_mul, Finset.sum_sub_distrib]
  ring

omit [NeZero n] in
private theorem C_offsets : Offsets (C n) 1 1 := by
  intro i j ne
  by_cases h : j = i + 1
  · exact ⟨1, by decide, by decide, by simp [h]⟩
  by_cases g : j = i - 1
  · exact ⟨-1, by decide, by decide, by rw [g, Int.cast_neg, Int.cast_one]; abel⟩
  exact (ne (by simp [C, h, g])).elim

private theorem H_offsets : Offsets (H n) 2 0 := by
  intro i j hij
  apply offsets_mul C_offsets C_offsets i j
  simpa only [H, sq, Matrix.neg_apply, neg_ne_zero] using hij

private theorem pow_offsets (k : ℕ) : Offsets (H n ^ k) (2 * k) 0 := by
  induction k with
  | zero =>
    intro i j hij
    have he : i = j := by by_contra h; simp [h] at hij
    exact ⟨0, by simp, rfl, by simp [he]⟩
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    exact offsets_mul ih H_offsets

theorem even_offsets {p : ℝ[X]} {d : ℕ} (deg : p.natDegree ≤ d) :
    Offsets (even n p) (2 * d) 0 := by
  intro i j hij
  rw [even, Polynomial.aeval_eq_sum_range, Matrix.sum_apply] at hij
  obtain ⟨k, hk, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  have le : k ≤ d := (Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans deg
  obtain ⟨z, hz, he, hj⟩ := pow_offsets (n := n) k i j
    (by intro hzero; simp [hzero] at h)
  exact ⟨z, hz.trans (Nat.mul_le_mul_left 2 le), he, hj⟩

theorem odd_offsets {p : ℝ[X]} {d : ℕ} (deg : p.natDegree ≤ d) :
    Offsets (odd n p) (2 * d + 1) 1 := by
  rw [add_comm]
  exact offsets_mul C_offsets (even_offsets deg)

omit [NeZero n] in
theorem C_transpose : (C n)ᵀ = -C n := by
  ext i j
  have hp : i = j + 1 ↔ j = i - 1 := by rw [eq_sub_iff_add_eq, eq_comm]
  have hm : i = j - 1 ↔ j = i + 1 := by rw [eq_sub_iff_add_eq, eq_comm]
  simp only [Matrix.transpose_apply, C, of_apply, hp, hm, Matrix.neg_apply, neg_sub]

theorem H_transpose : (H n)ᵀ = H n := by
  rw [H, sq, transpose_neg, transpose_mul, C_transpose, neg_mul_neg]

theorem even_transpose (p : ℝ[X]) : (even n p)ᵀ = even n p := by
  simp only [even, Polynomial.aeval_eq_sum_range, transpose_sum, transpose_smul, transpose_pow,
    H_transpose]

theorem odd_transpose (p : ℝ[X]) : (odd n p)ᵀ = -odd n p := by
  have h : Commute (C n) (H n) := ((Commute.refl _).pow_right 2).neg_right
  have hp : Commute (C n) (even n p) := by
    rw [even, Polynomial.aeval_eq_sum_range]
    show C n * _ = _ * C n
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => ((h.pow_right k).smul_right (p.coeff k)).eq
  rw [odd, transpose_mul, even_transpose, C_transpose, mul_neg, hp.eq]

abbrev Site (n : ℕ) := Fin 4 × ZMod n

/-- The four fields are magnetic x, velocity x, magnetic y, velocity y.
The upper odd blocks carry C and the lower odd blocks carry -C. -/
def blocks (n : ℕ) [NeZero n] (c u z f : ℝ[X]) : Fin 4 → Fin 4 → Block n :=
  fun a b => match a.val, b.val with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => (6 / 5 : ℝ) • (1 : Block n)
  | 0, 1 => odd n c
  | 1, 0 => -odd n c
  | 0, 2 | 2, 0 => even n u
  | 1, 3 | 3, 1 => even n z
  | 2, 3 => odd n f
  | 3, 2 => -odd n f
  | _, _ => 0

def ambient (n : ℕ) [NeZero n] (c u z f : ℝ[X]) : Matrix (Site n) (Site n) ℝ :=
  Matrix.of fun i j => blocks n c u z f i.1 j.1 i.2 j.2

def Supported (A : Matrix (Site n) (Site n) ℝ) (R : ℕ) : Prop :=
  ∀ i j, R < distance i.2 j.2 → A i j = 0

theorem symmetric (c u z f : ℝ[X]) :
    (ambient n c u z f)ᵀ = ambient n c u z f := by
  have h (a b : Fin 4) : (blocks n c u z f b a)ᵀ = blocks n c u z f a b := by
    fin_cases a <;> fin_cases b <;> simp [blocks, even_transpose, odd_transpose]
  ext i j
  exact congrArg (fun A : Block n => A i.2 j.2) (h i.1 j.1)

/-- Ambient support for either even or odd communication radii. -/
theorem supported {c u z f : ℝ[X]} {R a b : ℕ} (hc : c.natDegree ≤ a)
    (hu : u.natDegree ≤ b) (hz : z.natDegree ≤ b) (hf : f.natDegree ≤ a)
    (ha : 2 * a + 1 ≤ R) (hb : 2 * b ≤ R) : Supported (ambient n c u z f) R := by
  rintro ⟨r, i⟩ ⟨s, j⟩ far
  change R < distance i j at far
  have ne : i ≠ j := by
    rintro rfl
    simp [distance] at far
  have ec := (odd_offsets hc).radius i j (ha.trans_lt far)
  have ef := (odd_offsets hf).radius i j (ha.trans_lt far)
  have eu := (even_offsets hu).radius i j (hb.trans_lt far)
  have ez := (even_offsets hz).radius i j (hb.trans_lt far)
  fin_cases r <;> fin_cases s <;> simp [ambient, blocks, ne, ec, ef, eu, ez]

theorem radius442 {c u z f : ℝ[X]} (hc : c.natDegree ≤ 220) (hu : u.natDegree ≤ 221)
    (hz : z.natDegree ≤ 221) (hf : f.natDegree ≤ 220) :
    Supported (ambient 1200 c u z f) 442 :=
  supported hc hu hz hf (by decide) (by decide)

end
end Navier.Analysis.Hall.Stencil

/-- info: 'Navier.Analysis.Hall.Stencil.Offsets.radius' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.Offsets.radius

/-- info: 'Navier.Analysis.Hall.Stencil.Offsets.parity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.Offsets.parity

/-- info: 'Navier.Analysis.Hall.Stencil.C_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.C_apply

/-- info: 'Navier.Analysis.Hall.Stencil.even_offsets' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.even_offsets

/-- info: 'Navier.Analysis.Hall.Stencil.odd_offsets' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.odd_offsets

/-- info: 'Navier.Analysis.Hall.Stencil.C_transpose' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.C_transpose

/-- info: 'Navier.Analysis.Hall.Stencil.H_transpose' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.H_transpose

/-- info: 'Navier.Analysis.Hall.Stencil.even_transpose' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.even_transpose

/-- info: 'Navier.Analysis.Hall.Stencil.odd_transpose' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.odd_transpose

/-- info: 'Navier.Analysis.Hall.Stencil.symmetric' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.symmetric

/-- info: 'Navier.Analysis.Hall.Stencil.supported' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.supported

/-- info: 'Navier.Analysis.Hall.Stencil.radius442' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.radius442
