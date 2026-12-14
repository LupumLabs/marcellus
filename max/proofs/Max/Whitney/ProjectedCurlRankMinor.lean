import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp

/-!
# A rank minor clears a projected rational solution

The minor and Cramer numerators are computed in the integers. A full-rank
minor makes the selected rows sufficient to replay the complete work system.
All solutions have the same projected output when the projection kills its kernel.
-/

namespace Max.ProjectedCurlRankMinor

open Matrix
open scoped Matrix

set_option autoImplicit false

noncomputable section

variable {m n k f : Type*}

/-- View integer matrix coefficients as rationals for solving the system. -/
def rationalMatrix (B : Matrix m n ℤ) : Matrix m n ℚ :=
  B.map (Int.castRingHom ℚ)

/-- A single scale gives integral numerators for the entire vector. -/
def Clears (d : ℕ) (x : n → ℚ) : Prop :=
  ∃ a : n → ℤ, ∀ j, (d : ℚ) * x j = a j

/-- A positive integer clearing a rational is a multiple of its reduced denominator. -/
theorem den_dvd_of_mul_eq_int {d : ℕ} {x : ℚ} {a : ℤ}
    (positive : 0 < d) (cleared : (d : ℚ) * x = a) : x.den ∣ d := by
  have repr : x = (a : ℚ) / (d : ℚ) := by
    apply (eq_div_iff (by exact_mod_cast positive.ne' : (d : ℚ) ≠ 0)).mpr
    rw [mul_comm, cleared]
  have divides := Rat.den_dvd a (d : ℤ)
  rw [← Rat.intCast_div_eq_divInt, Int.cast_natCast, ← repr] at divides
  exact_mod_cast divides

/-- Clearing the vector bounds its least common reduced denominator by divisibility. -/
theorem lcm_den_dvd_of_clears [Fintype n] {d : ℕ} {x : n → ℚ}
    (hd : 0 < d) (h : Clears d x) : Finset.univ.lcm (fun j => (x j).den) ∣ d := by
  obtain ⟨a, ha⟩ := h
  apply Finset.lcm_dvd
  intro j _
  exact den_dvd_of_mul_eq_int hd (ha j)

/-- Extend a vector on selected columns by zero. -/
def onColumns [Fintype k] [DecidableEq n] (cols : k ↪ n) (a : k → ℤ) : n → ℤ :=
  ∑ j, Pi.single (cols j) (a j)

private theorem onColumns_zero [Fintype k] [DecidableEq n] (cols : k ↪ n) (a : k → ℤ)
    {j : n} (hj : j ∉ Set.range cols) : onColumns cols a j = 0 := by
  simp only [onColumns, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => Pi.single_eq_of_ne (fun he => hj ⟨i, he.symm⟩) _

private theorem mulVec_onColumns [Fintype n] [Fintype k] [DecidableEq n]
    (B : Matrix m n ℤ) (cols : k ↪ n) (a : k → ℤ) :
    B *ᵥ onColumns cols a = (B.submatrix id cols) *ᵥ a := by
  rw [onColumns, mulVec_sum]
  funext i
  simp only [Finset.sum_apply, mulVec_single, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, col_apply]
  rfl

/-- Integral matrix projection preserves a common clearing factor. -/
theorem clears_mulVec [Fintype n] (L : Matrix f n ℤ) {d : ℕ} {x : n → ℚ} (hx : Clears d x) :
    Clears d (rationalMatrix L *ᵥ x) := by
  obtain ⟨a, ha⟩ := hx
  refine ⟨L *ᵥ a, fun i => ?_⟩
  have hv : (d : ℚ) • x = (Int.castRingHom ℚ) ∘ a := funext ha
  change ((d : ℚ) • (rationalMatrix L *ᵥ x)) i = _
  rw [← mulVec_smul, hv]
  exact ((Int.castRingHom ℚ).map_mulVec L a i).symm

/-- Coordinate restriction on the rows, applied to a matrix product. -/
private theorem row_apply [Fintype n] (B : Matrix m n ℚ) (rows : k ↪ m) (x : n → ℚ) (i : k) :
    ((B.submatrix rows id) *ᵥ x) i = (B *ᵥ x) (rows i) := rfl

/-- A row factorization certifies that matching selected rows suffices. -/
theorem row_kernel_of_factor [Fintype n] [Fintype k] (B : Matrix m n ℚ)
    (rows : k ↪ m) (H : Matrix m k ℚ) (h : B = H * B.submatrix rows id) :
    LinearMap.ker (B.submatrix rows id).mulVecLin ≤ LinearMap.ker B.mulVecLin := by
  intro w hw
  change (B.submatrix rows id) *ᵥ w = 0 at hw
  change B *ᵥ w = 0
  calc
    B *ᵥ w = (H * B.submatrix rows id) *ᵥ w := congrArg (· *ᵥ w) h
    _ = 0 := by rw [← mulVec_mulVec, hw, mulVec_zero]

/-- An invertible selected minor at the full rational rank makes row
restriction injective on the column space of the original system. -/
theorem row_kernel_of_rank [Fintype n] [Fintype k] [DecidableEq k] (B : Matrix m n ℤ)
    (rows : k ↪ m) (cols : k ↪ n) (hdet : (B.submatrix rows cols).det ≠ 0)
    (rankBound : (rationalMatrix B).rank ≤ Fintype.card k) :
    LinearMap.ker ((rationalMatrix B).submatrix rows id).mulVecLin =
      LinearMap.ker (rationalMatrix B).mulVecLin := by
  let Bq := rationalMatrix B
  let R := Bq.submatrix rows id
  let D := R.submatrix id cols
  have hd : D.det ≠ 0 := by
    change ((Int.castRingHom ℚ).mapMatrix (B.submatrix rows cols)).det ≠ 0
    rw [← RingHom.map_det]
    change ((B.submatrix rows cols).det : ℚ) ≠ 0
    exact_mod_cast hdet
  have hrank : Bq.rank ≤ R.rank :=
    rankBound.trans ((D.rank_of_isUnit (D.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd))).ge.trans
      (R.rank_submatrix_le id cols))
  have hker : LinearMap.ker Bq.mulVecLin ≤ LinearMap.ker R.mulVecLin := by
    intro w hw
    change Bq *ᵥ w = 0 at hw
    exact funext fun i => congrFun hw (rows i)
  symm
  apply Submodule.eq_of_le_of_finrank_le hker
  have hB := Bq.mulVecLin.finrank_range_add_finrank_ker
  have hR := R.mulVecLin.finrank_range_add_finrank_ker
  change Module.finrank ℚ (LinearMap.range Bq.mulVecLin) ≤
    Module.finrank ℚ (LinearMap.range R.mulVecLin) at hrank
  omega


/-- The selected solution is zero away from the minor columns. The output
and its clearing factor are shared by every rational solution. -/
def ProjectedBound [Fintype n] (B : Matrix m n ℤ) (L : Matrix f n ℤ) (g : m → ℚ)
    (cols : k ↪ n) (d : ℕ) : Prop :=
  0 < d ∧ ∃ z : n → ℚ, rationalMatrix B *ᵥ z = g ∧
    (∀ j ∉ Set.range cols, z j = 0) ∧ Clears d z ∧
    ∀ x, rationalMatrix B *ᵥ x = g →
      rationalMatrix L *ᵥ x = rationalMatrix L *ᵥ z ∧ Clears d (rationalMatrix L *ᵥ x)

/-- Replay the Cramer numerator on selected columns. Row coverage suffices
to lift the square solve to a solution of the full rectangular system. -/
theorem projected_bound_of_row_kernel [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    (B : Matrix m n ℤ) (L : Matrix f n ℤ) (g : m → ℚ) (rows : k ↪ m) (cols : k ↪ n)
    (δ : ℕ) (hδ : 0 < δ) (clearLoad : Clears δ g)
    (hdet : (B.submatrix rows cols).det ≠ 0)
    (coverage : LinearMap.ker ((rationalMatrix B).submatrix rows id).mulVecLin ≤
      LinearMap.ker (rationalMatrix B).mulVecLin)
    (consistent : ∃ x, rationalMatrix B *ᵥ x = g)
    (kills : LinearMap.ker (rationalMatrix B).mulVecLin ≤ LinearMap.ker (rationalMatrix L).mulVecLin) :
    ProjectedBound B L g cols (δ * (B.submatrix rows cols).det.natAbs) := by
  let D := B.submatrix rows cols
  let d := δ * D.det.natAbs
  have hd : 0 < d := Nat.mul_pos hδ (Int.natAbs_pos.mpr hdet)
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  obtain ⟨h, hh⟩ := clearLoad
  let a := onColumns cols (D.det.sign • D.cramer (h ∘ rows))
  have replay : (B.submatrix rows id) *ᵥ a = (D.det.natAbs : ℤ) • (h ∘ rows) := by
    dsimp only [a]
    rw [mulVec_onColumns]
    change D *ᵥ (D.det.sign • D.cramer (h ∘ rows)) = _
    rw [mulVec_smul, mulVec_cramer, smul_smul, Int.sign_mul_self]
  let z := (d : ℚ)⁻¹ • ((Int.castRingHom ℚ) ∘ a)
  have hscale : (d : ℚ) • z = (Int.castRingHom ℚ) ∘ a := by
    simp only [z, smul_smul, mul_inv_cancel₀ hdq, one_smul]
  have hclear : Clears d z := ⟨a, fun j => congrFun hscale j⟩
  let R := (rationalMatrix B).submatrix rows id
  have hsel : R *ᵥ z = g ∘ rows := by
    funext i
    apply mul_left_cancel₀ hdq
    calc
      (d : ℚ) * (R *ᵥ z) i = (R *ᵥ ((Int.castRingHom ℚ) ∘ a)) i := by
        change ((d : ℚ) • (R *ᵥ z)) i = _
        rw [← mulVec_smul, hscale]
      _ = (Int.castRingHom ℚ) (((B.submatrix rows id) *ᵥ a) i) :=
        ((Int.castRingHom ℚ).map_mulVec (B.submatrix rows id) a i).symm
      _ = (d : ℚ) * (g ∘ rows) i := by
        rw [replay]
        change ((↑D.det.natAbs * h (rows i) : ℤ) : ℚ) = (↑(δ * D.det.natAbs) : ℚ) * g (rows i)
        rw [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ← hh]
        ring
  obtain ⟨x₀, h₀⟩ := consistent
  have hs₀ : R *ᵥ x₀ = g ∘ rows := funext fun i => congrFun h₀ (rows i)
  have hz : rationalMatrix B *ᵥ z = g := by
    have hdiff : (z - x₀) ∈ LinearMap.ker R.mulVecLin := by
      change R *ᵥ (z - x₀) = 0
      rw [mulVec_sub, hsel, hs₀, sub_self]
    have hfull := coverage hdiff
    change rationalMatrix B *ᵥ (z - x₀) = 0 at hfull
    rwa [mulVec_sub, sub_eq_zero, h₀] at hfull
  refine ⟨hd, z, hz, ?_, hclear, ?_⟩
  · intro j hj
    have ha : a j = 0 := onColumns_zero cols _ hj
    simp [z, Function.comp_apply, ha]
  · intro x hx
    have hdiff : (x - z) ∈ LinearMap.ker (rationalMatrix B).mulVecLin := by
      change rationalMatrix B *ᵥ (x - z) = 0
      rw [mulVec_sub, hx, hz, sub_self]
    have hproj := kills hdiff
    change rationalMatrix L *ᵥ (x - z) = 0 at hproj
    rw [mulVec_sub, sub_eq_zero] at hproj
    exact ⟨hproj, hproj ▸ clears_mulVec L hclear⟩

/-- A nonsingular integer minor at full rational rank bounds one supported
joint solution and the unique output on the entire solution space. -/
theorem projected_rank_minor [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    (B : Matrix m n ℤ) (L : Matrix f n ℤ) (g : m → ℚ) (rows : k ↪ m) (cols : k ↪ n)
    (δ : ℕ) (hδ : 0 < δ) (clearLoad : Clears δ g)
    (hdet : (B.submatrix rows cols).det ≠ 0) (rankBound : (rationalMatrix B).rank ≤ Fintype.card k)
    (consistent : ∃ x, rationalMatrix B *ᵥ x = g)
    (kills : LinearMap.ker (rationalMatrix B).mulVecLin ≤ LinearMap.ker (rationalMatrix L).mulVecLin) :
    ProjectedBound B L g cols (δ * (B.submatrix rows cols).det.natAbs) :=
  projected_bound_of_row_kernel B L g rows cols δ hδ clearLoad hdet
    (row_kernel_of_rank B rows cols hdet rankBound).le consistent kills

/-- The common denominator formed from the *reduced* projected coordinates
divides the replay scale for any solution of the original system. -/
theorem ProjectedBound.lcm_dvd [Fintype n] [Fintype f]
    {B : Matrix m n ℤ} {L : Matrix f n ℤ} {g : m → ℚ} {cols : k ↪ n} {d : ℕ}
    (bound : ProjectedBound B L g cols d) {x : n → ℚ} (solve : rationalMatrix B *ᵥ x = g) :
    Finset.univ.lcm (fun i => ((rationalMatrix L *ᵥ x) i).den) ∣ d := by
  obtain ⟨hd, _, _, _, _, replay⟩ := bound
  exact lcm_den_dvd_of_clears hd (replay x solve).2

end

end Max.ProjectedCurlRankMinor

/-- info: 'Max.ProjectedCurlRankMinor.row_kernel_of_factor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ProjectedCurlRankMinor.row_kernel_of_factor

/-- info: 'Max.ProjectedCurlRankMinor.row_kernel_of_rank' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ProjectedCurlRankMinor.row_kernel_of_rank

/-- info: 'Max.ProjectedCurlRankMinor.projected_bound_of_row_kernel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ProjectedCurlRankMinor.projected_bound_of_row_kernel

/-- info: 'Max.ProjectedCurlRankMinor.projected_rank_minor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ProjectedCurlRankMinor.projected_rank_minor

/-- info: 'Max.ProjectedCurlRankMinor.ProjectedBound.lcm_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ProjectedCurlRankMinor.ProjectedBound.lcm_dvd
