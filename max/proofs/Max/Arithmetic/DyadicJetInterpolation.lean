import Mathlib.LinearAlgebra.Lagrange
import Max.Arithmetic.DyadicJetSlowCramer
import Max.Arithmetic.DyadicJetLagrangeOld

/-!
# Interpolate the unperturbed coefficient rows

Each degree j of the jet is a polynomial of degree j in the argument.
Its Lagrange coordinates work simultaneously on every retained row.
-/

namespace Max.Arithmetic.DyadicJetInterpolation

open Finset Matrix Polynomial DyadicJetSlow

set_option autoImplicit false

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

private theorem factorial_choose (x : ℚ) (j : ℕ) :
    (j.factorial : ℚ) * Ring.choose x j = (descPochhammer ℚ j).eval x := by
  rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
    Polynomial.descPochhammer_smeval_eq_ascPochhammer, Polynomial.ascPochhammer_smeval_eq_eval,
    descPochhammer_eval_eq_ascPochhammer]

theorem interpolate_choose (v : ι → ℚ) (hv : Function.Injective v)
    (x : ℚ) (j : ℕ) (hj : j < Fintype.card ι) :
    (∑ i, Ring.choose (v i) j * ∏ l ∈ univ.erase i, ((x-v l) / (v i-v l))) =
      Ring.choose x j := by
  have deg : (descPochhammer ℚ j).degree < ↑(univ : Finset ι).card := by
    refine degree_le_natDegree.trans_lt ?_
    rw [descPochhammer_natDegree, card_univ]
    exact_mod_cast hj
  have h := congrArg (eval x) (Lagrange.eq_interpolate hv.injOn deg)
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j) :
    (j.factorial : ℚ) ≠ 0)
  simp only [Finset.mul_sum, ← mul_assoc, factorial_choose]
  simpa only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C,
    Lagrange.basis, eval_prod, Lagrange.basisDivisor, eval_sub, eval_X,
    div_eq_inv_mul] using h.symm

open DyadicJetExchange DyadicJetScenarios DyadicJetLagrange DyadicJetIntegral

/-- Ordinary columns first, then half columns in increasing order. -/
def order (n : ℕ) (V b : ℤ) : Fin n ≃ Rows n V b :=
  (finCongr (Nat.sub_add_cancel (active_spec n V b).1).symm).trans finSumFinEquiv.symm

/-- The argument on a moving column is offset + j + 1/2. -/
def offset (n : ℕ) (b : ℤ) : ℤ := if b < 6 then -(↑(n/2) : ℤ)-1 else -(↑(n/2) : ℤ)

def old {m r : ℕ} (n : ℕ) (V b : ℤ) (tax : Bool) (i : Fin m ⊕ Fin r) : Node :=
  let w := oldWeight n V b tax i
  match i with
  | .inl x => ⟨x.val, false, w⟩
  | .inr j => ⟨(offset n b : R) + j.val, true, w⟩

def added (l : ℕ) (V : ℤ) (s : ℕ) (fee : ℕ → ℤ) (a : Fin l) : Node :=
  ⟨-((a.val : R)+1), false, newWeight V s fee a⟩

private theorem old_arg (V b : ℤ) (tax : Bool) (i : Rows n V b) :
    (old n V b tax i).arg = point (offset n b) i := by
  cases i <;> simp [old, Node.arg, point]
  ring

private theorem old_scale (V b : ℤ) (tax : Bool) (i : Rows n V b) :
    (old n V b tax i).scale = oldWeight n V b tax i := by
  cases i <;> rfl

private theorem added_arg (l : ℕ) (V : ℤ) (s : ℕ) (fee : ℕ → ℤ) (a : Fin l) :
    (added l V s fee a).arg = incoming a := by
  simp [added, Node.arg, incoming]

def basis (n : ℕ) (V b : ℤ) (tax : Bool) := old n V b tax ∘ order n V b

theorem nonsingular (d : Fin n → ℚ) (hd : ∀ i, d i ≠ 0) (V b : ℤ) (tax : Bool) :
    (columns d (basis n V b tax) 1).det ≠ 0 := by
  apply columns_ne_zero _ _ hd
  · intro i
    rw [basis, Function.comp_apply, old_scale]
    exact oldWeight_ne_zero _ _ _ _ _
  simp only [basis, Function.comp_apply, old_arg]
  exact (point_injective _ _ _).comp (order n V b).injective

/-- The same product formula solves every degree of the old basis. -/
theorem solve {κ : Type} (d : Fin n → ℚ) (V b : ℤ) (tax : Bool) (a : κ → Node) :
    columns d (basis n V b tax) 1 * (Matrix.of fun j k =>
      weightRatio n V b (offset n b) tax (a k).arg (a k).scale (order n V b j)) =
    columns d a 1 := by
  ext i k
  have card : i.val < Fintype.card (Rows n V b) := by
    rw [← Fintype.card_congr (order n V b), Fintype.card_fin]
    exact i.isLt
  have h := interpolate_choose _ (point_injective (offset n b) _ _) (a k).arg _ card
  rw [Matrix.mul_apply, columns_one, ← h, Finset.mul_sum, Finset.sum_mul,
    ← Equiv.sum_comp (order n V b)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [columns_one, basis, Function.comp_apply, old_arg, old_scale, of_apply, weightRatio]
  have nz := oldWeight_ne_zero n V b tax (order n V b j)
  field_simp

def rowScale (i : Fin n) := (64/9 : ℚ)⁻¹ ^ i.val

def exponent (b : ℤ) : ℚ := if b = 2 ∨ b = 8 then 1/2 else -(1/2)

private theorem sign (b : ℤ) : exponent b = 1/2 ∨ exponent b = -(1/2) := by
  unfold exponent
  split <;> simp

theorem scaled_nonsingular (n : ℕ) (V b : ℤ) (tax : Bool) :
    (columns rowScale (basis n V b tax) (slow (exponent b))).det ≠ 0 := by
  obtain ⟨u,hu,eq⟩ := columns_transfer rowScale (basis n V b tax) (sign b)
  rw [eq]
  exact mul_ne_zero ((unit_iff _).mp hu).1
    (nonsingular rowScale (by intro i; unfold rowScale; positivity) V b tax)

theorem entry {κ : Type} (V b : ℤ) (tax : Bool) (a : κ → Node) (i : Fin n) (j : κ) :
    padicValRat 2 (coordinates rowScale (basis n V b tax) a (slow (exponent b)) i j) =
      padicValRat 2 (weightRatio n V b (offset n b) tax (a j).arg (a j).scale (order n V b i)) := by
  have nz := nonsingular (n := n) rowScale (by intro k; unfold rowScale; positivity) V b tax
  have eq := congrArg ((columns (n := n) rowScale (basis n V b tax) 1)⁻¹ * ·)
    (solve (n := n) rowScale V b tax a)
  rw [← Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr nz), Matrix.one_mul] at eq
  rw [(coordinate _ _ _ _ _ (sign b) nz).2, coordinates, ← eq, of_apply]

/-- Both binomials are present. The chosen columns are a basis of the
old lattice, including a possible one-time charge at half index zero. -/
theorem old_basis (n : ℕ) (V b : ℤ) (tax : Bool) :
    let S := slow (exponent b)
    let all : Fin n ⊕ Fin n → Node := old n V b tax
    let B := columns (n := n) rowScale (basis n V b tax) S
    B.det ≠ 0 ∧ (∃ f : Fin n → Fin n ⊕ Fin n, basis n V b tax = all ∘ f) ∧
      ∃ C : Matrix (Fin n) (Fin n ⊕ Fin n) ℚ, MinorDenominators.Bounded 2 0 C ∧
        B * C = columns rowScale all S := by
  intro S all B
  have nz : B.det ≠ 0 := scaled_nonsingular n V b tax
  refine ⟨nz, ?_, B⁻¹ * columns rowScale all S, ?_,
    mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr nz)⟩
  · refine ⟨Sum.map (Fin.castLE (Nat.sub_le n (active n V b)))
        (Fin.castLE (active_spec n V b).1) ∘ order n V b, ?_⟩
    funext i
    simp only [basis, Function.comp_apply]
    cases order n V b i <;> rfl
  rw [MinorDenominators.zero_budget]
  intro i j
  change 0 ≤ padicValRat 2 (coordinates rowScale (basis n V b tax) all S i j)
  rw [entry]
  cases j with
  | inl x => exact ordinary_integral n V b (offset n b) tax x (order n V b i)
  | inr j =>
    have arg : (all (.inr j)).arg = (offset n b : ℚ) + 1/2 + j.val := by
      simp [all, old, Node.arg]
      ring
    rw [arg]
    exact half_integral n V b (offset n b) tax j (order n V b i)

/-- Coordinates of the scaled incoming jets, with both binomials present.
Use dyadic powers as column scales after removing odd units. -/
def channel (n l : ℕ) (V b : ℤ) (s : ℕ) (tax : Bool) (fee : ℕ → ℤ) :
    Matrix (Rows n V b) (Fin l) ℚ :=
  (coordinates rowScale (basis n V b tax) (added l V s fee) (slow (exponent b))).submatrix
    (order n V b).symm id

theorem channel_value (l : ℕ) (V b : ℤ) (s : ℕ) (tax : Bool) (fee : ℕ → ℤ)
    (i : Rows n V b) (a : Fin l) :
    padicValRat 2 (channel n l V b s tax fee i a) =
      padicValRat 2 (DyadicJetLagrange.matrix n l V b (offset n b) s tax fee i a) := by
  rw [channel, submatrix_apply, entry, Equiv.apply_symm_apply, id_eq, added_arg]
  rfl

theorem channel_values {n l : ℕ} {V b : ℤ} {s : ℕ} {tax : Bool} {fee : ℕ → ℤ} :
    ExchangeValues s tax fee (channel n l V b s tax fee) := by
  intro a
  obtain ⟨x,j⟩ := exchangeValues n l V b (offset n b) s tax fee a
  exact ⟨fun i => (channel_value ..).trans (x i), fun i => (channel_value ..).trans (j i)⟩

open MinorDenominators DyadicJetSpectrum

/-- All exchange minors of both competing channel pairs. The deficit
applies once per pair, and only shift zero pays the initial tax. -/
theorem even_channels (hn : 2 ≤ n) (even : n % 2 = 0) (V : ℤ) (s : ℕ) :
    required n V ≤ s ↔
      Bounded 2 (loss n V - left n V).toNat
        (fromBlocks (channel n (n/2) V 6 s false 0) 0 0 (channel n (n/2) V 2 s false 0)) ∧
      Bounded 2 (loss n V - right n V).toNat
        (fromBlocks (channel n (n/2) V 8 s false 0) 0 0 (channel n (n/2) V 0 s true 0)) :=
  required_even_matrix hn even channel_values channel_values channel_values channel_values

/-- Both projected extra columns must be integral. The second has a
factor of two and neither assignment has spare budget. -/
theorem odd_channels (hn : 2 ≤ n) (odd : n % 2 ≠ 0) (V : ℤ) (s : ℕ) :
    required n V ≤ s ↔ Bounded 2 0
      (fromBlocks (channel n (n/2+1) V 0 s false 0) 0 0
        (channel n (n/2+1) V 2 s false (fun a => if a = n/2 then 1 else 0))) :=
  required_odd_matrix hn odd channel_values channel_values

/-- At order six the deficit is needed on different sides of the
basis at depths four and seven. The displayed scalings are minimal. -/
theorem exceptional_row_moves :
    required 6 4 = 17 ∧ required 6 7 = 14 ∧
    (∃ j, padicValRat 2 (channel 6 3 4 8 17 false 0 (.inr j) 2) = -1) ∧
    (∃ x, padicValRat 2 (channel 6 3 7 8 14 false 0 (.inl x) 2) = -1) := by
  refine ⟨by decide +kernel, by decide +kernel,
    ⟨⟨3, by decide +kernel⟩, ?_⟩, ⟨⟨2, by decide +kernel⟩, ?_⟩⟩
  · rw [(channel_values (n := 6) (l := 3) (V := 4) (b := 8) (s := 17)
      (tax := false) (fee := 0) 2).2]
    decide +kernel
  rw [(channel_values (n := 6) (l := 3) (V := 7) (b := 8) (s := 14)
    (tax := false) (fee := 0) 2).1]
  decide +kernel

end
end Max.Arithmetic.DyadicJetInterpolation
