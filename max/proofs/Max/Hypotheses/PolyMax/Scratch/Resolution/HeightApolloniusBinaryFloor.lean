import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryTolerance

/-! # A finite relative tolerance for every word and every later fit

The maximum below ranges over (b+1)-row subsets, nonzero words,
signs and observation rows. The interpolation matrices use actual
distance products, and their Gram denominators are nonzero by
`HeightApolloniusBinaryTolerance.denominator` under `Strong`.

The open quantitative input `AtMost` asks for an a priori bound
on this maximum for a proposed bit budget L. It is a property of
the actual finite sample. No upper bound in terms of the number
of charges alone is asserted. At price L the relative square test
can use tolerance 2^(-L-1).
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryFloor

open HeightApolloniusBinaryValues HeightApolloniusBinaryStrong HeightApolloniusBinaryCode
open HeightApolloniusBinaryTolerance HeightApolloniusBinaryError HeightApolloniusJet
open HeightApolloniusBinary (Bits)
open Finset Module
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n r b L : ℕ} {p : Fin n → Space} {S Y : Finset Space}
  {C : Code n} {w : Bits n} {P Q : Poly} {ε : ℝ}

def scores (p : Fin n → Space) (S : Finset Space) (r b : ℕ) (C : Code n) : Finset ℝ :=
  insert 0 ((S.powersetCard (b+1)).biUnion fun Y =>
    (univ.filter (fun w => w ∈ C ∧ w ≠ 0)).biUnion fun w =>
      (univ : Finset (Y → Bool)).biUnion fun σ =>
        univ.image (ratio (finBasis ℝ (Input Y r)) p w σ))

def top (p : Fin n → Space) (S : Finset Space) (r b : ℕ) (C : Code n) :=
  (scores p S r b C).max' ⟨0,mem_insert_self ..⟩

def AtMost (p : Fin n → Space) (S : Finset Space) (r b : ℕ) (C : Code n) (L : ℕ) :=
  top p S r b C ≤ 2^L

theorem positive (p : Fin n → Space) (S : Finset Space) (r b : ℕ) (C : Code n) :
    0 ≤ top p S r b C := le_max' _ _ (mem_insert_self ..)

theorem needed (ok : Strong p S r b C) (wc : w ∈ C) (nz : w ≠ 0)
    (a : P.totalDegree ≤ r) (c : Q.totalDegree ≤ r) (live : Active S P Q)
    (ep : 0 ≤ ε) (fit : (b : ℕ∞) < {x ∈ (S : Set Space) | Close p w P Q ε x}.encard) :
    1 ≤ ε * top p S r b C := by
  obtain ⟨Y,sub,size,_,σ,i,bill⟩ := obstruction ok wc nz a c live ep fit
  apply bill.trans
  apply mul_le_mul_of_nonneg_left _ ep
  exact le_max' _ _ (mem_insert_of_mem (mem_biUnion.mpr
    ⟨Y,mem_powersetCard.mpr ⟨sub,size⟩,mem_biUnion.mpr
      ⟨w,mem_filter.mpr ⟨mem_univ _,wc,nz⟩,mem_biUnion.mpr
        ⟨σ,mem_univ _,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩⟩⟩))

theorem tolerance (ok : Strong p S r b C) (wc : w ∈ C) (nz : w ≠ 0)
    (a : P.totalDegree ≤ r) (c : Q.totalDegree ≤ r) (live : Active S P Q)
    (ep : 0 ≤ ε) (small : ε * top p S r b C < 1) :
    {x ∈ (S : Set Space) | Close p w P Q ε x}.encard ≤ b :=
  le_of_not_gt fun many => small.not_ge (needed ok wc nz a c live ep many)

theorem effective (ok : Strong p S r b C) (wc : w ∈ C) (nz : w ≠ 0)
    (a : P.totalDegree ≤ r) (c : Q.totalDegree ≤ r) (live : Active S P Q)
    (cap : AtMost p S r b C L) :
    {x ∈ (S : Set Space) | Close p w P Q (1/2^(L+1)) x}.encard ≤ b := by
  apply tolerance ok wc nz a c live (by positivity)
  rw [div_mul_eq_mul_div,one_mul,div_lt_iff₀ (by positivity),one_mul]
  exact lt_of_le_of_lt cap (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self _))

def threshold (p : Fin n → Space) (S : Finset Space) (r b : ℕ) (C : Code n) :=
  1 / (1 + top p S r b C)

theorem margin (p : Fin n → Space) (S : Finset Space) (r b : ℕ) (C : Code n) :
    0 < threshold p S r b C :=
  one_div_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (positive ..))

theorem certified (ok : Strong p S r b C) (wc : w ∈ C) (nz : w ≠ 0)
    (a : P.totalDegree ≤ r) (c : Q.totalDegree ≤ r) (live : Active S P Q) :
    {x ∈ (S : Set Space) | Close p w P Q (threshold p S r b C) x}.encard ≤ b := by
  apply tolerance ok wc nz a c live (margin ..).le
  have pos := add_pos_of_pos_of_nonneg zero_lt_one (positive p S r b C)
  rw [threshold,div_mul_eq_mul_div,one_mul,div_lt_iff₀ pos,one_mul]
  exact lt_add_of_pos_left _ zero_lt_one

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryFloor
