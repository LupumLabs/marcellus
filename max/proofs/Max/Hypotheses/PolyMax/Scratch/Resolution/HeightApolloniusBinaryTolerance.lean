import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryError

/-! # An explicit interpolation cost forced by a relative approximation

A near fit on more than b rows supplies b+1 distinct positions, a
sign choice and a row where the adjugate cost divided by the absolute
Gram determinant is at least 1/ε. The denominator is always live.
One can use any basis of the pair of evaluation spaces, avoiding
spurious singularity when raw polynomial columns are redundant.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryTolerance

open HeightApolloniusBinaryValues HeightApolloniusBinaryStrong HeightApolloniusBinaryCode
open HeightApolloniusBinaryMatrix HeightApolloniusBinaryGram HeightApolloniusBinaryError
open HeightApolloniusJet HeightApolloniusRestriction
open HeightApolloniusBinary (Bits)
open Set Module

set_option autoImplicit false
noncomputable section

variable {n r b : ℕ} {p : Fin n → Space} {T : Set Space} {Y : Finset Space}
  {C : Code n} {w : Bits n} {P Q : Poly} {ε : ℝ}

def Active (T : Set Space) (P Q : Poly) :=
  ∃ x ∈ T, read x P ≠ 0 ∨ read x Q ≠ 0

section Basis

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def ratio (B : Basis ι ℝ (Input Y r)) (p : Fin n → Space) (w : Bits n)
    (σ : Y → Bool) (i : Y) :=
  let A := rows B (pair r (sign p w σ))
  let H := rows B (pair r (-(sign p w σ)))
  total A H i / |(G A).det|

theorem denominator (ok : Strong p T r b C) (wc : w ∈ C) (nz : w ≠ 0)
    (sub : (Y : Set Space) ⊆ T) (many : b < Y.card) (B : Basis ι ℝ (Input Y r))
    (σ : Y → Bool) : (G (rows B (pair r (sign p w σ)))).det ≠ 0 :=
  full B (kernel ok wc nz sub many (square p w σ))

theorem cost (ok : Strong p T r b C) (wc : w ∈ C) (nz : w ≠ 0)
    (sub : (Y : Set Space) ⊆ T) (many : b < Y.card) (B : Basis ι ℝ (Input Y r))
    (a : P.totalDegree ≤ r) (c : Q.totalDegree ≤ r) (live : Active T P Q)
    (ep : 0 ≤ ε) (fit : ∀ x ∈ Y, Close p w P Q ε x) :
    ∃ (σ : Y → Bool) (i : Y), 1 ≤ ε * ratio B p w σ i := by
  obtain ⟨σ,good⟩ := align a c ep fit
  have ne : pair r (sign p w σ) (obs Y a,obs Y c) ≠ 0 := by
    intro zero
    obtain ⟨x,hx,no⟩ := live
    obtain ⟨l,h⟩ := force ok wc nz sub many (square p w σ) a c zero x hx
    exact no.elim (fun f => f l) (fun f => f h)
  obtain ⟨i,pay⟩ := HeightApolloniusBinaryMatrix.compare B _ _ _ ne ep good
  refine ⟨σ,i,?_⟩
  unfold ratio
  rw [← mul_div_assoc,le_div_iff₀ (abs_pos.mpr (denominator ok wc nz sub many B σ)),one_mul]
  exact pay

end Basis

theorem obstruction (ok : Strong p T r b C) (wc : w ∈ C) (nz : w ≠ 0)
    (a : P.totalDegree ≤ r) (c : Q.totalDegree ≤ r) (live : Active T P Q)
    (ep : 0 ≤ ε) (fit : (b : ℕ∞) < {x ∈ T | Close p w P Q ε x}.encard) :
    ∃ Y : Finset Space, (Y : Set Space) ⊆ T ∧ Y.card = b+1 ∧
      (∀ x ∈ Y, Close p w P Q ε x) ∧ ∃ (σ : Y → Bool) (i : Y),
      1 ≤ ε * ratio (finBasis ℝ (Input Y r)) p w σ i := by
  have step := (ENat.add_one_le_iff (ENat.coe_ne_top _)).mpr fit
  rw [← Nat.cast_one (R := ℕ∞),← Nat.cast_add] at step
  obtain ⟨V,inside,len⟩ := Set.exists_subset_encard_eq step
  have fin := finite_of_encard_eq_coe len
  have sub : (↑fin.toFinset : Set Space) ⊆ T := fun _ hx => (inside (fin.mem_toFinset.mp hx)).1
  have test (x) (hx : x ∈ fin.toFinset) := (inside (fin.mem_toFinset.mp hx)).2
  rw [fin.encard_eq_coe_toFinset_card,Nat.cast_inj] at len
  exact ⟨_,sub,len,test,cost ok wc nz sub (by omega) _ a c live ep test⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryTolerance
