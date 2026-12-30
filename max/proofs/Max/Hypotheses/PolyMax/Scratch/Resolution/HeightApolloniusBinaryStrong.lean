import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinarySlice

/-! # A uniform obstruction to all rational representations

Once a nonzero codeword is fixed, every cleared test with more
than b successes has both coefficients identically zero on the
selected sample. In particular a single live coefficient suffices
to bound successful matches by b. This conclusion survives exact
ties and arbitrarily shared denominator zeros.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryStrong

open HeightApolloniusBinaryCode HeightApolloniusBinarySparse HeightApolloniusBinarySlice
open HeightApolloniusJet HeightApolloniusRestriction HeightApolloniusBinaryShared
open HeightApolloniusRatio HeightApolloniusFactors Set
open HeightApolloniusBinary (support Bits)

set_option autoImplicit false
noncomputable section

variable {n r b : ℕ} {p : Fin n → Space} {T Y : Set Space} {C : Code n}
  {w : Bits n} {P Q : Poly}

def Strong (p : Fin n → Space) (T : Set Space) (r b : ℕ) (C : Code n) :=
  ∀ w ∈ C, w ≠ 0 → ∀ P Q : Poly, P.totalDegree ≤ r → Q.totalDegree ≤ r →
    (b : ℕ∞) < {x ∈ T | (read x P)^2 = (read x Q)^2 * product p (support w) x}.encard →
      ∀ x ∈ T, read x P = 0 ∧ read x Q = 0

theorem upgrade (sparse : Sparse T (size n r) b) (ok : Reject p T r b C) :
    Strong p T r b C := by
  intro w inC nz P Q a c many
  have deg : (cleared p (support w) P Q).totalDegree ≤ size n r := by
    have length : (support w).card ≤ n := by simpa using Finset.card_le_univ (support w)
    exact (low p _ a c).trans (by unfold size HeightApolloniusRatio.cost; omega)
  have all (x) (hx : x ∈ T) :
      (read x P)^2 = (read x Q)^2 * product p (support w) x := by
    apply (relation ..).mp
    apply sparse _ deg _ hx
    exact many.trans_le (encard_mono fun y hy => ⟨hy.1,(relation ..).mpr hy.2⟩)
  have whole : T ⊆ zeroSet Q := by
    apply sparse Q (c.trans (by unfold size HeightApolloniusRatio.cost; omega))
    by_contra! few
    let V := T \ zeroSet Q
    have dropped : T \ V ⊆ T ∩ zeroSet Q := by
      intro y hy
      exact ⟨hy.1,by_contra fun no => hy.2 ⟨hy.1,no⟩⟩
    exact ok.missing w inC nz ⟨V,sdiff_subset,(encard_mono dropped).trans few,P,Q,a,c,
      fun _ h => h.2,fun _ h => all _ h.1⟩
  intro x hx
  have eq := all x hx
  have z : read x Q = 0 := whole hx
  rw [z,zero_pow (by decide : 2 ≠ 0),zero_mul] at eq
  exact ⟨sq_eq_zero_iff.mp eq,z⟩

theorem subset (ok : Strong p T r b C) (wc : w ∈ C) (nz : w ≠ 0)
    (sub : Y ⊆ T) (big : (b : ℕ∞) < Y.encard)
    (a : P.totalDegree ≤ r) (c : Q.totalDegree ≤ r)
    (fit : ∀ y ∈ Y, (read y P)^2 = (read y Q)^2 * product p (support w) y) :
    ∀ x ∈ T, read x P = 0 ∧ read x Q = 0 :=
  ok w wc nz P Q a c (big.trans_le (encard_mono fun y hy => ⟨sub hy,fit y hy⟩))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryStrong
