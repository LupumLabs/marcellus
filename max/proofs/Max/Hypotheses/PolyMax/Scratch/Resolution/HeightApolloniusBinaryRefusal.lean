import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryPacket

/-! # Physical failure of any size-only bit budget

Fix the test degree r, the code dimension k>0 and m packed roots,
with b=2(r+k(r+1)). The sample condition number exceeds 2^L for
any prescribed L after choosing a positive array on k(r+1)+m+1
distinct sites. Every subset retaining more than b packed roots
pays this price, including every selection of more than b+k(r+1)
equilibria from the full array. The same constant test (1,1) fits
every word on the same m roots, while exact Strong holds throughout.

This refutes a bound on the required precision purely from these
sizes for arbitrary physical samples. The population constructed
here is linear in the number of sites and collinear. No conclusion
is drawn for exponentially large populations or prescribed height.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryRefusal

open HeightApolloniusBinaryRepeat HeightApolloniusBinaryLineStrong HeightApolloniusBinaryPacket
open HeightApolloniusBinaryCode HeightApolloniusBinaryTolerance HeightApolloniusBinaryError
open HeightApolloniusBinaryFloor HeightApolloniusBinaryStrong Finset
open HeightApolloniusBinary (Bits)
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {k r m L : ℕ} {ε : ℝ} {p : Fin (count k r m) → Space}
  {q : Fin (count k r m) → ℝ} {E T Y : Finset Space}

theorem survives (a : Packet k r m ε p q E T) (sub : Y ⊆ E)
    (large : cap k r + k*(r+1) < Y.card) : cap k r < (Y ∩ T).card := by
  have h := card_le_card (union_subset sub a.marked)
  have e := card_inter_add_card_union Y T
  rw [a.size] at h
  rw [a.kept] at e
  omega

theorem paid (a : Packet k r m ε p q E T) (kp : 0 < k) (ep : 0 ≤ ε)
    (sub : Y ⊆ E) (large : cap k r < (Y ∩ T).card) :
    1 ≤ ε * top p Y r (cap k r) (code k r m) := by
  let v : Bits k := fun _ => 1
  let w := paste k r m v
  have wc : w ∈ code k r m := ⟨v,rfl⟩
  have nz : w ≠ 0 := by
    intro e
    have h := injective k r m (show paste k r m v = paste k r m 0 by rw [map_zero]; exact e)
    exact one_ne_zero (congrFun h ⟨0,kp⟩)
  have act : Active Y 1 1 := by
    obtain ⟨x,hx⟩ := card_pos.mp ((Nat.zero_le _).trans_lt large)
    exact ⟨x,(mem_inter.mp hx).1,Or.inl (by rw [map_one]; exact one_ne_zero)⟩
  apply needed (a.strong Y sub) wc nz (by simp) (by simp) act ep
  have fit : ↑(Y ∩ T) ⊆ {x ∈ (Y : Set Space) | Close p w 1 1 ε x} := by
    intro x hx
    exact ⟨(mem_inter.mp hx).1,a.close w wc x (mem_inter.mp hx).2⟩
  apply lt_of_lt_of_le _ (Set.encard_mono fit)
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact Nat.cast_lt.mpr large

def tol (L : ℕ) : ℝ := 1/2^(L+1)

theorem costly (a : Packet k r m (tol L) p q E T) (kp : 0 < k)
    (sub : Y ⊆ E) (large : cap k r < (Y ∩ T).card) :
    ¬AtMost p Y r (cap k r) (code k r m) L := by
  intro cheap
  have ep : 0 ≤ tol L := by unfold tol; positivity
  have h := (paid a kp ep sub large).trans (mul_le_mul_of_nonneg_left cheap ep)
  rw [tol,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),one_mul,pow_succ] at h
  linarith [show 0 < (2:ℝ)^L by positivity]

theorem refusal (kp : 0 < k) (r m L : ℕ) :
    dim (code k r m) = k ∧ ∃ p q E T, Packet k r m (tol L) p q E T ∧
      ∀ Y ⊆ E, cap k r < (Y ∩ T).card ∨ cap k r + k*(r+1) < Y.card →
        Strong p Y r (cap k r) (code k r m) ∧ ¬AtMost p Y r (cap k r) (code k r m) L := by
  obtain ⟨p,q,E,T,a⟩ := realize k r m (show 0 < tol L by unfold tol; positivity)
  exact ⟨dimension ..,p,q,E,T,a,fun _ sub large =>
    ⟨a.strong _ sub,costly a kp sub (large.elim id (survives a sub))⟩⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryRefusal
