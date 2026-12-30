import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryRich
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryCode

/-! # A common family of distance products across many observations

A nonzero binary word selects a product of original distances, each
used once. Every word of one k-dimensional space, except zero, fails
every admissible low-degree test in every sample. The polynomial pair
and the deleted positions may be chosen after the sample and word.
The conclusion survives arbitrary further selection of sample indices.
The support of a word need not be a single source.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryShared

open HeightApolloniusBinaryCode HeightApolloniusBinaryFailure HeightApolloniusRelax
open HeightApolloniusQuotient HeightApolloniusRate HeightApolloniusJet
open HeightApolloniusRestriction SignSpread.Rates Set Filter
open HeightApolloniusBinary (support Bits)

set_option autoImplicit false
noncomputable section

variable {n r k l m d u : ℕ} {D : ℕ → ℕ}
  {p : Fin n → Space} {q : Fin n → ℝ} {C : Code n} {S T : Set Space}
  {w : Bits n} {P Q : Poly} {L : Finset (Option Space)}

structure Reject (p : Fin n → Space) (S : Set Space) (r k : ℕ) (C : Code n) : Prop where
  missing : ∀ w ∈ C, w ≠ 0 → ¬Valid p S r k w
  tests : ∀ w ∈ C, w ≠ 0 → ∀ P Q : Poly, P.totalDegree ≤ r → Q.totalDegree ≤ r →
    Allowed S P Q →
    (k : ℕ∞) < {x ∈ S | (read x P)^2 ≠ (read x Q)^2 * product p (support w) x}.encard

theorem reject (ev : Seen p q L S)
    (ok : Avoid C (laws p S r (k + L.card*fee n r))) : Reject p S r k C := by
  have no (w) (inC : w ∈ C) (live : w ≠ 0) : ¬Valid p S r (k + L.card*fee n r) w :=
    fun yes => live (ok _ inC (Submodule.subset_span yes))
  refine ⟨fun w h nz yes => no w h nz (mono yes Subset.rfl le_rfl (Nat.le_add_right ..)),?_⟩
  intro w h nz P Q a b guard
  apply word ev _ a b guard
  rw [HeightApolloniusBinary.recover]
  exact no w h nz

theorem restrict (h : Reject p S r k C) (wc : w ∈ C) (nz : w ≠ 0)
    (sub : T ⊆ S) (few : (S \ T).encard ≤ k) (a : P.totalDegree ≤ r)
    (b : Q.totalDegree ≤ r) (allowed : Allowed T P Q) :
    ∃ x ∈ T, (read x P)^2 ≠ (read x Q)^2 * product p (support w) x := by
  by_contra! eq
  rcases allowed with cop|good
  · apply (h.tests w wc nz P Q a b (.inl cop)).not_ge
    refine le_trans (encard_mono ?_) few
    exact fun x hx => ⟨hx.1,fun t => hx.2 (eq x t)⟩
  refine h.missing w wc nz ⟨T,sub,few,P,Q,a,b,?_,eq⟩
  intro x hx zero
  have z := eq x hx
  rw [zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at z
  exact good x hx (sq_eq_zero_iff.mp z) zero

theorem width (budget : m*(k+l) ≤ (m-1)*u + m) {b : ℕ}
    (paid : (m-1)*u < m*b) : k+l ≤ b := by
  by_contra! less
  have le := Nat.mul_le_mul_left m less
  rw [Nat.mul_succ] at le
  omega

theorem joint (sub : Slow D) (hd : 0 < d) (hm : 0 < m) :
    ∀ᶠ n : ℕ in atTop, ∀ {ι : Type*} (J : Finset ι) (p : ι → Fin n → Space) (q : ι → Fin n → ℝ)
      (L : ι → Finset (Option Space)) (S : ι → Set Space) (K : ι → ℕ),
      J.Nonempty → (∀ j ∈ J, Seen (p j) (q j) (L j) (S j)) →
      ∀ u, depth n d/4 ≤ u → u ≤ depth n d →
      (∀ j ∈ J, (↑((L j).card*2^(u+1)+n*K j) : ℕ∞) < (S j).encard) →
      ∀ k l, J.card ≤ 2^l → m*(k+l) ≤ (m-1)*u+m →
      ∃ C : Code n, dim C = k ∧ ∀ j ∈ J, Reject (p j) (S j) (D n) (K j) C := by
  filter_upwards [HeightApolloniusBinaryRich.room sub hd,demand sub hd hm] with n room pay
  intro ι J p q L S K nz seen u lo hi big k l few budget
  let A := fun j => laws (p j) (S j) (D n) (K j + (L j).card*fee n (D n))
  have wide (j) (hj : j ∈ J) : k+l ≤ HeightApolloniusPivot.width (A j) := by
    apply width budget
    apply pay _ _ _ _ (seen j hj) _ lo hi _ le_rfl
    refine lt_of_le_of_lt (Nat.cast_le.mpr ?_) (big j hj)
    have lim := Nat.mul_le_mul_left (L j).card (room.2.1.trans
      (Nat.pow_le_pow_right (by decide) lo))
    rw [mul_add n,mul_left_comm n (L j).card,pow_succ,← mul_assoc (L j).card (2^u)]
    omega
  obtain ⟨C,size,all⟩ := simultaneous nz few wide
  exact ⟨C,size,fun j hj => reject (seen j hj) (all j hj)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryShared
