import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusQuotient

/-! # True failures of a cleared square law on a shared physical sample

Each support uses the same independent set of labels. It may test
different polynomial pairs. A pair can have arbitrary common factors
if it never vanishes jointly on the sample. Otherwise primitivity
suffices because each lane admits a polynomial common-zero bound.
Only actual failures of the cleared equality count toward the lower
bound, so a zero denominator never causes a spurious success here.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryFailure

open Electrostatics HeightApolloniusQuotient HeightApolloniusRayMix
open HeightApolloniusJet HeightApolloniusRestriction HeightApolloniusCoprime
open HeightApolloniusBasis HeightApolloniusThin Set

set_option autoImplicit false
noncomputable section

variable {n d k : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {J : Finset (Option Space)} {S : Set Space} {P Q : Poly} {U : Finset (Fin n)}

def fee (n d : ℕ) := price d n (max 1 n)

def Allowed (S : Set Space) (P Q : Poly) :=
  IsRelPrime P Q ∨ ∀ x ∈ S, read x P = 0 → read x Q ≠ 0

def Failure (p : Fin n → Space) (S : Set Space) (d k : ℕ) (U : Finset (Fin n)) :=
  ∀ V ⊆ U, V.Nonempty → ∀ P Q : Poly, P.totalDegree ≤ d → Q.totalDegree ≤ d →
    Allowed S P Q →
    (k : ℕ∞) < {x ∈ S | (read x P)^2 ≠ (read x Q)^2 * product p V x}.encard

theorem zeros (ev : Seen p q J S) (a : P.totalDegree ≤ d) (b : Q.totalDegree ≤ d)
    (ok : Allowed S P Q) :
    {x ∈ S | read x P = 0 ∧ read x Q = 0}.encard ≤ (↑(J.card*fee n d) : ℕ∞) := by
  rcases ok with cop|live
  · refine HeightApolloniusAtlas.combine J (fun j => {x | lane p q j x})
      (fun x hx => ev x hx.1) ?_
    intro j _
    cases j with
    | none =>
      have lim : price d n (Finset.univ : Finset (Fin n)).card ≤ fee n d := by
        rw [Finset.card_univ,Fintype.card_fin]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_max_right 1 n)) _
      refine le_trans (HeightApolloniusMissing.common (q := q) (p := p)
        (L := Finset.univ) ?_ cop a b (fun _ hy => hy.1.2)) (Nat.cast_le.mpr lim)
      intro y hy
      rcases hy.2 with reg|⟨i,hit⟩
      · exact Or.inl ⟨reg.1,reg.isolated.mono fun _ r e => r e.2⟩
      exact Or.inr ⟨i,Finset.mem_univ _,hit⟩
    | some c =>
      by_cases ne : c ≠ 0
      · have lim : HeightApolloniusRayMissing.fee n d ≤ fee n d :=
          (Nat.le_mul_of_pos_left _ (le_max_left 1 n)).trans (Nat.le_add_left ..)
        exact (HeightApolloniusRayMissing.common (q := q) (p := p) ne
          (fun _ hy => hy.2.2) cop a b (fun _ hy => hy.1.2)).trans (Nat.cast_le.mpr lim)
      simp [lane,ne]
  have empty : {x ∈ S | read x P = 0 ∧ read x Q = 0} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x hx => live x hx.1 hx.2.1 hx.2.2
  simp [empty]

theorem word (ev : Seen p q J S) {V : Finset (Fin n)}
    (h : ¬HeightApolloniusRelax.Valid p S d (k + J.card*fee n d) (HeightApolloniusBinary.mark V))
    (a : P.totalDegree ≤ d) (b : Q.totalDegree ≤ d) (ok : Allowed S P Q) :
    (k : ℕ∞) < {x ∈ S | (read x P)^2 ≠ (read x Q)^2 * product p V x}.encard := by
  by_contra! small
  let B := {x ∈ S | (read x P)^2 ≠ (read x Q)^2 * product p V x}
  let C := {x ∈ S | read x P = 0 ∧ read x Q = 0}
  let T := S \ (B ∪ C)
  have few : (S \ T).encard ≤ (↑(k+J.card*fee n d) : ℕ∞) := by
    have inc : S \ T ⊆ B ∪ C := fun _ h => by_contra fun e => h.2 ⟨h.1,e⟩
    rw [Nat.cast_add]
    exact (encard_mono inc).trans ((encard_union_le ..).trans (add_le_add small (zeros ev a b ok)))
  have live : ∀ x ∈ T, read x Q ≠ 0 := by
    intro x hx eq
    have ident : (read x P)^2 = (read x Q)^2 * product p V x :=
      by_contra fun ne => hx.2 (.inl ⟨hx.1,ne⟩)
    rw [eq,zero_pow (by decide : 2 ≠ 0),zero_mul] at ident
    exact hx.2 (.inr ⟨hx.1,sq_eq_zero_iff.mp ident,eq⟩)
  refine h ⟨T,fun _ hx => hx.1,few,P,Q,a,b,live,?_⟩
  rw [HeightApolloniusBinary.read]
  exact fun _ hx => by_contra fun ne => hx.2 (.inl ⟨hx.1,ne⟩)

theorem robust (ev : Seen p q J S) (h : Independent p S d (k + J.card*fee n d) U) :
    Failure p S d k U :=
  fun V sub use _ _ a b ok => word ev (h V sub use) a b ok

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryFailure
