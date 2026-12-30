import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ManyCount

/-! # Exact bounded witnesses for S2

The universal question reduces to n ≤ 5(k+2) total labels at every depth k.
In particular the one-near case reduces to n ≤ 15 once the zero-near
comparison is supplied. These are equivalences of open statements.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Many

open Set ManyData ManyCount
open scoped ENat

set_option autoImplicit false
noncomputable section

/-- S2 in the signed, injective data of this inquiry. -/
def Bound : Prop :=
  ∀ {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l : Fin n} {v : Space} {b : ℝ}
    {e : Space}, System p q k l v b e →
      (peaks p q v b (p k) e).encard ≤ (near p q (p k) e).encard + 1

/-- Only configurations with at most 5d+8 positive sites at depth d are tested.
The label count n includes the two negative sites. -/
def Short : Prop :=
  ∀ {d n : ℕ}, n ≤ 5 * (d + 2) → ¬Bad d n

/-- The S2 bound on all examples with at most c near sites. -/
def Through (c : ℕ) : Prop :=
  ∀ {d n : ℕ}, d ≤ c → ¬Bad d n

/-- Test only the short examples at each depth up to c. -/
def ShortThrough (c : ℕ) : Prop :=
  ∀ {d n : ℕ}, d ≤ c → n ≤ 5 * (d + 2) → ¬Bad d n

/-- The depth d bound for any number of far sites. -/
def At (d : ℕ) : Prop := ∀ {n : ℕ}, ¬Bad d n

/-- The depth d bound restricted to n ≤ 5(d+2) total labels. -/
def ShortAt (d : ℕ) : Prop := ∀ {n : ℕ}, n ≤ 5 * (d + 2) → ¬Bad d n

/-- No one-near counterexample with at most thirteen positives. -/
def Thirteen : Prop := ∀ {n : ℕ}, n ≤ 15 → ¬Bad 1 n

theorem bound_iff : Bound ↔ ∀ d, At d := by
  constructor
  · rintro h d n ⟨p,q,k,l,v,b,e,sys,rfl,lt⟩
    rw [cast_depth] at lt
    exact lt.not_ge (h sys)
  intro h n p q k l v b e sys
  by_contra! bad
  apply h (depth p q (p k) e) (n := n)
  exact ⟨p,q,k,l,v,b,e,sys,rfl,by rwa [cast_depth]⟩

/-- Compression yields an equivalence at every finite cutoff. -/
theorem through_iff (c : ℕ) : Through c ↔ ShortThrough c := by
  constructor
  · exact fun h _ _ le _ => h le
  intro h d n le bad
  obtain ⟨a,b,ha,hb,fail⟩ := descend bad
  exact h (ha.trans le) hb fail

/-- At the first failing depth there is a short witness at that same depth. -/
theorem at_iff {d : ℕ} (lower : ∀ i < d, At i) : At d ↔ ShortAt d := by
  constructor
  · exact fun h _ _ => h
  intro h n bad
  obtain ⟨a,b,ha,hb,fail⟩ := descend bad
  rcases ha.eq_or_lt with rfl | lt
  · exact h hb fail
  exact lower a lt fail

/-- The open S2 bound is equivalent to the short version at all depths. -/
theorem bound_iff_short : Bound ↔ Short := by
  rw [bound_iff]
  constructor
  · exact fun h d _ _ => h d
  intro h d n bad
  obtain ⟨a,b,_,hb,fail⟩ := descend bad
  exact h hb fail

/-- The zero-near case needs only the proof for at most eight positives. -/
theorem zero_iff : At 0 ↔ ∀ {n}, n ≤ 10 → ¬Bad 0 n :=
  at_iff (fun i hi => False.elim (Nat.not_lt_zero i hi))

/-- With the zero-near case discharged the one-near test is exact. -/
theorem one_iff (zero : At 0) : At 1 ↔ Thirteen := by
  apply at_iff
  intro i hi
  exact (Nat.lt_one_iff.mp hi).symm ▸ zero

/-- A one-near failure supplies at most fifteen labels and still has one near
source. This statement only needs the zero-near case for up to fifteen labels. -/
theorem one_witness {n : ℕ} (zero : ∀ {m}, m ≤ 15 → ¬Bad 0 m) (h : Bad 1 n) :
    ∃ m ≤ 15, Bad 1 m := by
  obtain ⟨d,m,le,hb,bad⟩ := ManyCount.compress h
  interval_cases d
  · exact (zero hb bad).elim
  exact ⟨m,hb,bad⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Many
