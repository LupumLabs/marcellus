import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ManyData

/-! # Counting selected maxima before and after compression

If a system with k sources on the selected side violates the bound k+1,
choose exactly k+2 distinct maxima. Compression retains them, so a system
on at most 5(k+2) labels violates the bound, possibly at a lower k.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ManyCount

open Set ManyData Actual
open scoped ENat

set_option autoImplicit false
noncomputable section

variable {n r : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l : Fin n}
  {v e : Space} {b : ℝ}

/-- Extract a prescribed finite list, even before proving finiteness. -/
theorem select {T : Set Space} (h : (r : ℕ∞) ≤ T.encard) :
    ∃ x : Fin r ↪ Space, ∀ j, x j ∈ T := by
  classical
  obtain ⟨s, sub, card⟩ := exists_subset_encard_eq h
  have hs := finite_of_encard_eq_coe card
  have eq : hs.toFinset.card = r := by
    rw [hs.encard_eq_coe_toFinset_card, Nat.cast_inj] at card
    exact card
  let a := (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans eq)).symm
  exact ⟨⟨fun j => (a j).val, Subtype.val_injective.comp a.injective⟩,
    fun j => sub (hs.mem_toFinset.mp (a j).property)⟩

/-- Any prescribed list of distinct maxima gives a lower bound on the count. -/
theorem count {T : Set Space} (x : Fin r ↪ Space) (hx : ∀ i, x i ∈ T) :
    (r : ℕ∞) ≤ T.encard := by
  have h : MapsTo x univ T := fun i _ => hx i
  simpa only [encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] using
    encard_le_encard_of_injOn h x.injective.injOn

/-- A strict count failure at a finite threshold supplies a whole extra point. -/
theorem more {T : Set Space} (h : (r : ℕ∞) + 1 < T.encard) :
    ((r + 2 : ℕ) : ℕ∞) ≤ T.encard := by
  by_cases hs : T.Finite
  · rw [← hs.cast_ncard_eq] at h ⊢
    rw [← Nat.cast_succ, Nat.cast_lt] at h
    exact Nat.cast_le.mpr h
  simp [encard_eq_top_iff.mpr hs]

/-- Number of same-side positive sources. This is always finite. -/
def depth (p : Fin n → Space) (q : Fin n → ℝ) (o e : Space) :=
  (near p q o e).ncard

theorem cast_depth (p : Fin n → Space) (q : Fin n → ℝ) (o e : Space) :
    (depth p q o e : ℕ∞) = (near p q o e).encard :=
  (toFinite _).cast_ncard_eq

/-- A violation at a prescribed depth, counting all labels in n. -/
def Bad (r n : ℕ) : Prop :=
  ∃ (p : Fin n → Space) (q : Fin n → ℝ) (k l : Fin n) (v : Space) (b : ℝ) (e : Space),
    System p q k l v b e ∧ depth p q (p k) e = r ∧
      (r : ℕ∞) + 1 < (peaks p q v b (p k) e).encard

/-- A violation at depth r can be replaced by one on at most 5(r+2) labels,
keeping the marks and a chosen list of r+2 maxima. The depth can decrease. -/
theorem compress (h : Bad r n) :
    ∃ d m, d ≤ r ∧ m ≤ 5 * (r + 2) ∧ Bad d m := by
  obtain ⟨P,Q,i,j,w,c,u,sys,eq,lt⟩ := h
  obtain ⟨x,hx⟩ := select (more lt)
  obtain ⟨B⟩ := axes sys.unit
  obtain ⟨m,bound,f,R,s,t,_,_,hsys,le,hpoints,_⟩ :=
    ManyData.compress sys 0 x hx B
  let d := depth (P ∘ f) R (P (f s)) u
  have hd : d ≤ r := by
    rw [← eq, ← Nat.cast_le (α := ℕ∞), cast_depth, cast_depth]
    exact le
  refine ⟨d,m,hd,bound,P ∘ f,R,s,t,w,c,u,hsys,rfl,?_⟩
  refine lt_of_lt_of_le ?_ (count x hpoints)
  rw [← Nat.cast_succ, Nat.cast_lt]
  omega

/-- The reduction can be iterated until the bound uses the surviving depth. -/
theorem descend (h : Bad r n) :
    ∃ d m, d ≤ r ∧ m ≤ 5 * (d + 2) ∧ Bad d m := by
  induction n using Nat.strong_induction_on generalizing r with
  | h n ih =>
    by_cases bound : n ≤ 5 * (r + 2)
    · exact ⟨r, n, le_rfl, bound, h⟩
    obtain ⟨d, m, le, hm, bad⟩ := compress h
    obtain ⟨a, b, ha, hb, hbad⟩ := ih m (lt_of_le_of_lt hm (lt_of_not_ge bound)) bad
    exact ⟨a, b, ha.trans le, hb, hbad⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ManyCount
