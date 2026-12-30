import Max.Hypotheses.PolyMax.Projective.Phase.Insert

/-! # Counting prescribed real phase values with arbitrarily many missing rows -/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Phase

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Polynomial
open scoped Classical

variable {n r a k : ℕ} {t c : Fin n → ℝ} {α x : ℝ} {v b : Fin r → ℝ}

def fiber (t c : Fin n → ℝ) (α : ℝ) (a k : ℕ) (v b : Fin r → ℝ) : Set ℝ[X] :=
  {Q | Q ∈ rows t c α a k ∧ ∀ i, value t c α Q (v i) = b i}

private theorem count_cons {s : Fin (n+1) → ℝ} (t : Fin n → ℝ)
    (h : ∀ j, s j.succ ≠ 0 ↔ t j ≠ 0) :
    (active s).card = (if s 0 ≠ 0 then 1 else 0) + (active t).card := by
  rw [← Nat.cast_id (active s).card,← Nat.cast_id (active t).card,active,active,
    ← sum_boole,← sum_boole,Fin.sum_univ_succ]
  simp only [h]

private theorem count_new (hx : ∀ i, x ≠ t i) (c : Fin n → ℝ) (b : ℝ) :
    (active (coeffs t c x b)).card = (if b ≠ 0 then 1 else 0) + (active c).card := by
  rw [count_cons c (s := coeffs t c x b) (fun j => by
    simp [coeffs,sub_ne_zero.mpr (hx j).symm])]
  simp [coeffs]

/-- A zero prescribed value uses no additional active node. -/
theorem bound (ht : Function.Injective t) (nc : ∃ j, c j ≠ 0) (ha : 1 ≤ α)
    (size : k+r = 2*a) (hv : Function.Injective v) (off : ∀ i j, v i ≠ t j)
    (b : Fin r → ℝ) :
    (fiber t c α a k v b).encard ≤
      (((active c).card + (active b).card - 1)/2).choose a := by
  induction r generalizing n k with
  | zero =>
    rw [Nat.add_zero] at size
    subst k
    refine (Set.encard_le_encard (show fiber t c α a (2*a) v b ⊆ rows t c α a (2*a)
      from fun _ h => h.1)).trans ?_
    simpa [active] using full ht nc ha a
  | succ r ih =>
    let w := fun i : Fin r => v i.succ
    let g := fun i : Fin r => b i.succ / (w i-v 0)
    have distinct (i) : w i ≠ v 0 := hv.ne (Fin.succ_ne_zero i)
    have mono : Function.Injective w := hv.comp (Fin.succ_injective _)
    have sep (i : Fin r) (j) : w i ≠ nodes t (v 0) j := by
      cases j using Fin.cases
      · simpa [nodes] using distinct i
      · exact off _ _
    have sub : fiber t c α a k v b ⊆
        fiber (nodes t (v 0)) (coeffs t c (v 0) (b 0)) α a (k+1) w g := by
      rintro Q ⟨h,val⟩
      refine ⟨insert_rows (off 0) h (val 0),fun i => ?_⟩
      rw [value_insert (off 0) (off i.succ) (distinct i) h.2.2.1 (val 0),val]
    have len : (active b).card = (if b 0 ≠ 0 then 1 else 0) + (active g).card :=
      count_cons g fun j => by simp [g,sub_ne_zero.mpr (distinct j)]
    have le := ih (k := k+1) (nodes_injective ht (off 0))
      (coeffs_nonzero (off 0) nc (b 0)) (by omega) mono sep g
    rw [count_new (off 0)] at le
    rw [len,← Nat.add_assoc,Nat.add_comm (active c).card]
    exact (Set.encard_le_encard sub).trans le

theorem uniform (ht : Function.Injective t) (nc : ∃ j, c j ≠ 0) (ha : 1 ≤ α)
    (size : k+r = 2*a) (hv : Function.Injective v) (off : ∀ i j, v i ≠ t j)
    (b : Fin r → ℝ) :
    (fiber t c α a k v b).encard ≤ ((n+r-1)/2).choose a := by
  refine (bound ht nc ha size hv off b).trans ?_
  rw [ENat.coe_le_coe]
  apply Nat.choose_le_choose
  apply Nat.div_le_div_right
  apply Nat.sub_le_sub_right
  exact Nat.add_le_add (by simpa using (active c).card_le_univ)
    (by simpa using (active b).card_le_univ)

end
end Max.Hypotheses.PolyMax.Projective.Moments.Phase
