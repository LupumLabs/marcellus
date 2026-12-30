import Max.Hypotheses.PolyMax.Annulus.Path.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Counting sign assignments with many passing groups

In each passing group the sign of the representative determines all
other signs. Record arbitrary extra bits at those redundant coordinates
and count the resulting codes. No nonvanishing assumption is needed.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Survival.Signs

open Finset Function
open scoped Classical

set_option autoImplicit false

variable {n m k : ℕ}

/-- Ratios to the first radius all lie in the open right half-plane. -/
def Pass (hk : 0 < k) (G : (Fin m × Fin k) ↪ Fin n) (r : Fin n → ℂ) (i : Fin m) : Prop :=
  ∀ j : Fin k, 0 < (r (G (i,j)) / r (G (i,⟨0,hk⟩))).re

private theorem determined {s t : Fin n → Bool} {r : Fin n → ℂ} {i j : Fin n}
    (eq : s i = t i) (hs : 0 < (Path.flip s r j / Path.flip s r i).re)
    (ht : 0 < (Path.flip t r j / Path.flip t r i).re) :
    s j = t j := by
  unfold Path.flip at hs ht
  rw [eq] at hs
  by_contra ne
  have h : (if s j then (1 : ℂ) else -1) = -(if t j then 1 else -1) := by
    cases a : s j <;> cases b : t j <;> simp_all
  rw [h, neg_mul, neg_div, Complex.neg_re] at hs
  exact (neg_pos.mp hs).not_ge ht.le

/-- Prescribing a set of passing groups saves k−1 bits per group. -/
theorem forced (hk : 0 < k) (G : (Fin m × Fin k) ↪ Fin n) (r : Fin n → ℂ)
    (S : Finset (Fin m)) (states : Finset (Fin n → Bool))
    (pass : ∀ s ∈ states, ∀ i ∈ S, Pass hk G (Path.flip s r) i) :
    states.card * 2^(S.card * (k-1)) ≤ 2^n := by
  let z : Fin k := ⟨0,hk⟩
  let K := univ.erase z
  let f : S × K → Fin n := fun a => G (a.1.val, a.2.val)
  have inj : Injective f := by
    intro a b eq
    have e := G.injective eq
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))
  let code : states × (S × K → Bool) → Fin n → Bool := fun a => extend f a.2 a.1.val
  have ci : Injective code := by
    intro a b eq
    have keep (l : Fin n) (hl : ¬∃ u, f u = l) : a.1.val l = b.1.val l := by
      simpa only [code, extend_apply' _ _ l hl] using congrFun eq l
    refine Prod.ext (Subtype.ext (funext fun l => ?_)) (funext fun u => ?_)
    · by_cases h : ∃ u, f u = l
      · obtain ⟨⟨i,j⟩,rfl⟩ := h
        have free : ¬∃ u, f u = G (i.val,z) := by
          rintro ⟨u,hu⟩
          exact (mem_erase.mp u.2.property).1 (congrArg Prod.snd (G.injective hu))
        exact determined (keep _ free) (pass _ a.1.property _ i.property j.val)
          (pass _ b.1.property _ i.property j.val)
      exact keep _ h
    · simpa only [code, inj.extend_apply] using congrFun eq (f u)
  simpa [K, Fintype.card_fun] using Fintype.card_le_of_injective code ci

/-- At most a 2^(-m) fraction of independent sign choices pass on
at least ε times the number of groups. -/
theorem rare (hk : 0 < k) (G : (Fin m × Fin k) ↪ Fin n) (r : Fin n → ℂ)
    {ε : ℝ} (he : 0 < ε) (large : 2 ≤ (k - 1 : ℕ) * ε) :
    (((univ.filter fun s : Fin n → Bool =>
      ε*m ≤ (((univ.filter fun i => Pass hk G (Path.flip s r) i).card : ℕ) : ℝ)).card : ℕ) : ℝ)
      * 2^m ≤ 2^n := by
  let groups (s : Fin n → Bool) := univ.filter fun i => Pass hk G (Path.flip s r) i
  let good := univ.filter fun s => ε*m ≤ ((groups s).card : ℝ)
  have each (S : Finset (Fin m)) :
      (good.filter fun s => groups s = S).card * 2^(m+m) ≤ 2^n := by
    let fiber := good.filter fun s => groups s = S
    by_cases h : fiber.Nonempty
    · obtain ⟨s,hs⟩ := h
      obtain ⟨mem,e⟩ := mem_filter.mp hs
      have sz := (mem_filter.mp mem).2
      rw [e] at sz
      have num : m+m ≤ S.card * (k-1) := by
        have a : 2 / ε ≤ (↑(k-1 : ℕ) : ℝ) := (div_le_iff₀ he).mpr large
        have b : (m:ℝ) + m ≤ S.card * (↑(k-1 : ℕ) : ℝ) := by
          calc
            _ = ε*m * (2/ε) := by field_simp; ring
            _ ≤ _ := by gcongr
        exact_mod_cast b
      exact le_trans (Nat.mul_le_mul_left fiber.card (Nat.pow_le_pow_right (by decide : 0 < 2) num))
        (forced hk G r S fiber fun t ht i hi =>
          (mem_filter.mp (show i ∈ groups t from (mem_filter.mp ht).2.symm ▸ hi)).2)
    · change fiber.card * _ ≤ _
      simp [not_nonempty_iff_eq_empty.mp h]
  have hs : good.card * 2^(m+m) ≤ 2^m * 2^n := by
    rw [card_eq_sum_card_fiberwise (f := groups) (t := univ) (fun _ _ => mem_univ _), sum_mul]
    simpa using sum_le_sum (s := univ) (fun i _ => each i)
  rw [pow_add, ← mul_assoc, mul_comm (2^m) (2^n)] at hs
  have b := Nat.le_of_mul_le_mul_right hs (pow_pos (by decide : 0 < 2) m)
  change (good.card : ℝ) * 2^m ≤ 2^n
  exact_mod_cast b

end Max.Hypotheses.PolyMax.Annulus.Survival.Signs
