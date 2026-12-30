import Max.Hypotheses.PolyMax.Projective.Factors

/-! # Eliminating pivot weights in a singular ordered system

Given a list of distinct row zeros and one extra zero (possibly supplied
by a vanishing derivative), partial fractions give tests with a prescribed
product in the numerator. Choosing the other pivots as factors isolates
an individual weight without a determinant expansion.
-/

namespace Max.Hypotheses.PolyMax.Projective.Generic

open Finset
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {d w : Fin n → ℝ} {u v : ℂ} {S : Finset ℂ}

/-- A zero of the row, including exclusion of its poles. -/
def Root (d w : Fin n → ℝ) (v : ℂ) : Prop :=
  (∀ j, form (d j) v ≠ 0) ∧ row d w v = 0

def numerator (d : Fin n → ℝ) (K : Finset (Fin n)) (j : Fin n) : ℂ :=
  ∏ k ∈ K, ((d j : ℂ) - d k)

def denominator (S : Finset ℂ) (v : ℂ) (x : ℝ) : ℂ :=
  form x v * ∏ u ∈ S, form x u

private lemma split (x a : ℝ) (hu : form x u ≠ 0) (hv : form x v ≠ 0) :
    (v - u) * ((x : ℂ) - a) / (form x v * form x u) =
      form a u / form x u - form a v / form x v := by
  field_simp
  simp only [form]
  ring

private lemma double (x a : ℝ) (z : ℂ) (hv : form x v ≠ 0) :
    z * ((x : ℂ) - a) / (form x v * form x v) =
      -form a v * (-(z*x) / (form x v * form x v)) - a * (z / form x v) := by
  field_simp
  simp only [form]
  ring

/-- An extra row coinciding with one of the distinct rows uses its first
derivative. There is no restriction on collisions among the original slots. -/
theorem eliminate (hs : ∀ u ∈ S, Root d w u) (hv : Root d w v)
    (repeated : v ∈ S → cross d w v v = 0)
    (K : Finset (Fin n)) (size : K.card = S.card) :
    ∑ j, (w j : ℂ) * numerator d K j / denominator S v (d j) = 0 := by
  induction S using Finset.strongInductionOn generalizing v K
  rename_i S ih
  rcases K.eq_empty_or_nonempty with hK | ⟨k,hk⟩
  · have ss : S = ∅ := card_eq_zero.mp (size.symm.trans (by simp [hK]))
    simpa [hK,ss,numerator,denominator,row] using hv.2
  by_cases pick : ∃ u ∈ S, u ≠ v
  · obtain ⟨u,hu,ne⟩ := pick
    have hsub : ∀ z ∈ S.erase u, Root d w z :=
      fun z hz => hs z (mem_of_mem_erase hz)
    have sz : (K.erase k).card = (S.erase u).card := by
      rw [card_erase_of_mem hk,card_erase_of_mem hu,size]
    have a := ih (S.erase u) (erase_ssubset hu) hsub (hs u hu)
      (fun h => (notMem_erase _ _ h).elim) (K.erase k) sz
    have b := ih (S.erase u) (erase_ssubset hu) hsub hv
      (fun h => repeated (mem_of_mem_erase h)) (K.erase k) sz
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr ne.symm)
    calc
      _ = form (d k) u *
            (∑ j, (w j : ℂ) * numerator d (K.erase k) j /
              denominator (S.erase u) u (d j)) -
          form (d k) v *
            (∑ j, (w j : ℂ) * numerator d (K.erase k) j /
              denominator (S.erase u) v (d j)) := by
        rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib]
        refine sum_congr rfl fun j _ => ?_
        unfold numerator denominator
        rw [← mul_prod_erase K _ hk,← mul_prod_erase S _ hu]
        have eq := split (d j) (d k) ((hs u hu).1 j) (hv.1 j)
        simp only [div_eq_mul_inv,mul_inv] at eq ⊢
        linear_combination (norm := ring)
          (w j * (∏ l ∈ K.erase k, ((d j : ℂ) - d l)) *
            (∏ z ∈ S.erase u, form (d j) z)⁻¹) * eq
      _ = 0 := by rw [a,b]; ring
  push Not at pick
  have ss : S = {v} := by
    have sn : S.Nonempty := card_pos.mp (by rw [← size]; exact card_pos.mpr ⟨k,hk⟩)
    obtain ⟨z,hz⟩ := sn
    have mem : v ∈ S := pick z hz ▸ hz
    exact Subset.antisymm (fun i hi => mem_singleton.mpr (pick i hi)) (singleton_subset_iff.mpr mem)
  have kk : K = {k} := by
    have one : K.card = 1 := by simp [size,ss]
    obtain ⟨i,hi⟩ := card_eq_one.mp one
    exact hi.trans (congrArg singleton (mem_singleton.mp (hi ▸ hk : k ∈ ({i} : Finset (Fin n)))).symm)
  have cr := repeated (by simp [ss])
  calc
    _ = -form (d k) v * cross d w v v - d k * row d w v := by
      rw [cross,row,mul_sum,mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      simpa [numerator,denominator,ss,kk] using double (d j) (d k) (w j) (hv.1 j)
    _ = 0 := by rw [cr,hv.2]; ring

end
end Max.Hypotheses.PolyMax.Projective.Generic
