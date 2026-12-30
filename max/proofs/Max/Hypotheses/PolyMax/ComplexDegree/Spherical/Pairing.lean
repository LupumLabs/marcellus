import Max.Hypotheses.PolyMax.ComplexDegree.Spherical.Variation

/-! # Spherical moments as sums over disjoint pairs -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Spherical

open Filter Topology Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [LinearOrder ι]

/-- Each term pairs the least remaining label with a distinct partner.
The empty matching has weight one. Odd sets give zero. -/
def pairing (s : Finset ι) (c : ι → ι → ℂ) : ℂ :=
  if h : s.Nonempty then
    let i := s.min' h
    let t := s.erase i
    (∑ j ∈ t, c i j * pairing (t.erase j) c) / ((t.card:ℂ)+2)
  else 1
termination_by s.card
decreasing_by
  exact (card_erase_le ..).trans_lt (card_erase_lt_of_mem (min'_mem ..))

theorem pairing_step {s : Finset ι} (h : s.Nonempty) (c : ι → ι → ℂ) :
    pairing s c =
      (∑ j ∈ s.erase (s.min' h), c (s.min' h) j *
        pairing ((s.erase (s.min' h)).erase j) c) /
        (((s.erase (s.min' h)).card:ℂ)+2) := by
  rw [pairing,dif_pos h]

@[simp] theorem pairing_empty (c : ι → ι → ℂ) : pairing ∅ c = 1 := by
  rw [pairing,dif_neg Finset.not_nonempty_empty]

/-- Each label is used exactly once in every term. -/
theorem pairing_scale (s : Finset ι) (c : ι → ι → ℂ) (d : ι → ℂ) :
    pairing s (fun i j => d i * d j * c i j) = (∏ i ∈ s, d i) * pairing s c := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | h
    · simp
    rw [pairing_step h,pairing_step h,mul_div_assoc',mul_sum]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hi := min'_mem s h
    rw [ih _ ((erase_subset _ _).trans_ssubset (erase_ssubset hi)),
      ← mul_prod_erase s d hi,← mul_prod_erase _ d hj]
    ring

/-- Wick's formula on the unit two-sphere, with no normalization left implicit. -/
theorem pairing_gram (s : Finset ι) (v : ι → Space) :
    pairing s (fun i j => (⟪v i,v j⟫ : ℂ)) = (mean (monomial s v) : ℂ) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | h
    · simp [monomial]
    have hi := min'_mem s h
    have eq : monomial s v = linear (v (s.min' h)) * monomial (s.erase (s.min' h)) v :=
      (mul_prod_erase s (fun i => linear (v i)) hi).symm
    rw [pairing_step h,eq,div_eq_iff (by
      exact_mod_cast (by positivity : (s.erase (s.min' h)).card + 2 ≠ 0)),mul_comm _ (_+2)]
    have identity := congrArg Complex.ofReal (moment (s.erase (s.min' h)) v (v (s.min' h)))
    push_cast at identity
    rw [identity]
    exact sum_congr rfl fun j _ => congrArg (_ * ·)
      (ih _ ((erase_subset _ _).trans_ssubset (erase_ssubset hi)))

end
end Max.Hypotheses.PolyMax.ComplexDegree.Spherical
