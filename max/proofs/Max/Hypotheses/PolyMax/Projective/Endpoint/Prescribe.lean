import Max.Hypotheses.PolyMax.Projective.Endpoint.Coefficients
import Max.Hypotheses.PolyMax.Projective.Endpoint.Gaps
import Max.Hypotheses.PolyMax.Projective.Endpoint.Pairs

/-! # Prescribing the complete simple zero set in one orthant -/

namespace Max.Hypotheses.PolyMax.Projective.Endpoint

open Finset Generic
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {d c : Fin (n+1) → ℝ}

private lemma gap_im (d : Fin (n+1) → ℝ) (i : Fin n) : (gap d i).im = 0 := rfl

private theorem unique (hd : StrictMono d) (zero : d 0 = 0) {U : Finset ℂ}
    (hu : ∀ z ∈ U, z.im = 0 → z = 1)
    (c : Fin (n+1) → ℝ) {z v : ℂ}
    (hz : z ∈ (gaps c).image (gap d) ∪ U) (rz : z.im = 0)
    (hv : v ∈ (gaps c).image (gap d) ∪ U) (rv : v.im = 0)
    (eq : arc d z = arc d v) : z = v := by
  rcases mem_union.mp hz with hz|hz <;> rcases mem_union.mp hv with hv|hv
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact congrArg (gap d) (arc_inj hd zero eq)
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    rw [hu v hv rv] at eq
    exact (arc_one hd zero i eq).elim
  · obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    rw [hu z hz rz] at eq
    exact (arc_one hd zero j eq.symm).elim
  rw [hu z hz rz,hu v hv rv]

/-- There is one real root per same-sign gap, one to the right if needed,
and a conjugate pair for every two changes of sign. -/
theorem prescribe (hd : StrictMono d) (zero : d 0 = 0) (hc : ∀ j, c j ≠ 0) :
    ∃ (w : Fin (n+1) → ℝ) (S : Finset ℂ), (∀ j, 0 < c j * w j) ∧
      (∀ z, z ∈ S ↔ Root d w z) ∧ (∀ z ∈ S, cross d w z z ≠ 0) ∧
      S.card = n ∧ 0 ∉ S ∧
      (S.filter fun z => z.im ≠ 0).card =
        2*((univ.filter fun i : Fin n => c i.castSucc * c i.succ < 0).card / 2) ∧
      ∀ z ∈ S, z.im = 0 → ∀ v ∈ S, v.im = 0 → arc d z = arc d v → z = v := by
  let V := (univ.filter fun i : Fin n => c i.castSucc * c i.succ < 0).card
  have count : V + (gaps c).card = n := by
    simpa only [V,gaps,card_univ,Fintype.card_fin] using
      (card_filter_add_card_filter_not (s := univ) fun i : Fin n => c i.castSucc * c i.succ < 0)
  obtain ⟨U,sz,real,imag,prod⟩ := extra V
  let A := (gaps c).image (gap d)
  let S := A ∪ U
  have neg (z) (hz : z ∈ A) : z.re < 0 ∧ z.im = 0 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact ⟨gap_neg hd zero i,gap_im d i⟩
  have dis : Disjoint A U := by
    refine disjoint_left.mpr fun z hz hu => ?_
    obtain ⟨h,r⟩ := neg z hz
    rw [real z hu r] at h
    norm_num at h
  have size : S.card = n := by
    unfold S A
    rw [card_union_of_disjoint dis,card_image_of_injective _ (gap_inj hd zero),sz,add_comm,count]
  choose a positive ha using fun j => prod (d j) (nonneg hd zero j)
  let g (j) := (∏ i ∈ gaps c, test d i j) * a j
  have formula (j) : (g j : ℂ) = ∏ z ∈ S, form (d j) z := by
    unfold g S
    rw [Complex.ofReal_mul,Complex.ofReal_prod,ha,prod_union dis,
      prod_image (gap_inj hd zero).injOn]
    simp only [form_gap]
  have alt (i : Fin n) : c i.castSucc * c i.succ * (g i.castSucc * g i.succ) < 0 := by
    unfold g
    rw [mul_mul_mul_comm (∏ k ∈ gaps c, test d k i.castSucc) _ _ _,← mul_assoc]
    exact mul_neg_of_neg_of_pos (alternating hd zero hc i) (mul_pos (positive _) (positive _))
  obtain ⟨w,same,roots,simple⟩ := coefficients hd zero hc size formula alt
  refine ⟨w,S,same,roots,simple,size,?_,?_,fun _ hz rz _ hv rv => unique hd zero real c hz rz hv rv⟩
  · intro h
    rcases mem_union.mp h with h|h
    · simpa using (neg 0 h).1
    exact zero_ne_one (real 0 h rfl)
  have eq : S.filter (fun z => z.im ≠ 0) = U.filter (fun z => z.im ≠ 0) := by
    ext z
    simp only [S,mem_filter,mem_union]
    exact ⟨fun h => ⟨h.1.resolve_left fun hz => h.2 (neg z hz).2,h.2⟩,
      fun h => ⟨Or.inr h.1,h.2⟩⟩
  rw [eq]
  exact imag

end
end Max.Hypotheses.PolyMax.Projective.Endpoint
