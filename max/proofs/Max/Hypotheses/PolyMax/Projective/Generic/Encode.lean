import Max.Hypotheses.PolyMax.Projective.Generic.Chart

/-! # Encoding a solution with an extra row in a chart -/

namespace Max.Hypotheses.PolyMax.Projective.Generic

open Finset
open scoped Classical ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {n b : ℕ} {d c w : Fin n → ℝ} {r : Fin b → ℝ}
  {y : Fin b → ℂ} {S : Finset ℂ} {v : ℂ}

private lemma encode {U : Finset (Fin n)} {o : Fin n} (ho : o ∉ U)
    (e : U ≃ S) (closed : ∀ z ∈ S, conj z ∈ S) (w : Fin n → ℝ) :
    ∃ (ρ : U → U) (t : Fin n → ℝ), t o = 0 ∧
      (∀ j ∉ insert o U, t j = w j) ∧ ∀ i : U, point ρ t i = (e i : ℂ) := by
  let ρ (i : U) := e.symm ⟨conj (e i : ℂ), closed _ (e i).property⟩
  let t (j : Fin n) := if h : j ∈ U then
    (e ⟨j,h⟩ : ℂ).re + (e ⟨j,h⟩ : ℂ).im else if j = o then 0 else w j
  have te (i : U) : t i = (e i : ℂ).re + (e i : ℂ).im := by simp [t,i.property]
  refine ⟨ρ,t,by simp [t,ho],?_,?_⟩
  · intro j hj
    simp only [mem_insert,not_or] at hj
    simp [t,hj.1,hj.2]
  intro i
  have ci : (e (ρ i) : ℂ) = conj (e i : ℂ) := by simp [ρ]
  rw [point,te,te,ci]
  apply Complex.ext <;> simp
  ring

private lemma slots {U : Finset (Fin n)} (e : U ≃ S)
    {ρ : U → U} {t : Fin n → ℝ} (he : ∀ i : U, point ρ t i = (e i : ℂ))
    (z : ℂ) (hz : z ≠ 0 → z ∈ S) : ∃ a, slot ρ t a = z := by
  by_cases h : z = 0
  · exact ⟨none,h.symm⟩
  refine ⟨some (e.symm ⟨z,hz h⟩),?_⟩
  simp [slot,he]

theorem in_chart (hd : Function.Injective d) (hn : NoPole d y)
    (nw : ∃ i, w i ≠ 0) (hw : w = weights d c r y)
    (hs : ∀ u ∈ S, Root d w u) (hv : Root d w v)
    (closed : ∀ z ∈ S, conj z ∈ S) (cover : ∀ i, y i ≠ 0 → y i ∈ S)
    (extra : v ≠ 0 → v ∈ S) (repeated : v ∈ S → cross d w v v = 0) :
    ∃ (U : Finset (Fin n)) (o : Fin n) (ρ : U → U) (a : Option U)
        (f : Fin b → Option U) (t : Fin n → ℝ),
      t o = 0 ∧ DifferentiableAt ℝ (chart d r U o ρ a f) t ∧ chart d r U o ρ a f t = c := by
  have hcard : S.card < (univ : Finset (Fin n)).card := by
    simpa using card_lt hd hs hv repeated nw
  obtain ⟨U,_,hu⟩ := exists_subset_card_eq hcard.le
  obtain ⟨o,_,ho⟩ := exists_mem_notMem_of_card_lt_card (hu ▸ hcard :
    U.card < (univ : Finset (Fin n)).card)
  let e : U ≃ S := Fintype.equivOfCardEq (by simpa using hu)
  obtain ⟨ρ,t,ht0,tw,he⟩ := encode ho e closed w
  obtain ⟨a,ha⟩ := slots e he v extra
  choose f hf using fun i => slots e he (y i) (cover i)
  have de (x : ℝ) : denom ρ a t x = denominator S v x := by
    unfold denom denominator
    rw [ha,← prod_coe_sort S]
    exact congrArg _ (Fintype.prod_equiv e (fun i => form x (point ρ t i))
      (fun z => form x z) fun i => by rw [he])
  refine ⟨U,o,ρ,a,f,t,ht0,chart_diff o r ?_ ?_,?_⟩
  · intro i j
    simp only [hf]
    exact hn i j
  · intro j
    rw [de]
    exact denominator_ne hs hv j
  have size : (insert o U).card = S.card + 1 := by rw [card_insert_of_notMem ho,hu]
  funext j
  simp only [chart,de,hf,recover_eq hd hs hv repeated size tw,hw,weights]
  exact mul_div_cancel_right₀ _ (prod_factor_ne hn r j)

end
end Max.Hypotheses.PolyMax.Projective.Generic
