import Max.Hypotheses.PolyMax.Annulus.Probe.Gain

/-! # Appending a probe preserves the marked margin -/

namespace Max.Hypotheses.PolyMax.Annulus.Probe

open Finset Distance

set_option autoImplicit false
noncomputable section

variable {n t : ℕ} {H M : ℝ} {p : Fin n → Space} {o : Fin n}

private def before : Option (Fin n) → Option (Fin (n+1)) := Option.map Fin.castSucc

private theorem inj : Function.Injective (before (n := n)) := by
  rintro (_|i) (_|j) h <;> simp_all [before]

private theorem split (s : Finset (Option (Fin (n+1)))) :
    ∃ u : Finset (Option (Fin n)), u.image before = s.erase (some (Fin.last n)) := by
  classical
  refine ⟨s.preimage before inj.injOn,?_⟩
  rw [image_preimage]
  ext i
  rw [mem_filter,mem_erase,and_comm]
  refine and_congr_left fun _ => ?_
  constructor
  · rintro ⟨_|i,rfl⟩ <;> simp [before]
  intro h
  cases i with
  | none => exact ⟨none,rfl⟩
  | some i =>
    obtain ⟨j,rfl⟩ := Fin.exists_castSucc_eq.mpr (show i ≠ Fin.last n from
      fun e => h (congrArg some e))
    exact ⟨some j,rfl⟩

/-- Existing labels keep the same anchor. Each insertion consumes a fixed
power of the node bound, independently of the number of old labels. -/
theorem Separates.append (sep : Separates p H t) (big : 8 ≤ H) (cap : (t:ℝ) ≤ H)
    (mark : Marked p M o) (unit : 1 ≤ M) :
    Marked (Fin.snoc p (curve t)) (M * H^130) o.castSucc := by
  let r : Fin (n+1) → Space := Fin.snoc p (curve t)
  let last := some (Fin.last n)
  have inc (i) : column r (before i) = column p i := by
    cases i <;> simp [column,r,before]
  intro s hs ho c i hi
  obtain ⟨u,eq⟩ := split s
  have mem {j} : before j ∈ s → j ∈ u := by
    intro h
    have ne : before j ≠ last := by cases j <;> simp [last,before]
    have hj : before j ∈ u.image before := eq.symm ▸ (mem_erase.mpr ⟨ne,h⟩)
    obtain ⟨k,hk,he⟩ := mem_image.mp hj
    exact inj he ▸ hk
  have anchor : some o ∈ u := mem ho
  have size : u.card = (s.erase last).card := by rw [← eq,card_image_of_injective _ inj]
  let d := c ∘ before
  let y := ∑ j ∈ u, d j • column p j
  let z := ∑ j ∈ s, c j • column r j
  have old : (∑ j ∈ s.erase last, c j • column r j) = y := by
    rw [← eq,sum_image inj.injOn]
    simp only [inc,y,d,Function.comp_apply]
  have sm : u.card ≤ 4 := size.le.trans (card_erase_le.trans hs)
  have prices : (last ∈ s → ‖c last‖ ≤ H^130 * ‖z‖) ∧ ‖y‖ ≤ H^130 * ‖z‖ := by
    by_cases h : last ∈ s
    · have hz : z = c last • lift (coords (curve t)) + y := by
        unfold z
        rw [← add_sum_erase _ _ h,old]
        simp [column,r,last]
      rw [hz]
      have h3 : u.card ≤ 3 := by rw [size,card_erase_of_mem h]; omega
      exact ⟨fun _ => (sep.gain big cap h3 (c last) d).1,(sep.gain big cap h3 (c last) d).2⟩
    rw [erase_eq_of_notMem h] at old
    change z = y at old
    refine ⟨fun h' => (h h').elim,?_⟩
    rw [old]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by linarith))
  change ‖c i‖ ≤ M * H^130 * ‖z‖
  rw [mul_assoc]
  by_cases h : i = last
  · subst i
    exact (prices.1 hi).trans (le_mul_of_one_le_left (by positivity) unit)
  have belong : i ∈ u.image before := by rw [eq]; exact mem_erase.mpr ⟨h,hi⟩
  obtain ⟨j,hj,rfl⟩ := mem_image.mp belong
  exact (mark u sm anchor d j hj).trans
    (mul_le_mul_of_nonneg_left prices.2 (zero_le_one.trans unit))

end
end Max.Hypotheses.PolyMax.Annulus.Probe
