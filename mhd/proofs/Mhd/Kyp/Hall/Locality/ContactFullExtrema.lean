import Mhd.Kyp.Hall.Locality.ContactFullOrder

/-!
# Least and greatest symmetric storage at the selected contact

Both order endpoints give identically zero performance. Their difference
is positive except on the plane of the two harmonic states.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Envelope
noncomputable section

open Matrix

namespace Contact

def extreme (s l t k y z : ℝ) :=
  storage s l t k y (pivot s t k y) (radius₁ s k*z) (radius₂ s t k y*z)

private theorem equal_iff {s l t k y A B σ τ j : ℝ} (hs : 0 < s) (hl : 0 < l)
    (h : Circle s t k y A B σ τ j) (x : Fin 4 → ℝ) :
    x ⬝ᵥ (storage s l t k y j (A*(-τ)) (B*(-τ)) *ᵥ x) =
      x ⬝ᵥ (storage s l t k y j (A*τ) (B*τ) *ᵥ x) ↔
      x 3 = y*x 0 ∧ x 2 = t*x 1 := by
  rw [eq_comm,← sub_eq_zero,difference,mul_eq_zero,or_iff_right (unit_pos hs hl).ne']
  unfold Modal.pair
  have ha := mul_pos h.pos₁ h.pos
  have hb := mul_pos h.pos₂ h.pos
  constructor
  · intro he
    constructor
    · by_contra hn
      linarith only [he,mul_pos ha (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)),
        mul_nonneg hb.le (sq_nonneg (x 2-t*x 1))]
    · by_contra hn
      linarith only [he,mul_pos hb (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)),
        mul_nonneg ha.le (sq_nonneg (x 3-y*x 0))]
  rintro ⟨h₁,h₂⟩
  rw [h₁,h₂]
  ring

end Contact

open Contact

/-- The Loewner extrema are explicit. They coincide precisely on the
harmonic plane and solve the performance equation on every input. -/
theorem contact_extrema {s l t g : ℝ} (hs : 0 < s) (hl : 0 < l) (hg : g = scale s l)
    (hguard : 4/(4+s^2) < g) (ht : -s/2+s/(7*g) < t) (hq : 0 < 1-s*t)
    (hp : quartic s t g = 0) (hd : slope s t g = 0) :
    let k := 2/(7*g)
    let y := mix s t k
    let τ := height s t k y
    let L := extreme s l t k y (-τ)
    let H := extreme s l t k y τ
    L.IsSymm ∧ H.IsSymm ∧
    (∀ x, modePerformance s l L x = 0 ∧ modePerformance s l H x = 0) ∧
    (∀ x, x ⬝ᵥ (L *ᵥ x) = x ⬝ᵥ (H *ᵥ x) ↔ x 3 = y*x 0 ∧ x 2 = t*x 1) ∧
    ∀ U : Matrix (Fin 4) (Fin 4) ℝ, U.IsSymm → (∀ x, 0 ≤ modePerformance s l U x) →
      ∀ x, x ⬝ᵥ (L *ᵥ x) ≤ x ⬝ᵥ (U *ᵥ x) ∧ x ⬝ᵥ (U *ᵥ x) ≤ x ⬝ᵥ (H *ᵥ x) := by
  intro k y τ L H
  have hg' : 0 < g := hg.symm ▸ scale_pos hs hl
  have hk : 0 < k := by unfold k; positivity
  have hden : 0 < den s t k := by
    unfold den
    have : 0 < 2-s*t := by linarith
    positivity
  obtain ⟨ha,hb⟩ := interior hs hguard ht hq hp hd
  have hc := circle hk hden rfl ha hb
  refine ⟨storage_symmetric _ _ _ _ _ _ _ _,storage_symmetric _ _ _ _ _ _ _ _,?_,
    Contact.equal_iff hs hl hc,?_⟩
  · intro x
    obtain ⟨hf,hf'⟩ := root hg' hp hd
    have he := Contact.performance hs hl (show k = 2/(7*scale s l) by rw [← hg]) hden hf hf' rfl
    unfold L H extreme
    rw [he,he,hc.zero (neg_sq τ),hc.zero (z := τ) rfl,mul_zero]
    exact ⟨rfl,rfl⟩
  intro U hU h x
  obtain ⟨e,α,β,rfl,hc'⟩ := (contact_full hs hl hg hq hp hd U).mp ⟨hU,h⟩
  have hv := hc.extremal hc' (x 3-y*x 0) (x 2-t*x 1)
  unfold L H extreme
  constructor <;> rw [← sub_nonneg,difference]
  · exact mul_nonneg (unit_pos hs hl).le hv.1
  · exact mul_nonneg (unit_pos hs hl).le hv.2

end
end Mhd.Kyp.Hall.Model.Cycle.Envelope
