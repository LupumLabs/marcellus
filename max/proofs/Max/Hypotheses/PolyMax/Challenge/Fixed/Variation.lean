import Max.Hypotheses.PolyMax.Challenge.Fixed.Record

/-! # The fixed-strength record is lower semicontinuous

Retain the regular roots of a maximizing representative. Other roots
may appear, including roots entering from infinity when the mass changes.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Fixed

open Electrostatics Filter Topology Set Path

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {q : Fin n → ℝ}

theorem record_near (hn : 0 < n) (hq : ∀ i, q i ≠ 0) :
    ∀ᶠ w in 𝓝 q, (∀ i, 0 < w i * q i) ∧ record q ≤ record w := by
  obtain ⟨p,h,_⟩ := maximum hn hq
  let S := equilibria q p
  have card : S.encard = record q := h.count
  letI := (encard_ne_top_iff.mp (card.trans_ne (ENat.coe_ne_top _))).fintype
  have reg (x : S) := h.reg x (mem_iff.mp x.property)
  have stay := regular_persistence h.inj hq Subtype.val_injective reg
  have tend : Tendsto (fun w => (p,w)) (𝓝 q) (𝓝 (p,q)) :=
    (continuous_const.prodMk continuous_id).tendsto _
  filter_upwards [tend.eventually stay] with w hw
  obtain ⟨_,sign,y,inj,good⟩ := hw
  refine ⟨sign,ENat.coe_le_coe.mp ?_⟩
  rw [← card]
  exact (encard_of_injection inj (fun i => mem_nondegenerate_iff.mpr (good i))).trans
    ((encard_mono (le_isolated _ Subset.rfl)).trans (isolated_le h.inj w))

private theorem le_scale (hn : 0 < n) (hq : ∀ i, q i ≠ 0) {t : ℝ} (nz : t ≠ 0) :
    record q ≤ record (t • q) := by
  obtain ⟨p,h,_⟩ := maximum hn hq
  have g : AtCount (p,t • q) (record q) := by
    simpa only [one_smul] using h.toAtCount.scale zero_lt_one nz
  exact ENat.coe_le_coe.mp (g.count.ge.trans (regular_le h.inj g.reg))

theorem record_smul (hn : 0 < n) (hq : ∀ i, q i ≠ 0) {t : ℝ} (nz : t ≠ 0) :
    record (t • q) = record q := by
  have live : ∀ i, (t • q) i ≠ 0 := fun i => mul_ne_zero nz (hq i)
  apply le_antisymm _ (le_scale hn hq nz)
  simpa only [inv_smul_smul₀ nz] using le_scale hn live (inv_ne_zero nz)

end
end Max.Hypotheses.PolyMax.Challenge.Fixed
