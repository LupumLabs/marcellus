import Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyWitness

/-! # Simultaneously severe strict records are an equivalent rate problem

These conditions cost one additional source and half the retained
exponent. At this new size the array beats every smaller array by at
least one equilibrium. There is no assumption that it maximizes its
own size. Neither implication gives a subexponential bound without a
new geometric input. In particular the result leaves the original
maximizing jump criterion available as a strictly different test.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyRate

open Electrostatics Challenge Set Filter Topology JourneyWitness

set_option autoImplicit false
noncomputable section

open Rates Resolution.BranchFlatNormal

variable {n d : ℕ}

theorem sufficient (h : Witness n d) : 2^(depth n d/2) < maxCount (n+1) := by
  obtain ⟨j,T,L,_,_,pop,choose⟩ := h
  have pos := (Nat.zero_le _).trans_lt pop
  have many : 0^3 < T.card := by simpa using pos
  obtain ⟨K,k⟩ := (choose 1 one_pos 0 many 0 le_rfl 10 (by norm_num [level])).exists
  obtain ⟨B,b⟩ := k.exists
  obtain ⟨C,u,v,w,copy,obs,_⟩ := b (level 0) le_rfl
  have sub : range u ⊆ isolatedLocus C.1 C.2 := le_isolated _ (range_subset_iff.mpr
    fun r => mem_nondegenerate_iff.mpr (copy.severe.joint.table.regular r))
  have high := obs.starts.encard_range.trans
    ((encard_mono sub).trans (isolated_le_maxCount w.data.inj w.data.active))
  rw [ENat.card_eq_coe_fintype_card,Fintype.card_coe,ENat.coe_le_coe] at high
  exact pop.trans_le high

theorem shift (hn : 1 ≤ n) (d : ℕ) : (n+1)/(256*d) ≤ depth n d/2 := by
  rw [depth,Nat.div_div_eq_div_mul,show 256*d = 2*(64*d*2) by ring,
    ← Nat.div_div_eq_div_mul]
  exact Nat.div_le_div_right (by omega)

def Exclusion : Prop := ∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, ¬Witness n d

theorem criterion : Exclusion ↔ Rate.Subexp := by
  constructor
  · intro h
    apply DeleteRate.criterion.mp
    intro d hd
    filter_upwards [h d hd,necessary hd] with n no get jump
    exact no (get jump)
  intro h d hd
  obtain ⟨N,low⟩ := eventually_atTop.1 (h (256*d) (by omega))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with n hn hp bad
  exact (sufficient bad).not_ge ((low (n+1) (by omega)).trans
    (Nat.pow_le_pow_right (by decide) (shift hp d)))

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyRate
