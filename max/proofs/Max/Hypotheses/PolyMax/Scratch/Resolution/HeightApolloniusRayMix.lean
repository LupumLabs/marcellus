import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayBits
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackOccupied

/-! # A single frame on a mixture of bias and reversal positions

One index covers all regular observations and all ordinary reversal
labels together. Each additional bias index pays for one full line
direction. Overlaps of the populations are allowed. Any restriction
of the positions inherits both alternatives of the validity test.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayMix

open Electrostatics SignSpread.ArcWitness HeightApolloniusOrientation
open HeightApolloniusDemandBits HeightApolloniusRayGraph Finset

set_option autoImplicit false
noncomputable section
open scoped Classical

variable {n b d h u : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {F : Frame n b d}
  {S T : Finset Space} {J : Finset (Option Space)}

def lane (p : Fin n → Space) (q : Fin n → ℝ) : Option Space → Space → Prop
  | none => fun y => Nondegenerate p q y ∨ ∃ i, Ordinary p q i y
  | some c => fun y => c ≠ 0 ∧ Cut p q c y

def Covers (p : Fin n → Space) (q : Fin n → ℝ) (J : Finset (Option Space)) (S : Finset Space) :=
  ∀ x ∈ S, ∃ a ∈ J, lane p q a x

theorem restrict (ok : Valid F p S) (sub : T ⊆ S) : Valid F p T :=
  ⟨fun x hx => ok.1 x (sub hx),ok.2.imp_right fun live x hx => live x (sub hx)⟩

theorem large (ev : Covers p q J S) (big : J.card * 2^u < S.card) :
    ∃ a ∈ J, ∃ T ⊆ S, 2^u < T.card ∧ ∀ y ∈ T, lane p q a y := by
  let part := fun a => S.filter (lane p q a)
  have cover : S ⊆ J.biUnion part := by
    intro y hy
    obtain ⟨a,ha,hit⟩ := ev _ hy
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hy,hit⟩⟩
  by_contra! fail
  have low (a) (ha : a ∈ J) : (part a).card ≤ 2^u := by
    by_contra! high
    obtain ⟨y,hy,no⟩ := fail a ha (part a) (filter_subset ..) high
    exact no (mem_filter.mp hy).2
  exact big.not_ge ((card_le_card cover).trans ((card_biUnion_le ..).trans
    ((sum_le_sum low).trans_eq (by simp))))

theorem needed (ev : Covers p q J S) (ok : Valid F p S)
    (big : J.card * 2^u < S.card) (floor : 5 ≤ h) (room : 49+25*h ≤ u)
    (hn : n ≤ 2^h) (hd : d ≤ 2^h) (un : u ≤ n) : u < b+33+13*h := by
  obtain ⟨a,_,T,sub,many,hit⟩ := large ev big
  have laws := restrict ok sub
  cases a with
  | none =>
    exact HeightApolloniusTrackBits.needed (q := q) laws hit many room hn hd un
  | some c =>
    have high : 0 < T.card := lt_trans (by positivity) many
    obtain ⟨y,hy⟩ := card_pos.mp high
    have pay := HeightApolloniusRayBits.needed (hit y hy).1
      (fun z hz => (hit z hz).2) laws many room hn hd un
    omega

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayMix
