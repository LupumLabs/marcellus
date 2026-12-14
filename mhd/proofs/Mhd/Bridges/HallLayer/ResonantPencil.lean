import Mhd.Bridges.HallLayer.Resonance
import Mhd.Bridges.HallLayer.PairCollision
import Mhd.Hall.Layer.ResonantCarrier
import Mhd.Hall.Layer.ResonantReports

/-! The two extracted constructors on the same reflected quintic experiment. -/

namespace Mhd.LayerCertificate.Resonance

open Aeneas Aeneas.Std Result
open Mhd.Generated.HallResonance Mhd.Generated.HallPencil
open Mhd.HallLayer.ResonantWord

def measured : Orientation → PairMoments
  | .Forward => Pair.quinticWords 3953#i32
  | .Reflected => Pair.quinticWords (-3953)#i32

private theorem completed {o r : Orientation} (hop : opposite o = ok r) :
    ∃ p q, complete_pair (measured o) = ok (.Ok p) ∧
      complete_pair (measured r) = ok (.Ok q) ∧
      Pair.Represents p.moments (polarity o / 2) ∧
      Pair.Represents q.moments (polarity r / 2) ∧
      Pair.lastMass p.second_mass = Pair.lastMass q.second_mass ∧
      p.moments.bubble_coupling.val ≠ q.moments.bubble_coupling.val := by
  obtain ⟨p, q, hp, hq, ep, eq, same, diff⟩ := Pair.quintic_pair
  cases o <;> simp [opposite] at hop <;> subst r
  · exact ⟨p, q, hp, hq, ep, eq, same, diff⟩
  · exact ⟨q, p, hq, hp, eq, ep, same.symm, Ne.symm diff⟩

/-- On every link the measured sign survives completion, even at sine ties. -/
theorem quintic_link {n m : U32} (hm : 0 < m.val) (h : 4 * m.val < n.val) (i : U32) :
    let s := sign n.val m.val i.val
    ∃ o r p q, orientation n m i = ok (.Ok o) ∧ opposite o = ok r ∧
      complete_pair (measured o) = ok (.Ok p) ∧ complete_pair (measured r) = ok (.Ok q) ∧
      Pair.Represents p.moments (s / 2) ∧ Pair.Represents q.moments (-s / 2) ∧
      Pair.lastMass p.second_mass = Pair.lastMass q.second_mass ∧
      p.moments.bubble_coupling.val ≠ q.moments.bubble_coupling.val := by
  obtain ⟨o, r, ho, hr, eo, er⟩ := reflected_pair hm h i
  obtain ⟨p, q, hp, hq, ep, eq, same, diff⟩ := completed hr
  rw [eo] at ep
  rw [er] at eq
  exact ⟨o, r, p, q, ho, hr, hp, hq, ep, eq, same, diff⟩

/-- All machine indices, including the seam, follow the positive-tie rule. -/
theorem sine_spec {n m : U32} (hm : 0 < m.val) (h : 4 * m.val < n.val) (i : U32) :
    ∃ o r, orientation n m i = ok (.Ok o) ∧ opposite o = ok r ∧
      polarity o = (if 0 ≤ Real.sin (Mhd.HallLayer.ResonantCarrier.phase n.val m.val i.val)
        then 1 else -1) ∧ polarity r = -polarity o := by
  obtain ⟨o, r, ho, hr, eo, er⟩ := reflected_pair hm h i
  exact ⟨o, r, ho, hr, eo.trans (Mhd.HallLayer.ResonantCarrier.sign_eq (by omega) _ _),
    by rw [eo, er]⟩

open Mhd.HallLayer.ResonantReports Mhd.HallLayer.Overlap

/-- At fixed positive amplitude and resistance, the two generated periodic
words defeat either prescribed instrument. Both signed additions separate them. -/
theorem stack_witness {n m : U32} (hm : 0 < m.val) (h : 4 * m.val < n.val)
    {α : ℝ} (ha : 0 < α) :
    ∃ σ τ : ℕ → ℝ, σ n.val = σ 0 ∧ τ n.val = τ 0 ∧
      (∀ i : U32, ∃ o r, orientation n m i = ok (.Ok o) ∧ opposite o = ok r ∧
        polarity o = σ i.val ∧ polarity r = τ i.val) ∧
      array n.val cubic α σ = array n.val cubic α τ ∧
      array n.val quintic α σ = array n.val quintic α τ ∧
      array n.val cubicMixed α σ ≠ array n.val cubicMixed α τ ∧
      array n.val quinticMixed α σ ≠ array n.val quinticMixed α τ := by
  have seam := sign_period n.val m.val 0 (by omega)
  rw [Nat.zero_add] at seam
  have same := collision (binary n.val m.val) (binary n.val m.val).neg n.val α
  exact ⟨sign n.val m.val, -sign n.val m.val, seam, congrArg Neg.neg seam, reflected_pair hm h,
    same.1, same.2, distinguished h ha⟩

end Mhd.LayerCertificate.Resonance
