import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldCover

/-! # Paying for angular area around all eligible folds

The shift b is fixed before the number of sites, their geometry or
the charges are specified. The open set and the tests selecting its
centres are independent of the parameterization and of the starts.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldZone

open Electrostatics Resolution.SplitScale RayAtlas RayFoldSignal RayFoldPhysical
open RayFoldCover Metric Set
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n L b : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {C : ℝ} {x : Space} {S : Set Space}

def zone (p : Fin n → Space) (q : Fin n → ℝ) (L b : ℕ) :=
  expand p (L+b) {x | passes p q L x}

def price (n L b : ℕ) := RayClusterGrid.cost n (L+b+1) * 24576

theorem isOpen (p : Fin n → Space) (q : Fin n → ℝ) (L b : ℕ) :
    IsOpen (zone p q L b) := opened ..

theorem includes (h : passes p q L x) (b : ℕ) : x ∈ zone p q L b :=
  mem_iUnion₂.mpr ⟨x,h,mem_ball_self (div_pos (reach_pos h.1.1 (L+b)) (by norm_num))⟩

theorem estimate (hc : Constants C b) (active : ∃ i, q i ≠ 0)
    (legal : S ⊆ Domain p q) (A : Atlas S) (L : ℕ) :
    RaySpatial.mass p q A (zone p q L b) ≤ price n L b := by
  rw [price,Nat.cast_mul,Nat.cast_ofNat]
  unfold zone
  refine bound _ _ hc.pos hc.cap active (fun _ hx => hx.1) ?_ ?_
  · intro x hx
    obtain ⟨_,h⟩ := localize hc active hx
    exact visible h.off h.signal
  intro x hx
  obtain ⟨_,h⟩ := localize hc active hx
  exact local_mass h legal A

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldZone
