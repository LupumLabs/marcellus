import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentGrid
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedList

/-! # Paying every fold detected by a fixed list of transport plans

Each plan costs the old unsigned fold price, regardless of its number
of edges. One observation may use any center, prefix and plan. The
estimate concerns a single physical array across the entire list. The
number of signed transport plans remains an explicit factor.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentZone

open RayMomentSignal RayMomentPhysical RayMomentGrid RaySignedPlan RaySignedList
open RayFoldCover RayAtlas Set MeasureTheory
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {n l L b : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {a : Plan n l} {C : ℝ} {S : Set Space} {x : Space}

def one (p : Fin n → Space) (q : Fin n → ℝ) (a : Plan n l) (L b : ℕ) :=
  expand p (L+b) {x | eligible p q a L x}

private theorem aggregate {α : Type} [Fintype α] (μ : Measure Space) (V : α → Set Space)
    (r : ℝ≥0∞) (h : ∀ i, μ (V i) ≤ r) :
    μ (⋃ i, V i) ≤ Fintype.card α * r := by
  apply (measure_iUnion_le _).trans
  rw [tsum_fintype]
  apply (Finset.sum_le_sum (fun i _ => h i)).trans_eq
  simp

theorem single (hc : RayMomentPhysical.Budget C b)
    (legal : S ⊆ Domain p (add q a)) (A : Atlas S) (L : ℕ) :
    RaySpatial.mass p (add q a) A (one p q a L b) ≤ RayFoldZone.price n L b := by
  let T := {x | eligible p q a L x}
  let V (u : RayClusterGrid.Cell n (L+b+1)) := expand p (L+b) (T ∩ tile p q a u)
  have sub : one p q a L b ⊆ ⋃ u, V u := by
    intro y hy
    obtain ⟨x,hx,near⟩ := mem_iUnion₂.mp hy
    obtain ⟨u,h⟩ := cover hc hx
    exact mem_iUnion.mpr ⟨u,mem_iUnion₂.mpr ⟨x,⟨hx,h⟩,near⟩⟩
  have amt (u : RayClusterGrid.Cell n (L+b+1)) : RaySpatial.mass p (add q a) A (V u) ≤ 24576 := by
    rcases (T ∩ tile p q a u).eq_empty_or_nonempty with h|⟨x,hx⟩
    · unfold V
      rw [h]
      simp [expand]
    apply le_trans _ (mass hc hx.1 legal A)
    apply measure_mono
    intro y hy
    obtain ⟨z,hz,w⟩ := mem_iUnion₂.mp hy
    exact RayMomentGrid.near (critical hx.1).1 hx.2 hz.2 w
  rw [RayFoldZone.price,Nat.cast_mul,Nat.cast_ofNat,← RayClusterGrid.card]
  exact (measure_mono sub).trans (aggregate _ V 24576 amt)

variable {ι : Type} {π : ι → Plan n l}

def zone (p : Fin n → Space) (q : Fin n → ℝ) (π : ι → Plan n l) (L b : ℕ) :=
  ⋃ i, one p (remain q (π i)) (π i) L b

theorem isOpen (p : Fin n → Space) (q : Fin n → ℝ) (π : ι → Plan n l) (L b : ℕ) :
    IsOpen (zone p q π L b) := isOpen_iUnion fun _ => opened ..

theorem includes {i : ι} (h : eligible p (remain q (π i)) (π i) L x) (b : ℕ) :
    x ∈ zone p q π L b := by
  have rp := Resolution.SplitScale.reach_pos (critical h).1 (L+b)
  exact mem_iUnion.mpr ⟨i,mem_iUnion₂.mpr ⟨x,h,Metric.mem_ball_self
    (div_pos rp (by norm_num))⟩⟩

def price (n L b k : ℕ) := k * RayFoldZone.price n L b

theorem estimate [Fintype ι] (hc : RayMomentPhysical.Budget C b) (legal : S ⊆ Domain p q)
    (A : Atlas S) (π : ι → Plan n l) (L : ℕ) :
    RaySpatial.mass p q A (zone p q π L b) ≤ price n L b (Fintype.card ι) := by
  have each (i) : RaySpatial.mass p q A (one p (remain q (π i)) (π i) L b) ≤
      RayFoldZone.price n L b := by
    have whole : S ⊆ Domain p (add (remain q (π i)) (π i)) := by rwa [total]
    simpa only [total] using single hc whole A L
  rw [price,Nat.cast_mul]
  exact aggregate _ _ _ each

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentZone
