import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusRefusal
import Max.Hypotheses.PolyMax.Diagonal.JointTailBox

/-! # No visit paid by any menu of the prescribed depth

The pane centers and directions can depend on the full sample and
on the endpoint. A single prescribed section only needs the origin
outside its closure. The pane and sphere tests allow variable
centers with a near visit, and need no such avoidance hypothesis.
The claims concern the actual regular routes in JointTailSection,
including every possible arriving index.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusSection

open Electrostatics BranchCircleInverse BranchPairsData BranchPairsRayFocusRoutes
open BranchPairsRayFocusSheet BranchPairsRayFocusBypass BranchPairsRayFocusRefusal
open BranchPairsRayWeakWide BranchPairsRayWeakFloor BranchPairsRayWeakLevel
open BranchPairsRayWeakReplay Diagonal JointTailVisit JointTailSection JointTailChord
open RayTrace RayIntegral PolyMax.Resolution.SplitScale Metric Set
open scoped RealInnerProductSpace ENNReal

set_option autoImplicit false
noncomputable section

variable {m d D L U K : ℕ} {a : Data (N m)} {z : Fin (2*m) → Space} {i : Fin (N m)}
  {s ε R h δ σ : ℝ} {S : Set Space} {x y c e : Space}
  {b : Routes a z i (bill (N m) s d) R h δ (width L)}

abbrev kept (b : Routes a z i (bill (N m) s d) R h δ (width L)) :=
  slice b.basin.sample (priceAt a.2 s) d L

theorem approach (hy : y ∈ kept b) {j : Fin (2*m)} {t : unitInterval}
    (hit : (t,x) ∈ route a.1 a.2 (z j) (field a.1 a.2 y)) :
    x ∈ visits a z (width L) :=
  ⟨j,_,hy.1.1.1.1.2,hy.2,t,subset_closure hit⟩

theorem avoid (proof : Result a z i s ε σ d L D S R h δ b) (hy : y ∈ kept b) :
    y ∉ collects b.basin.sample S := by
  rintro ⟨_,_,_,_,on,here⟩
  exact (proof.bypass _ (approach hy on)).1 here

theorem panes (proof : Result a z i s ε σ d L D S R h δ b) (hy : y ∈ kept b)
    (under : U ≤ D) (unit : ‖e‖ = 1) (hx : x ∈ visits a z (width L))
    (near : dist c x ≤ reach a.1 c U / 8) :
    y ∉ collects b.basin.sample (JointTailPlane.panes a.1 c e U) := by
  rintro ⟨_,_,_,_,on,_,eq⟩
  have skip := (proof.bypass _ hx).2.2 _ (approach hy on)
  exact (((skip.2 c _ (.inr (.inl ⟨U,under,rfl⟩))).2 near).2 e unit).ne eq

theorem sphere (proof : Result a z i s ε σ d L D S R h δ b) (hy : y ∈ kept b)
    {r : ℝ} (fit : Suitable a.1 σ D c r) (hx : x ∈ visits a z (width L))
    (near : dist c x ≤ r / 8) :
    y ∉ collects b.basin.sample (Metric.sphere c r) := by
  rintro ⟨_,_,_,_,on,eq⟩
  have skip := (proof.bypass _ hx).2.2 _ (approach hy on)
  have lt := ((skip.2 c _ fit).2 near).1
  rw [mem_sphere] at eq
  rw [dist_comm] at lt
  linarith only [lt,eq,dist_nonneg.trans near]

theorem unseen (proof : Result a z i s ε σ d L D S R h δ b)
    (under : bits U K ≤ D) (centers : Set Space) (hy : y ∈ kept b) :
    y ∉ seen b.basin.sample centers U K := by
  rintro ⟨_,_,c,_,_,_,_,⟨⟨t,x⟩,hx,near⟩,⟨v,w⟩,hw,far⟩
  have skip := (proof.bypass _ (approach hy hx)).2.2 _ (approach hy hw)
  let r := reach a.1 c (bits U K)
  change dist c x < r/64 at near
  change 4*r < dist c w at far
  have rp : 0 < r := by linarith only [dist_nonneg.trans_lt near]
  have le := (skip.2 c r (.inr (.inl ⟨_,under,rfl⟩))).1 (by linarith only [near,rp])
  linarith only [rp,le,far]

theorem unpaid {ι : Type} (proof : Result a z i s ε σ d L D S R h δ b)
    (under : bits U K ≤ D) (centers : ι → Set Space) :
    kept b ⊆ JointTailSlice.core b.basin.sample (priceAt a.2 s) d \
      JointTailBox.paid b.basin.sample (priceAt a.2 s) d U K centers := by
  intro y hy
  refine ⟨hy.1,?_⟩
  rintro ⟨_,hit⟩
  obtain ⟨j,mem⟩ := mem_iUnion.mp hit
  exact unseen proof under (centers j) hy mem

theorem retained {ι : Type} (proof : Result a z i s ε σ d L D S R h δ b)
    (under : bits U K ≤ D) (centers : ι → Set Space) :
    3 * ((2*m:ℕ):ℝ≥0∞) ≤ 8 * RayApart.charge a.1 a.2
      (JointTailSlice.core b.basin.sample (priceAt a.2 s) d \
        JointTailBox.paid b.basin.sample (priceAt a.2 s) d U K centers) :=
  proof.ratio.trans (mul_le_mul_right (RayApart.mono _ _ (unpaid proof under centers)) _)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusSection
