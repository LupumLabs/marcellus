import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusSheet
import Max.Hypotheses.PolyMax.Cascade.GainMaximum
import Max.Hypotheses.PolyMax.Diagonal.JointTailSlice

/-! # Regular-section refusal on one collapsing physical family

There are M = 2m named regular starts and N = M+2 active sites.
Prescribe the weakness tolerance ε first. The orientation, single
nearest label and source separation are fixed before the field
depth d, band depth L, relative spatial cutoff σ and section depth D.
The field array itself may depend on all these parameters.

At its common smaller positive tolerance the same names all pass,
and the angular cost of the regular exclusions, summed over names,
is at most M · 2^(−L−3). On the surviving window there is no such
entry at all. Nevertheless the severe terminal area remaining after
the personal measurable envelopes is at least (1−2^(−L−3)) M/2.
Every position of every corresponding lift, including its limits,
has the same unique nearest label. The entire family bypasses all
near-to-far panes through depth D, all comparably sized relative
excursions and all annular crossings with a nonzero inner net.

The local inventory has M+1 roots, strictly below maxCount N.
This refutes a universal quarter-sample estimate using only these
sections on arbitrary samples. It leaves open estimates on large
maximizing inventories and at scales chosen below the cutoff.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusRefusal

open BranchCircleInverse BranchPairsData BranchPairsRayBasin BranchPairsRayWeakRoom
open BranchPairsRayFocusRealize BranchPairsRayFocusRoutes BranchPairsRayFocusMass
open BranchPairsRayFocusSheet BranchPairsRayFocusCore BranchPairsRayWeakWide
open BranchPairsRayWeakFloor BranchPairsRayWeakStrip BranchPairsRayWeakLevel
open BranchPairsRayWeakReplay Diagonal JointWeakUse Set
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {m e d D L : ℕ} {a : Data (N m)} {z : Fin (2*m) → Space} {i : Fin (N m)}
  {s ε R h δ σ : ℝ} {S : Set Space}

def slice {n M : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
    {x : Fin M → Space} (b : Level.Sample p q 0 x) (τ : ℝ) (d L : ℕ) :=
  JointTailSlice.core b τ d ∩ RayIntegral.bearing p q ⁻¹' window (width L)

theorem exact_slice {n M : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
    {x : Fin M → Space} (b : Level.Sample p q 0 x) (τ : ℝ) (d L : ℕ) :
    slice b τ d L = portion b τ d (window (width L)) := rfl

theorem quarter (L : ℕ) : width L ≤ 1/4 := by
  rw [width,← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    ((show (4:ℝ) ≤ 2^2 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by omega)))

theorem short (mp : 0 < m) : 2*m+1 < Challenge.maxCount (N m) := by
  have bound := Cascade.GainMaximum.block (n := N m) (by decide : 3 ≤ 3)
    (by unfold N; omega)
  unfold N at *
  omega

structure Result (a : Data (N m)) (z : Fin (2*m) → Space) (i : Fin (N m))
    (s ε σ : ℝ) (d L D : ℕ) (S : Set Space) (R h δ : ℝ)
    (b : Routes a z i (bill (N m) s d) R h δ (width L)) : Prop where
  nonneutral : (∑ j, a.2 j) ≠ 0
  replay : ∃ M, Record a z ε s d L M R h δ b.basin
  local_size : (BranchCircleCone.roots a 0 R).encard = ↑(2*m+1)
  insufficient : 2*m+1 < Challenge.maxCount (N m)
  bypass : Bypass a z i (width L) σ D S
  common : ∀ x ∈ visits a z (width L), visits a z (width L) ⊆
    connectedComponentIn (smallField a.1 a.2 (bill (N m) s d)⁻¹) x
  lower : (m:ℝ≥0∞) * ENNReal.ofReal (1-width L) ≤
    RayApart.charge a.1 a.2 (slice b.basin.sample (priceAt a.2 s) d L)
  ratio : 3 * ((2*m:ℕ):ℝ≥0∞) ≤
    8 * RayApart.charge a.1 a.2 (slice b.basin.sample (priceAt a.2 s) d L)
  exceeds : ((2*m:ℕ):ℝ≥0∞) <
    4 * JointTailSlice.unpaid b.basin.sample (priceAt a.2 s) d

theorem certify (mp : 0 < m) (hp : 0 < h) (hi : 250 ≤ 2^e * ε) (sp : 0 < s)
    (test : Replay (Safe e s d) a (bill (N m) s d) R h δ)
    (b : Routes a z i (bill (N m) s d) R h δ (width L))
    (avoid : Bypass a z i (width L) σ D S) :
    Result a z i s ε σ d L D S R h δ b := by
  have ok := layout_ok test
  obtain ⟨M,models⟩ := menu a.1 a.2 d
  have recd := BranchPairsRayWeakReplay.certify sp hp hi ok b.basin (stay b) models
  have large := lower sp test b recd.floor (size L).1
  have ratio := BranchPairsRayFocusCore.compare (quarter L) large
  have gt := strict (by omega : 0 < 2*m) ratio
  refine ⟨net ok,⟨M,recd⟩,test.1.1.exact_count,short mp,avoid,?_,large,ratio,
    gt.trans_le (mul_le_mul_right (RayApart.mono _ _ inter_subset_left) _)⟩
  have pp : 0 < bill (N m) s d :=
    div_pos (by positivity) (BranchPairsRayWeakFloor.positive sp)
  intro x hx y hy
  exact BranchPairsRayCell.component b.basin pp (confined b hx).1 (confined b hy).1

theorem actual (m : ℕ) (mp : 0 < m) (ep : 0 < ε) :
    ∃ (i : Fin (N m)) (e : ℕ) (s : ℝ), 250 ≤ 2^e * ε ∧ 0 < s ∧ s ≤ 1 ∧
      ∀ d L D : ℕ, ∀ σ : ℝ, 0 < σ → ∀ S : Set Space, 0 ∉ closure S →
      ∃ (a : Data (N m)) (z : Fin (2*m) → Space) (R h δ : ℝ),
        0 < R ∧ 0 < h ∧ 0 < δ ∧ Replay (Safe e s d) a (bill (N m) s d) R h δ ∧
        ∃ b : Routes a z i (bill (N m) s d) R h δ (width L),
          Result a z i s ε σ d L D S R h δ b := by
  obtain ⟨e,big⟩ := pow_unbounded_of_one_lt (250/ε) (by norm_num : (1:ℝ) < 2)
  have hi := ((div_lt_iff₀ ep).mp big).le
  obtain ⟨i,s,sp,sl,pick⟩ := BranchPairsRayFocusFamily.family m e mp
  refine ⟨i,e,s,hi,sp,sl,fun d L D σ pos S far => ?_⟩
  obtain ⟨η,ep,tiny,miss⟩ := BranchPairsRayFocusSheet.radius S far pos D
  obtain ⟨a,z,R,h,δ,rp,hp,dp,sh,test,b⟩ :=
    pick d (bill (N m) s d) η (width L) ep (size L).1 (size L).2
  exact ⟨a,z,R,h,δ,rp,hp,dp,test,b,certify mp hp hi sp test b
    (BranchPairsRayFocusSheet.bypass pos test b sh tiny miss)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusRefusal
