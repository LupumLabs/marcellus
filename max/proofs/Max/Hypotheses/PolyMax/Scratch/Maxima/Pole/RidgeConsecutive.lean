import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeNarrow
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeQuasi
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeDiffBranch

/-! # Overlap of consecutive fresh arcs on one regular ridge

Lean proved. In the exact six-site example of RidgeExample, the two
distinct fresh arcs with overlapping charge intervals are consecutive
in radius. There is no intervening maximum arc, at any positive strength.
Every fixed positive charge gives at most two maxima on this closed part
of the ridge, and the original charge attains two.

RidgeDiff and RidgeDiffLaw implement nested differentiation. RidgeDiffPath
and RidgeDiffFirst check the real derivatives. The sign test G corresponds
to a decreasing charge by RidgeDiffSlope and RidgeDiffBranch. The kernel
certificate RidgeDiffBounds covers the square [−δ,δ]² with eight strips.
There the second derivative of G along the angular level field is positive.
RidgeNarrow places the relevant part of the whole ridge in that square.
RidgeQuasi shows that the peak set there has only endpoint components.

Open. This does not control a third arc outside the two radii or on a
different ridge. The one-near case of S2 remains open.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeConsecutive

open Set Function Ridge RidgeArcs RidgeBranch RidgeBase RidgeFar RidgeOverlap
open RidgeBoxPlane RidgeBoxField RidgeBoxSites RidgeExampleData RidgeNarrow RidgeExample
open RidgeExampleSites (single U)
open RidgeDiff (G DG DDG reals)
open RidgeDiffBranch (abscissa ordinate)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

/-- Distinct maximum arcs ordered on a common regular ridge, with no intervening
maximum arc. The test includes peaks of all positive charges. -/
structure Consecutive {n : ℕ} (P : Fin n → Space) (Q : Fin n → ℝ) (k : Fin n)
    (v : Space) (b : ℝ) (W : Set Space) (x y : Space) : Prop where
  first : x ∈ peaks P Q k v b W
  second : y ∈ peaks P Q k v b W
  ordered : dist x (P k) < dist y (P k)
  together : y ∈ connectedComponentIn (ridges P Q k v b W) x
  different : connectedComponentIn (peaks P Q k v b W) x ≠
    connectedComponentIn (peaks P Q k v b W) y
  between : ∀ z ∈ connectedComponentIn (ridges P Q k v b W) x,
    dist z (P k) ∈ Icc (dist x (P k)) (dist y (P k)) → z ∈ peaks P Q k v b W →
    z ∈ connectedComponentIn (peaks P Q k v b W) x ∨
      z ∈ connectedComponentIn (peaks P Q k v b W) y

/-- The staircase proposal restricted to consecutive A arcs. -/
def SuccessiveDisjoint : Prop :=
  ∀ {n : ℕ} {P : Fin n → Space} {Q : Fin n → ℝ} {i j k : Fin n}
    {v e x y : Space} {b : ℝ}, Single P Q i j k v e b →
    let W := side P i e
    let A := connectedComponentIn (peaks P Q k v b W) x
    let C := connectedComponentIn (peaks P Q k v b W) y
    Consecutive P Q k v b W x y → A ∈ fresh P Q k v b W → C ∈ fresh P Q k v b W →
      Disjoint (interval P Q k A) (interval P Q k C)

private theorem trial {γ : ℝ → Space} {I : Set ℝ} {r : ℝ}
    (h : Branch p q 2 normal 0 γ I) (hr : r ∈ I) (hz : γ r ∈ portion) :
    RidgeDiffSlope.Motion (fun t => G reals source (abscissa γ t) (ordinate γ t))
      (fun t => DG reals source (abscissa γ t) (ordinate γ t))
      (fun t => DDG reals source (abscissa γ t) (ordinate γ t))
      (strength p q 2 γ) r ∧
      0 < DDG reals source (abscissa γ r) (ordinate γ r) := by
  obtain ⟨x, hx, y, hy, eq⟩ := square hz
  have hX : abscissa γ r ∈ RidgeDiffBounds.narrow := RidgeDiffBranch.coord_x eq ▸ hx
  have hY : ordinate γ r ∈ RidgeDiffBounds.narrow := RidgeDiffBranch.coord_y eq ▸ hy
  have hc : loc source = p := rfl
  have hq : strengths source = q := rfl
  have branch : Branch (loc source) (strengths source) 2 normal 0 γ I := by
    rw [hc, hq]
    exact h
  have m := RidgeDiffBranch.motion branch hr (first_pos (sub_x hX))
    (estimates (sub_x hX) (sub_y hY))
  rw [hc, hq] at m
  exact ⟨m, RidgeDiffBounds.ddg hX hY⟩

/-- All intervening peaks are in the two endpoint components. -/
theorem cover (z : Space) (hz : z ∈ portion) (peak : z ∈ peaks p q 2 normal 0 U) :
    z ∈ arc left ∨ z ∈ arc right := by
  obtain ⟨γ, I, h, eq⟩ := ridge_graph (q := q) (k := 2) (U := U)
    single.unit single.level side_open left
  change γ '' I = ridge at eq
  have inv (w) (hw : w ∈ ridge) : dist w (p 2) ∈ I ∧ γ (dist w (p 2)) = w := by
    rw [← eq] at hw
    obtain ⟨t, ht, rfl⟩ := hw
    rw [h.rad _ ht]
    exact ⟨ht, rfl⟩
  have hl := inv left (mem_connectedComponentIn (peaks_subset single.level left_peak.1))
  have hr := inv right member_right
  have sub : Icc lo hi ⊆ I := h.convex.ordConnected.out hl.1 hr.1
  have part (t) (ht : t ∈ Icc lo hi) : γ t ∈ portion := by
    refine ⟨eq ▸ (show γ t ∈ γ '' I from ⟨t, sub ht, rfl⟩), ?_⟩
    rwa [h.rad t (sub ht)]
  have tested (t) (ht : t ∈ Icc lo hi) := trial h (sub ht) (part _ ht)
  have above (t) (ht : t ∈ Icc lo hi) : γ t ∈ U :=
    (RidgeExampleBranch.regular (in_piece (part t ht))).1
  have pos (t) (ht : t ∈ Icc lo hi) : 0 < charge p q 2 (γ t) :=
    RidgeExampleBranch.charge_pos _ (in_piece (part t ht))
  have hs := RidgeQuasi.split h sub above pos (fun t ht => (tested _ ht).1)
    (fun t ht => (tested _ ht).2) ⟨_, hz.2, (inv z hz.1).2⟩ peak
  rw [show γ lo = left from hl.2, show γ hi = right from hr.2] at hs
  exact hs

theorem consecutive : Consecutive p q 2 normal 0 U left right :=
  ⟨left_peak.1, right_peak.1, ordered, member_right, same_ridge.1,
    fun z h t => cover z ⟨h, t⟩⟩

/-- Any whole maximum arc that reaches the tested portion is one of the two. -/
theorem no_other_arc {A : Set Space} (ha : A ∈ arcs (peaks p q 2 normal 0 U))
    (meet : (A ∩ portion).Nonempty) : A = arc left ∨ A = arc right := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨z, hz, hp⟩ := meet
  have pz := connectedComponentIn_subset _ _ hz
  rcases cover z hp pz with h | h
  · exact Or.inl ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq h).symm)
  exact Or.inr ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq h).symm)

/-- A closed portion of the ridge satisfies the one-near budget at all positive charges. -/
theorem budget {t : ℝ} (ht : 0 < t) :
    (portion ∩ maximaAt p q 2 normal 0 t U).encard ≤ 2 :=
  RidgeQuasi.depth_two single.unit single.level side_open ht cover

/-- The example realizes the full budget inside the tested portion. -/
theorem sharp : (portion ∩ maximaAt p q 2 normal 0 (q 2) U).encard = 2 := by
  have pos := single.pos 2 single.ki single.kl
  apply le_antisymm (budget pos)
  have sub : ({left, right} : Set Space) ⊆ portion ∩ maximaAt p q 2 normal 0 (q 2) U := by
    intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ⟨⟨mem_connectedComponentIn (peaks_subset single.level left_peak.1),
        left_mem_Icc.mpr ordered.le⟩, (mem_maximaAt pos).mpr left_peak⟩
    exact ⟨⟨member_right, right_mem_Icc.mpr ordered.le⟩, (mem_maximaAt pos).mpr right_peak⟩
  exact (encard_pair distinct).symm.trans_le (encard_mono sub)

/-- Even successive fresh arcs can have intersecting open charge intervals. -/
theorem no_successive_disjoint : ¬SuccessiveDisjoint := by
  intro h
  have dis := h single consecutive both_fresh.1 both_fresh.2
  exact dis.ne_of_mem (mem_of_mem_nhds common).1 (mem_of_mem_nhds common).2 rfl

/-- Independent check at the original strengths, with the whole open side
available. The two displayed peaks exhaust the specified part of the ridge. -/
theorem only_pair {z : Space} (hz : z ∈ portion) (hm : Maximum p q normal 0 z) :
    z = left ∨ z = right := by
  have inU := (RidgeExampleBranch.regular (in_piece hz)).1
  have atq : z ∈ maximaAt p q 2 normal 0 (q 2) U := ⟨inU, by simpa using hm⟩
  obtain ⟨peak, eq⟩ := (mem_maximaAt (single.pos 2 single.ki single.kl)).mp atq
  rcases cover z hz peak with l | r
  · exact Or.inl (charge_injective single.unit single.level side_open both_fresh.1.1 l
      (mem_connectedComponentIn left_peak.1) (eq.trans left_peak.2.symm))
  exact Or.inr (charge_injective single.unit single.level side_open both_fresh.2.1 r
    (mem_connectedComponentIn right_peak.1) (eq.trans right_peak.2.symm))

/-- A third maximum must lie on another component or outside the two radii.
Neither escape has been excluded. -/
theorem third_elsewhere {z : Space} (hm : Maximum p q normal 0 z)
    (hl : z ≠ left) (hr : z ≠ right) :
    z ∉ ridge ∨ dist z (p 2) < lo ∨ hi < dist z (p 2) := by
  by_contra! bad
  exact (only_pair ⟨bad.1,bad.2⟩ hm).elim hl hr

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeConsecutive
