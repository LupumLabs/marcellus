import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinCurve

/-! # Four distinct positive radial tests suffice

Rolle's theorem gives a distinct stationary point strictly between
each two adjacent level hits. Cubing their radii embeds these points
in the three remaining slots of the quartic. Exhausting the slots
also rules out stationarity at any of the hits.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinLimit

open Finset BranchPairsRayTwinCurve

set_option autoImplicit false
noncomputable section


variable {h : ℝ} {S : Finset ℝ}

theorem between (hp : 0 < h) (hs : h < 1)
    (ok : ∀ x ∈ S, level h x) :
    ∃ K : Finset ℝ, K.card ≤ 3 ∧ (S.card ≤ (K \ S.image (· ^ 3)).card + 1) ∧
      ∀ x ∈ S, deriv (score h) x = 0 → x^3 ∈ K := by
  obtain ⟨w,wn,mem⟩ := negative hp hs
  let K := (poly h).roots.toFinset.erase w
  have mono : StrictMono (fun x : ℝ => x^3) := (show Odd 3 by decide).strictMono_pow
  have enter (x) (xp : 0 < x) (der : deriv (score h) x = 0) : x^3 ∈ K :=
    mem_erase.mpr ⟨ne_of_gt (wn.trans (pow_pos xp _)),(stationary hp xp).mp der⟩
  refine ⟨K,?_,?_,fun x hx => enter x (ok x hx).1⟩
  · have cap := (poly h).roots.toFinset_card_le.trans
      ((poly h).card_roots'.trans (four h))
    unfold K
    rw [card_erase_of_mem mem]
    omega
  rw [← card_image_of_injective S mono.injective]
  apply card_le_sdiff_of_interleaved
  intro x hx y hy lt _
  obtain ⟨x,hxx,rfl⟩ := mem_image.mp hx
  obtain ⟨y,hyy,rfl⟩ := mem_image.mp hy
  obtain ⟨xp,xv⟩ := ok x hxx
  obtain ⟨_,yv⟩ := ok y hyy
  have xy := mono.lt_iff_lt.mp lt
  have ct : ContinuousOn (score h) (Set.Icc x y) := by
    intro u hu
    exact (slope hp (xp.trans_le hu.1)).continuousAt.continuousWithinAt
  obtain ⟨u,hu,der⟩ := exists_deriv_eq_zero xy ct (xv.trans yv.symm)
  exact ⟨u^3,enter u (xp.trans hu.1) der,mono hu.1,mono hu.2⟩

theorem strict (hp : 0 < h) (hs : h < 1) (ok : ∀ x ∈ S, level h x) :
    S.card ≤ 4 ∧ (4 ≤ S.card → ∀ x ∈ S, deriv (score h) x ≠ 0) := by
  obtain ⟨K,cap,pay,inc⟩ := between hp hs ok
  have b : (K \ S.image (· ^ 3)).card ≤ K.card := card_le_card sdiff_subset
  refine ⟨by omega,fun full x hx zero => ?_⟩
  have eq : K \ S.image (· ^ 3) = K :=
    eq_of_subset_of_card_le sdiff_subset (by omega)
  have e := inc x hx zero
  exact (mem_sdiff.mp (eq.symm ▸ e : x^3 ∈ K \ S.image (· ^ 3))).2
    (mem_image_of_mem _ hx)

theorem complete (hp : 0 < h) (hs : h < 1) (ok : ∀ x ∈ S, level h x)
    (full : S.card = 4) (r : ℝ) :
    (level h r ↔ r ∈ S) ∧ (level h r → deriv (score h) r ≠ 0) := by
  have all : level h r → r ∈ S := by
    intro hr
    by_contra ne
    have pass : ∀ x ∈ insert r S, level h x := by
      intro x hx
      rcases mem_insert.mp hx with rfl|j
      · exact hr
      exact ok _ j
    have bound := (strict hp hs pass).1
    rw [card_insert_of_notMem ne,full] at bound
    omega
  exact ⟨⟨all,ok r⟩,fun hr => (strict hp hs ok).2 full.ge r (all hr)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinLimit
