import Max.Hypotheses.PolyMax.Sheet.Selective.Stability
import Max.Hypotheses.PolyMax.Sheet.Selective.Transport

/-! # Two reciprocal clusters on a selected sheet -/

namespace Max.Hypotheses.PolyMax.Sheet

open Electrostatics Realization Inversion Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {D N : ℕ} {p : Fin N → Space} {w : Fin N → ℝ} {b : ℝ}

namespace Selective

/-- The strengths on the fixed support can be taken arbitrarily close to
the cancelling background, even after rational approximation and simultaneous
regularization of all signings. -/
theorem Cancels.frequently_clusters [NeZero N] (cancel : Cancels p w D)
    (sites : RationalSites p) (cover : Covered p D) {r : ℝ} (pos : 0 < r) :
    ∃ᶠ q in 𝓝 w, (∀ s : Signs N, RegularWeights p (charges q s)) ∧
      Cluster p q D {x | 0 < ‖x‖ ∧ ‖x‖ < r} ∧ Cluster p q D {x | r⁻¹ < ‖x‖} := by
  rw [frequently_nhds_iff]
  intro W hw hW
  have small : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ a < r :=
    Eventually.and self_mem_nhdsWithin ((eventually_lt_nhds pos).filter_mono nhdsWithin_le_nhds)
  obtain ⟨a,⟨ha,lt⟩,both⟩ := (small.and (cancel.pair_near sites cover hW hw)).exists
  let U := {x : Space | 0 < ‖x‖ ∧ ‖x‖ < r}
  let V := {x : Space | r⁻¹ < ‖x‖}
  have hu : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hv : IsOpen V := isOpen_lt continuous_const continuous_norm
  have first : a • e ∈ U := by
    change 0 < ‖a • e‖ ∧ ‖a • e‖ < r
    rw [norm_axis ha]
    exact ⟨ha,lt⟩
  have second : a⁻¹ • e ∈ V := by
    change r⁻¹ < ‖a⁻¹ • e‖
    rw [norm_axis (inv_pos.mpr ha)]
    exact (inv_lt_inv₀ pos ha).mpr lt
  obtain ⟨q,inW,left,right⟩ := both U V (hu.mem_nhds first) (hv.mem_nhds second)
  have cont : ContinuousAt (fun q => (p,q)) q := continuousAt_const.prodMk continuousAt_id
  have near : ∀ᶠ q' in 𝓝 q, q' ∈ W := hW.mem_nhds inW
  obtain ⟨q',reg,mem,pair⟩ := ((frequently_regular sites q).and_eventually
    (near.and (cont.eventually ((left.persistent hu).and (right.persistent hv))))).exists
  exact ⟨q',mem,reg,pair⟩

end Selective

open Selective in
/-- A fixed rational support in any prescribed cap. At arbitrarily small
reciprocal scales, the base signing has two cubic clusters. Every signing
other than that one and its global reversal stays in a common annulus
independent of the chosen scale. All signings have rational nonzero
strengths, nonzero total charge, and only finitely many roots, all regular. -/
theorem selective_example (hd : 3 ≤ D) (size : 4*D+2 ≤ N) (cap : b < 1) :
    ∃ p : Fin N → Space, RationalSites p ∧ (∀ i, b < p i 1) ∧
      (∀ i, p i 0 = 0 ∨ p i 2 = 0) ∧ ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ r : ℝ, 0 < r → ∃ q : Fin N → ℝ, RegularWeights p q ∧
        (∀ s : Signs N, RegularWeights p (charges q s)) ∧
        Cluster p q D {x | 0 < ‖x‖ ∧ ‖x‖ < min r ε} ∧
        Cluster p q D {x | (min r ε)⁻¹ < ‖x‖} ∧
        ∀ s : Signs N, Mixed s → ∀ x, Equilibrium p (charges q s) x →
          ε ≤ ‖x‖ ∧ ‖x‖ ≤ ε⁻¹ := by
  letI : NeZero N := ⟨by omega⟩
  obtain ⟨p,w,sites,high,planes,_,cover,cancel,sel⟩ := support (by omega : 1 ≤ D) size cap
  obtain ⟨ρ,R,hρ,hR,annulus⟩ := sel.annulus sites.unit
  have posR := zero_lt_one.trans hR
  let ε := min ρ R⁻¹
  have he : 0 < ε := lt_min hρ (inv_pos.mpr posR)
  have le : R ≤ ε⁻¹ := (le_inv_comm₀ posR he).mpr (min_le_right _ _)
  have lt : ε < 1 := lt_of_le_of_lt (min_le_right _ _) ((inv_lt_one₀ posR).mpr hR)
  refine ⟨p,sites,high,planes,ε,he,lt,fun r hr => ?_⟩
  obtain ⟨q,⟨reg,left,right⟩,far⟩ :=
    ((cancel.frequently_clusters sites cover (lt_min hr he)).and_eventually annulus).exists
  refine ⟨q,?_,reg,left,right,fun s hs x hx => ?_⟩
  · have eq : charges q (fun _ => true) = q := by ext; simp [charges,polarity]
    exact eq ▸ reg (fun _ => true)
  obtain ⟨lower,upper⟩ := far s hs x hx
  exact ⟨(min_le_left _ _).trans lower,upper.trans le⟩

end
end Max.Hypotheses.PolyMax.Sheet
