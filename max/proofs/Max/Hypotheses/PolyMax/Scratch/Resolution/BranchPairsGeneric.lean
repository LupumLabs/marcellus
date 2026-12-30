import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsOpen
import Max.Hypotheses.PolyMax.SignSpread.GenericDense

/-! # Simultaneous regularity at the sharp local count

For m≥1 and n=2m+2 labels, a fixed balanced circular array
admits nearby arrays in full general position with all signings
regular and exactly n−1 physical equilibria in a fixed ball. The
entire collection lies within a radius (2m+1)h and has separation
greater than (2−2ε)h. This is a local collision count in space.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsGeneric

open Electrostatics BranchArcSystem BranchPairsMoments BranchPairsData BranchPairsDirections
open BranchCircleInverse BranchCircleCone BranchPairsCount BranchPairsOpen
open Challenge Chamber Height Set Metric Filter Topology

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {u : Idx m → Space} {R h ε : ℝ}

def Generic (a : Data (N m)) :=
  SignSpread.Prepared.Data a.1 a.2 ∧ GeneralPosition a.1 ∧ AllGood (parameters a.1 a.2) ∧
    ∀ i, 0 < q 0 0 i * a.2 i

def localRoots (a : Data (N m)) (r : ℝ) := {z | dist 0 z ≤ r ∧ z ∈ isolatedLocus a.1 a.2}

structure Packet (a : Data (N m)) (R h ε : ℝ) : Prop where
  regular : Generic a
  exact_count : (roots a 0 R).encard = ↑(2*m+1)
  isolated : localRoots a R = roots a 0 R
  locations : Exact a R h ε
  confined : roots a 0 (h*(2*(m:ℝ)+1)) = roots a 0 R
  separation : ∀ x ∈ roots a 0 R, ∀ y ∈ roots a 0 R, x ≠ y → (2-2*ε)*h < dist x y

theorem packet {a : Data (N m)} (hp : 0 < h) (small : ε < 1) (fit : h*(2*(m:ℝ)+1) < R)
    (reg : Generic a) (hit : Exact a R h ε) : Packet a R h ε := by
  refine ⟨reg,card hit,Subset.antisymm (fun _ h => ⟨h.1,h.2.1⟩) ?_,hit,
    shrink hit hp small fit,fun _ hx _ hy => apart hit hp hx hy⟩
  intro x hx
  have r := reg.1.initial _ hx.2
  exact ⟨hx.1,hx.2,r.isolated.mono fun _ h u => h u.2⟩

theorem signs (u : Idx m → Space) :
    ∀ᶠ a in 𝓝 (base u), ∀ i, 0 < q 0 0 i * a.2 i := by
  refine eventually_all.mpr fun i => ?_
  have c : Continuous (fun a : Data (N m) => q 0 0 i * a.2 i) := by fun_prop
  exact c.continuousAt.eventually (lt_mem_nhds (mul_self_pos.mpr (live i)))

theorem frequent (mp : 0 < m) (good : Good u) :
    ∃ R > 0, ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 →
        ∃ᶠ a in 𝓝 (data u w), Packet a R w.2 ε := by
  obtain ⟨R,rp,localH⟩ := common mp good
  refine ⟨R,rp,fun ε ep small => ?_⟩
  have hn : 4 ≤ N m := by unfold N; omega
  filter_upwards [localH ε ep small,(close u).eventually (signs u).eventually_nhds]
    with w main near tp hp
  obtain ⟨fit,window⟩ := main tp hp
  refine ((SignSpread.GenericDense.full hn (data u w)).and_eventually (near.and window)).mono ?_
  rintro a ⟨⟨prep,gp,all⟩,same,hit⟩
  exact packet hp small fit ⟨prep,gp,all,same⟩ hit

theorem family (m : ℕ) (mp : 0 < m) :
    ∃ u : Idx m → Space,
      BranchCircleSites.Ring (p u 0) 0 Z 1 ∧ Function.Injective (p u 0) ∧
      (∀ i : Fin (N m), q 0 0 i ≠ 0) ∧
      (∑ i, Electrostatics.weight (p u 0) (q 0 0) 0 i = 0) ∧
      (∀ z : ℝ, Equilibrium (p u 0) (q 0 0) (z • Z)) ∧
      (∃ L, Nonempty (BranchPairsChart.Model u L)) ∧
      ∃ R > 0, ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 →
          ∃ᶠ a in 𝓝 (data u w), Packet a R w.2 ε := by
  obtain ⟨u,good⟩ := BranchPairsDirections.choose m
  exact ⟨u,circle good,distinct good,live,BranchPairsFrame.balanced mp good,
    BranchPairsFrame.reference mp good,BranchPairsFrame.chart mp good,frequent mp good⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsGeneric
