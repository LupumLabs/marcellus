import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftWeakApply

/-! # Every fitted pivot can be arbitrarily weak throughout a strict record

Fix any positive tolerance at the new label count. A prepared array
has exactly one more equilibrium than the maximum on one fewer sites.
All are nondegenerate. Every unshifted and shifted record, including
the rational anchor, is strictly below the tolerance times gap times
unsigned slope. Even the separating shifts give genuinely positive
but arbitrarily weak pivots.

The lower bound fails for these ordinary records, with no assertion
of maximality at the new label count or of failure against the best
signed transport cost. The latter cost is itself small here.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftWeak

open Electrostatics Challenge Record SignSpread RayCopyRecord RayShiftWeakApply
open RayShiftWeakRows Level LevelPeak Set Filter Topology Resolution.SplitScale
open Conditioned (slope)
set_option autoImplicit false
noncomputable section

variable {n m L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
  {j : Fin n} {ε δ τ : ℝ} {a : Fin (n+1) → Space} {r : Fin (n+1) → ℝ}

structure Weak (m L : ℕ) (δ τ ε : ℝ) (j : Fin n)
    (a : Fin (n+1) → Space) (r : Fin (n+1) → ℝ) : Prop extends Stock m L δ τ j a r where
  weak : ∀ x, Equilibrium a r x → Tiny a r x (ε * (gap a x * slope a r x))

theorem dense (hn : 3 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (net : (∑ i, q i) ≠ 0) (old : Exact p q 0 z) (j : Fin n) (L : ℕ)
    (cut : Enough (n+1) δ ε) (low : 0 < τ) :
    ∀ᶠ t in atTop, ∃ᶠ a in 𝓝 (CancelSplit.add (p,q) j t),
      Weak m L δ τ ε j a.1 a.2 := by
  filter_upwards [RayCopyRecord.dense hn hp hq net old j L cut.1 low,
    RayShiftWeakBalance.eventual cut.1 p q j] with t hit small
  refine (hit.and_eventually small).mono fun a h => ?_
  obtain ⟨_,inventory⟩ := h.1.inventory
  exact ⟨h.1,whole cut inventory h.2.1 h.2.2⟩

theorem record (hn : 3 ≤ n) (j : Fin n) (L : ℕ) (he : 0 < ε) (low : 0 < τ) :
    ∃ δ > (0:ℝ), ∃ (a : Fin (n+1) → Space) (r : Fin (n+1) → ℝ),
      Weak (maxCount n) L δ τ ε j a r := by
  obtain ⟨δ,cut⟩ := choice (n+1) he
  obtain ⟨C,pass,gp,_,net,size⟩ := maxCount_certified 0 (by omega : 0 < n)
  obtain ⟨z,inj,roots⟩ := pass.roots
  have eq : range z = {x | Equilibrium (sites C) (charges C) x} := by
    have mem : range z ⊆ equilibria (charges C) (sites C) :=
      range_subset_iff.mpr fun k => mem_iff.mpr (roots k).1
    have all := (finite_range z).eq_of_subset_of_encard_le mem
      (by simpa [size] using inj.encard_range.ge)
    exact all.trans (Set.ext fun _ => mem_iff)
  have old := RayCopyHook.exact_of_all inj roots eq
  obtain ⟨_,near⟩ := (dense hn gp.injective gp.active net old j L cut low).exists
  obtain ⟨a,h⟩ := near.exists
  exact ⟨δ,cut.1,a.1,a.2,h⟩

theorem count (h : Weak m L δ τ ε j a r) :
    (equilibria r a).encard = ↑(m+1) ∧
      ∀ x ∈ equilibria r a, Nondegenerate a r x ∧
        (∀ k : RaySeriesFrame.Key (n+1), RayRationalFrame.Fits a k.1 x →
          |RaySeriesFrame.pivot a r k x| < ε * (gap a x * slope a r x)) ∧
        (∀ k : RayShiftPivot.Key (n+1), RayRationalFrame.Fits a k.1 x →
          |RayShiftPivot.pivot a r k x| < ε * (gap a x * slope a r x)) ∧
        (∀ f, RayRationalFrame.Fits a f x → ∃ k, RayShiftPivot.Ready a r k x ∧
          k.1 = f ∧ RayShiftChoice.Chosen a f x (RayShiftPivot.shift k) ∧
          0 < RayShiftPivot.pivot a r k x ∧
          RayShiftPivot.pivot a r k x < ε * (gap a x * slope a r x)) := by
  obtain ⟨_,full⟩ := h.inventory
  refine ⟨full.count,?_⟩
  rw [full.equilibria_eq]
  rintro _ ⟨i,rfl⟩
  have t := h.weak _ (full.roots i).1
  exact ⟨full.roots i,unshifted t,shifted t,fun _ => live h.data.inj h.data.active t⟩

theorem strict (h : Weak (maxCount n) L δ τ ε j a r) {k : ℕ} (pos : 0 < k) (le : k ≤ n)
    {b : Fin k → Space} {s : Fin k → ℝ} (hb : Function.Injective b) (hs : ∀ i, s i ≠ 0) :
    (isolatedLocus b s).encard < (equilibria r a).encard :=
  smaller h.toStock pos le hb hs

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftWeak
