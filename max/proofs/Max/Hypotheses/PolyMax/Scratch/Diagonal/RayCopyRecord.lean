import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyHook
import Max.Hypotheses.PolyMax.SignSpread.GenericDense

/-! # A prepared strict record with one extra label

The new unbiased fiber has exactly one more equilibrium than the
old maximum and still admits the same dominant pair throughout a
common small-field component. The old starts retain the angular
obstruction through any fixed number of levels. This makes no claim
of maximizing at the new site count.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyRecord

open Electrostatics Challenge Record SignSpread Level LevelPeak Set Filter Topology
open RayCopyCover RayCopyArea
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
  {δ τ : ℝ}

structure Stock (m L : ℕ) (δ τ : ℝ) (j : Fin n)
    (a : Fin (n+1) → Space) (r : Fin (n+1) → ℝ) : Prop where
  data : Prepared.Data a r
  position : GeneralPosition a
  chamber : Chamber.AllGood (Height.parameters a r)
  net : (∑ i, r i) ≠ 0
  inventory : ∃ w : Fin (m+1) → Space, Exhaustive δ τ a r 0 j.succ w
  cover : Loaded m L a r directions

theorem dense (hn : 3 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (net : (∑ i, q i) ≠ 0) (old : Exact p q 0 z) (j : Fin n) (L : ℕ)
    (ang : 0 < δ) (low : 0 < τ) :
    ∀ᶠ t in atTop, ∃ᶠ a in 𝓝 (CancelSplit.add (p,q) j t), Stock m L δ τ j a.1 a.2 := by
  let u : Space := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hu : ‖u‖ = 1 := by simp [u]
  have all : {x | Equilibrium p q x} = range z := by
    exact Subset.antisymm (fun x h => old.all x h.1 h.2)
      (range_subset_iff.mpr fun i => (zero_iff.mp (old.reg i)).1)
  have count : {x | Equilibrium p q x}.ncard = m := by
    rw [all,ncard_range_of_injective old.inj,Nat.card_fin]
  have reg (x) (hx : Equilibrium p q x) : Nondegenerate p q x := by
    obtain ⟨i,rfl⟩ := old.all x hx.1 hx.2
    exact zero_iff.mp (old.reg i)
  filter_upwards [exact_connected hp hq (.inl net) reg j hu ang low,
    nearby hp hq old.toSample RayCopyArea.compact RayCopyArea.live j L] with t sep work
  have mass : (∑ i, split q j t i) ≠ 0 := (split_sum q j t).trans_ne net
  have near : Tendsto (fun s => (shift p j u s,split q j t))
      (𝓝[≠] 0) (𝓝 (CancelSplit.add (p,q) j t)) :=
    ((shift_tendsto p j u).prodMk_nhds tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  intro bad
  have against : ∀ᶠ a in 𝓝 (CancelSplit.add (p,q) j t),
      ¬Stock m L δ τ j a.1 a.2 ∧ Loaded m L a.1 a.2 directions := bad.and work
  obtain ⟨s,⟨ok,U,op,con,sub,stable⟩,keep⟩ :=
    (sep.and (near.eventually against.eventually_nhds)).exists
  have stock := eventually_exhaustive ok.sites ok.active mass ok.regular ok.finite
    (ok.count.trans (congrArg (· + 1) count)) ok.pair op con sub stable
  have ct : Continuous (fun a : Path.P (n+1) => ∑ i, a.2 i) := by fun_prop
  have live : ∀ᶠ a in 𝓝 (shift p j u s,split q j t), (∑ i, a.2 i) ≠ 0 :=
    ct.continuousAt.eventually_ne mass
  obtain ⟨a,⟨data,pos,ch⟩,inv,nz,no,yes⟩ := ((GenericDense.full (by omega : 4 ≤ n+1)
    (shift p j u s,split q j t)).and_eventually (stock.and (live.and keep))).exists
  exact no ⟨data,pos,ch,nz,inv,yes⟩

theorem record (hn : 3 ≤ n) (j : Fin n) (L : ℕ) (ang : 0 < δ) (low : 0 < τ) :
    ∃ (a : Fin (n+1) → Space) (r : Fin (n+1) → ℝ), Stock (maxCount n) L δ τ j a r := by
  obtain ⟨C,pass,gp,_,net,size⟩ := maxCount_certified 0 (by omega : 0 < n)
  obtain ⟨z,inj,roots⟩ := pass.roots
  have eq : range z = {x | Equilibrium (sites C) (charges C) x} := by
    have mem : range z ⊆ equilibria (charges C) (sites C) :=
      range_subset_iff.mpr fun j => mem_iff.mpr (roots j).1
    have all := (finite_range z).eq_of_subset_of_encard_le mem
      (by simpa [size] using inj.encard_range.ge)
    exact all.trans (Set.ext fun _ => mem_iff)
  have old := RayCopyHook.exact_of_all inj roots eq
  obtain ⟨_,near⟩ := (dense hn gp.injective gp.active net old j L ang low).exists
  obtain ⟨a,h⟩ := near.exists
  exact ⟨a.1,a.2,h⟩

theorem smaller {j : Fin n} {L : ℕ} {a : Fin (n+1) → Space} {r : Fin (n+1) → ℝ}
    (h : Stock (maxCount n) L δ τ j a r) {k : ℕ} (pos : 0 < k) (le : k ≤ n)
    {b : Fin k → Space} {s : Fin k → ℝ} (hb : Function.Injective b) (hs : ∀ i, s i ≠ 0) :
    (isolatedLocus b s).encard < (equilibria r a).encard := by
  obtain ⟨w,full⟩ := h.inventory
  rw [full.count]
  exact (isolated_le_maxCount hb hs).trans_lt
    (ENat.coe_lt_coe.mpr (Nat.lt_succ_of_le (maxCount_mono pos le)))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyRecord
