import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainCount

/-! # The unrestricted signed maximum increases by at least five

At three or more sites, first vary the sites and strengths within
the open locus with the maximal regular count. A prescribed equilibrium
can be made cyclic without moving it. Then add one signed charge to
replace this root by at least six. No coplanarity or prescribed sign
pattern is asserted.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainMaximum

open Electrostatics Challenge Filter Topology Set Limit
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {s : Space}

theorem prepared (hn : 3 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (mass : (∑ i, q i) ≠ 0) (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x)
    (root : Equilibrium p q s) :
    ∃ᶠ C in 𝓝 (p,q), Function.Injective C.1 ∧ (∀ i, C.2 i ≠ 0) ∧
      {x | Equilibrium C.1 C.2 x}.Finite ∧
      {x | Equilibrium C.1 C.2 x}.ncard = {x | Equilibrium p q x}.ncard ∧
      (∀ x, Equilibrium C.1 C.2 x → Nondegenerate C.1 C.2 x) ∧
      Equilibrium C.1 C.2 s ∧ GainPencil.test (linear C.1 C.2 s) ≠ 0 := by
  have sites : ∀ᶠ C in 𝓝 (p,q), Function.Injective C.1 :=
    eventually_injective_family (g := fun i (C : (Fin n → Space) × (Fin n → ℝ)) => C.1 i)
      (fun i => ((continuous_apply i).comp continuous_fst).continuousAt) hp
  have live : ∀ᶠ C in 𝓝 (p,q), ∀ i, C.2 i ≠ 0 :=
    eventually_all.mpr fun i =>
      ((continuous_apply i).comp continuous_snd).continuousAt.eventually_ne (hq i)
  have stable := joint_stability hp hq mass reg isOpen_univ (subset_univ _)
  refine ((GainCyclic.dense hn hq root).and_eventually
    (sites.and (live.and stable))).mono ?_
  rintro C ⟨good,inj,active,fin,size,_,ok⟩
  exact ⟨inj,active,fin,size,ok,good⟩

theorem positive (hn : 3 ≤ n) : 0 < maxCount n :=
  (Nat.zero_le (maxCount 1)).trans_lt
    ((maxCount_lt_succ (by decide : 0 < 1)).trans_le (maxCount_mono (by decide) (by omega)))

theorem five (hn : 3 ≤ n) : maxCount n + 5 ≤ maxCount (n+1) := by
  obtain ⟨C,_,pos,_,mass,size⟩ := maxCount_certified 0 (by omega : 0 < n)
  let p := sites C
  let q := charges C
  have reg (x) (hx : Equilibrium p q x) : Nondegenerate p q x :=
    mem_nondegenerate_iff.mp ⟨mem_iff.mpr hx,pos.regular x (mem_iff.mpr hx)⟩
  have eq : equilibria q p = {x | Equilibrium p q x} := Set.ext fun _ => mem_iff
  have total : {x | Equilibrium p q x}.ncard = maxCount n := by
    rw [← eq]
    exact ENat.coe_inj.mp ((finite_of_encard_eq_coe size).cast_ncard_eq.trans size)
  obtain ⟨s,hs⟩ := nonempty_of_ncard_ne_zero (total.trans_ne (positive hn).ne')
  obtain ⟨A,inj,live,fin,count,good,mem,nz⟩ :=
    (prepared hn pos.injective pos.active mass reg hs).exists
  have h := GainCount.bound inj live fin (fun x hx => good x hx) mem nz
  rw [← fin.cast_ncard_eq,count,total] at h
  exact_mod_cast h

theorem block {m : ℕ} (hm : 3 ≤ m) (le : m ≤ n) :
    maxCount m + 5*(n-m) ≤ maxCount n := by
  induction n, le using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have := five (hm.trans h)
    omega

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainMaximum
