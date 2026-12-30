import Max.Hypotheses.PolyMax.ComplexDegree.Forest.Mass

/-! # One comparison product for every oriented forest -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Forest

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Moments

open Lift Sheet

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {s : Finset (Fin n)} {b : Fin n → Fin n}

/-- Index all ordered pairs. On the diagonal repeat a neighboring pair
so every factor is a legitimate angular test when n ≥ 2. -/
private def src (k : Fin (n*n)) : Fin n := (finProdFinEquiv.symm k).1

private def dst (k : Fin (n*n)) : Fin n :=
  let j : Fin n := (finProdFinEquiv.symm k).2
  if src k = j then finRotate n j else j

private theorem distinct (two : 2 ≤ n) (k : Fin (n*n)) : src k ≠ dst k := by
  unfold dst
  dsimp only
  split
  · rename_i eq
    rw [eq]
    exact PathTest.edge_ne two (Equiv.refl _) _
  assumption

/-- Only evaluated at real lifts. The product contains cycles and does
not have the forest trace formula. -/
def allPairs (p : Fin n → Space) (y : Space) (z : Point n) :=
  (detector p src dst univ (fun _ => y) z).re

theorem allPairs_le (forest : Acyclic id b s) {z : Point n}
    (hz : z ∈ Angular.realLifts p q) (y : Space) :
    allPairs p y z ≤ (detector p id b s (fun _ => y) z).re := by
  obtain ⟨rt,real⟩ := Angular.mem_realLifts.mp hz
  obtain ⟨u,x,rfl⟩ := lift_of_real rt.root real
  rw [allPairs,signed_value,signed_value,Complex.ofReal_re,Complex.ofReal_re]
  let f (i) := finProdFinEquiv (i,b i)
  have inj : Function.Injective f := fun _ _ eq =>
    congrArg Prod.fst (finProdFinEquiv.injective eq)
  let w := weight p src dst x (fun _ => y) u
  have small : (∏ k, w k) ≤ ∏ k ∈ s.image f, w k :=
    prod_le_prod_of_subset_of_le_one (subset_univ _)
      (fun k _ => (weight_bounds ..).1) (fun k _ _ => (weight_bounds ..).2)
  rw [prod_image inj.injOn] at small
  refine small.trans_eq (prod_congr rfl fun i hi => ?_)
  have hs : src (f i) = i := by simp [src,f]
  have hd : dst (f i) = b i := by simp [dst,f,src,forest.ne hi]
  simp only [w,weight,ask,test,hs,hd,id_eq]

theorem center_all {m : ℕ} {x : Fin m → Space} (two : 2 ≤ n) (hp : Function.Injective p)
    (off : ∀ j i, x j ≠ p i) (pos : 0 < m) :
    ∃ j, (m:ℝ) ≤ Angular.regions (n*n) * ∑ k, allPairs p (x j) (physical p (x k)) := by
  by_contra! small
  haveI : Nonempty (Fin m) := ⟨⟨0,pos⟩⟩
  have le := Angular.capture_edges (a := p ∘ src) (b := p ∘ dst)
    (fun i => hp.ne (distinct two i)) (fun j _ => off j _) (fun j _ => off j _) univ
  rw [mul_sum] at le
  have lt := sum_lt_sum_of_nonempty univ_nonempty fun j _ => small j
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sq (m:ℝ)] at lt
  refine lt.not_ge ?_
  simpa only [allPairs,physical_value,Complex.ofReal_re,test,Function.comp_apply] using le

/-- One physical center works simultaneously for all rooted forests,
including forests selected after inspecting that center. -/
theorem simultaneous (two : 2 ≤ n) (hp : Function.Injective p)
    (full : Full p (fun i => (q i : ℂ))) (pos : 0 < (positiveFiber p q).ncard) :
    ∃ y, Electrostatics.Equilibrium p q y ∧ ∀ (b : Fin n → Fin n) (s : Finset (Fin n)),
      Acyclic id b s → ((positiveFiber p q).ncard : ℝ) ≤
        Angular.regions (n*n) * realMass p q b s (fun _ => y) := by
  obtain ⟨y,eq,le⟩ := Angular.witness_of_capture full (allPairs p) (Angular.regions (n*n))
    (fun _ _ _ hz => nonneg _ _ _ _ hz) (fun off => center_all two hp off) pos
  refine ⟨y,eq,fun _ _ forest => le.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  exact sum_le_sum fun _ hz => allPairs_le forest hz y

end
end Max.Hypotheses.PolyMax.ComplexDegree.Forest
