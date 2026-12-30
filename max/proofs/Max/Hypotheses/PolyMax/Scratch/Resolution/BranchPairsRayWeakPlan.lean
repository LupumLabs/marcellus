import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakLocal

/-! # One transport plan for all shifted charts

Collapse each antipodal class to its zeroth label. The residual
array consists of the two net charges. Each original charge moves
outwards from its own representative. Both total residual slope
and inverse-fourth-power movement cost vanish at the common limit.
The price includes the full field norm, even away from equilibria.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakPlan

open Electrostatics BranchPairsMoments BranchPairsData BranchCircleInverse
open BranchPairsRayWeak BranchPairsRayWeakLocal Filter Topology Finset
open PolyMax.Resolution.SplitScale (gap)

set_option autoImplicit false
noncomputable section

variable {m : ℕ}

/-- The source of the shipment ending at label j. -/
def anchor (j : Fin (N m)) :=
  label (m := m) 0 (finProdFinEquiv.symm j : Idx m × Fin 2).2

def net (Q : Fin (N m) → ℝ) (i : Fin (N m)) :=
  ∑ j, if i = anchor j then Q j else 0

theorem restore (Q : Fin (N m) → ℝ) (i : Fin (N m)) :
    net Q i + ∑ j, ((if i = j then Q j else 0) - if i = anchor j then Q j else 0) =
      Q i := by
  rw [sum_sub_distrib,← net]
  simp

theorem at_label (i : Idx m) (k : Fin 2) : anchor (label i k) = label (m := m) 0 k := by
  simp [anchor,label]

theorem same (j : Fin (N m)) : (limit m).1.1 j = (limit m).1.1 (anchor j) := by
  change p (pole m) 0 j = p (pole m) 0 (anchor j)
  obtain ⟨i,k,rfl⟩ := labels j
  rw [at_label]
  fin_cases k <;> simp [fst,snd,pole,initial]

theorem zero (mp : 0 < m) : net (limit m).1.2 = 0 := by
  funext i
  change net (q 0 0) i = 0
  rw [net,BranchPairsData.sum]
  have sub (k : Fin 2) :
      (∑ j : Idx m, if i = label (m := m) 0 k then q 0 0 (label j k) else 0) = 0 := by
    by_cases h : i = label (m := m) 0 k <;> simp [h,charge,initial,BranchPairsSource.total mp]
  simp only [at_label,sum_add_distrib,sub,add_zero]

theorem field_zero (mp : 0 < m) : field (limit m).1.1 (limit m).1.2 (limit m).2 = 0 := by
  let z := limit m
  let v := fun i => (dist z.2 (z.1.1 i)^3)⁻¹ • (z.2-z.1.1 i)
  have e : (∑ j, z.1.2 j • v j) = ∑ i, net z.1.2 i • v i := by
    simp only [net,sum_smul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    have eq : v i = v (anchor i) := by unfold v z; rw [same i]
    simp [ite_smul,eq]
  have eq : field z.1.1 z.1.2 z.2 = ∑ j, z.1.2 j • v j := by
    simp [field,Electrostatics.weight,v,smul_smul,div_eq_mul_inv]
  rw [eq,e,show net z.1.2 = 0 from zero mp]
  simp

def edges (z : Joint (N m)) :=
  ∑ j, |z.1.2 j| * dist (z.1.1 j) (z.1.1 (anchor j)) /
    min (dist z.2 (z.1.1 j)) (dist z.2 (z.1.1 (anchor j))) ^ 4

def cost (z : Joint (N m)) :=
  ‖field z.1.1 z.1.2 z.2‖ +
    gap z.1.1 z.2 * (225 * Conditioned.slope z.1.1 (net z.1.2) z.2 + 907875 * edges z)

def Cheap (d : ℕ) (z : Joint (N m)) := ∀ j, 2^d * cost z < price z j

theorem vanish (mp : 0 < m) : cost (limit m) = 0 := by
  have a : edges (limit m) = 0 := by
    apply sum_eq_zero
    intro j _
    rw [same j,dist_self,mul_zero,zero_div]
  simp [cost,field_zero mp,zero mp,Conditioned.slope,a]

theorem continuous (m : ℕ) : ContinuousAt cost (limit m) := by
  have far (i : Fin (N m)) : dist (limit m).2 ((limit m).1.1 i) ≠ 0 :=
    ne_of_eq_of_ne (BranchPairsRayWeak.radius i) one_ne_zero
  have e : ContinuousAt edges (limit m) := by
    unfold edges
    have hp (j) : 0 < dist (limit m).2 ((limit m).1.1 j) := by
      rw [BranchPairsRayWeak.radius]; exact zero_lt_one
    fun_prop (disch := exact pow_ne_zero _ (lt_min (hp _) (hp _)).ne')
  have g := gap_cont m
  have r : ContinuousAt (fun z : Joint (N m) =>
      Conditioned.slope z.1.1 (net z.1.2) z.2) (limit m) := by
    unfold Conditioned.slope net
    simp_rw [← sum_filter]
    fun_prop (disch := exact pow_ne_zero _ (far _))
  have f : ContinuousAt (fun z : Joint (N m) => field z.1.1 z.1.2 z.2) (limit m) := by
    unfold field Electrostatics.weight
    fun_prop (disch := exact pow_ne_zero _ (far _))
  exact f.norm.add (g.continuousAt.mul ((continuousAt_const.mul r).add
    (continuousAt_const.mul e)))

theorem cheap (mp : 0 < m) (d : ℕ) : ∀ᶠ z in 𝓝 (limit m), Cheap d z := by
  unfold Cheap
  refine eventually_all.mpr fun j => ?_
  apply (continuousAt_const.mul (continuous m)).eventually_lt (price_cont j)
  simpa only [Pi.mul_apply,vanish mp,mul_zero] using price_pos j

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakPlan
