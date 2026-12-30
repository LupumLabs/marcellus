import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteResidue

/-! # A continuous orientation detector on the moving component

Multiplying by all cubed distances keeps the physical determinant
sign everywhere offsite. The only zero on a disappearing pole is
an actual zero of the final rest field there.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteVoltage

open Electrostatics Set Filter Topology
open JointWeakDeleteSpine JointWeakDeleteClock JointWeakDeleteScaling JointWeakDeleteResidue
open JointWeakDeleteTips JointWeakDeleteMerge JointWeakDeletePairs JointWeakDeleteHull
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {i j k : Fin n} {x y : Space}

def scale (p : Fin n → Space) (x : Space) := ∏ k, dist x (p k)^3

def rest (p : Fin n → Space) (k : Fin n) (x : Space) :=
  ∏ l ∈ Finset.univ.erase k, dist x (p l)^3

def voltage (p : Fin n → Space) (q Q : Fin n → ℝ) (x : Space) :=
  if ∀ l, x ≠ p l then scale p x * moving p q Q x
  else ∑ l, if x = p l then rest p l x * residue p q Q l else 0

theorem pos (off : ∀ k, y ≠ p k) : 0 < scale p y :=
  Finset.prod_pos fun k _ => pow_pos (dist_pos.mpr (off k)) _

theorem first (h : Equilibrium p q y) (Q : Fin n → ℝ) :
    voltage p q Q y = scale p y * jac p q y := by
  rw [voltage,if_pos h.1,moving,start h]
  simp [load]

theorem last (hp : Function.Injective p) (q Q : Fin n → ℝ) (k : Fin n) :
    voltage p q Q (p k) = rest p k (p k) * residue p q Q k := by
  rw [voltage,if_neg (fun h => h k rfl)]
  simp [hp.eq_iff]

theorem ordinary (off : ∀ k, y ≠ p k) (nz : field p Q y - field p q y ≠ 0) :
    ContinuousAt (voltage p q Q) y := by
  have ct (q : Fin n → ℝ) : ContinuousAt (fderiv ℝ (field p q)) y :=
    (show ContDiffAt ℝ 1 (field p q) y from
      (analyticAt_field off q).contDiffAt).continuousAt_fderiv one_ne_zero
  have t := regular off nz
  have det : ContinuousAt (fun z => ((1 - clock p q Q z) • fderiv ℝ (field p q) z +
      clock p q Q z • fderiv ℝ (field p Q) z).det) y :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      (((continuousAt_const.sub t).smul (ct q)).add (t.smul (ct Q)))
  have s : Continuous (scale p) := by unfold scale; fun_prop
  refine (s.continuousAt.mul det).congr ?_
  filter_upwards [eventually_all.mpr (fun k => eventually_ne_nhds (off k))] with z hz
  simp only [voltage,if_pos hz,moving,jac,JointWeakDeleteScaling.derivative hz,Pi.mul_apply]

theorem disappearing (hp : Function.Injective p) (active : q k ≠ 0) (done : Q k = 0) :
    ContinuousAt (voltage p q Q) (p k) := by
  have ct : Continuous (rest p k) := by unfold rest; fun_prop
  have endval : Tendsto (voltage p q Q) (𝓝[≠] (p k)) (𝓝 (voltage p q Q (p k))) := by
    rw [last hp]
    refine (((ct.tendsto _).mono_left nhdsWithin_le_nhds).mul
      (scaled hp active done)).congr' ?_
    filter_upwards [near hp k] with z h
    rw [voltage,if_pos h.1,scale,← Finset.mul_prod_erase _ _ (Finset.mem_univ k),rest]
    ring
  intro S hS
  change ∀ᶠ z in 𝓝 (p k), voltage p q Q z ∈ S
  filter_upwards [eventually_nhdsWithin_iff.mp (endval hS)] with z hz
  by_cases eq : z = p k
  · rw [eq]; exact mem_of_mem_nhds hS
  exact hz eq

theorem continuous (hp : Function.Injective p) (active : ∀ k, q k ≠ 0)
    (dir : Directed q i j) (x : Space) :
    ContinuousOn (voltage p q (merge q i j)) (hull p q (merge q i j) x) := by
  intro y hy
  by_cases off : ∀ k, y ≠ p k
  · exact (ordinary off (live hp dir.ne (active i) off)).continuousWithinAt
  push Not at off
  obtain ⟨k,rfl⟩ := off
  exact (disappearing hp (active k) (lost hp active dir hy)).continuousWithinAt

theorem pole_zero (hp : Function.Injective p) (active : q k ≠ 0) :
    voltage p q Q (p k) = 0 ↔ field p Q (p k) = 0 := by
  have r : 0 < rest p k (p k) := Finset.prod_pos fun l h =>
    pow_pos (dist_pos.mpr (hp.ne (Finset.mem_erase.mp h).1.symm)) _
  simp [last hp,residue,r.ne',active]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteVoltage
