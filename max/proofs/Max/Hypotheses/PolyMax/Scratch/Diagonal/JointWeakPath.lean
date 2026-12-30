import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakLimit

/-! # Relative and absolute certificates along the same regular component

At every regular position each fitted cone has a strict certificate.
At every finite limit at least one cone still supplies the same
non-strict certificate. No accessibility assumption at a second
root and no injectivity of the limiting position map is used.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakPath

open Electrostatics Level RayTrace RayTube RayChart RayAngle JointWeak JointWeakFloor
open JointWeakEntry JointWeakLimit RayRationalFrame RayShiftPivot RaySurface
open Set Filter Topology
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x y c : Space} {u : unitInterval} {a : Plane} {τ : ℝ}

theorem values (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (lim : (u,y) ∈ closure (route p q x c)) :
    (∀ i, y ≠ p i) ∧ field p q y = (u:ℝ) • c := by
  have ne : (route p q x c).Nonempty := closure_nonempty_iff.mp ⟨_,lim⟩
  have root := connectedComponentIn_nonempty_iff.mp ne
  rw [route,connectedComponentIn_eq_image root] at lim
  let z : locus p q (path c) := ⟨(0,x),root⟩
  exact ⟨RayEnd.away (a := z) hp hq (time_cont c) lim,
    RayEnd.value (a := z) hp hq (time_cont c) lim⟩

theorem cap (cp : 0 < c 0) (sq : angle c ∈ RayBudget.square)
    (eq : field p q y = (u:ℝ) • c) (j : Fin 3) : |field p q y j| ≤ field p q y 0 := by
  have h : |dir (angle c) j| ≤ 1 := by
    fin_cases j
    · exact abs_one.le
    · exact (abs_of_pos sq.1.1).trans_le sq.1.2.le
    exact (abs_of_pos sq.2.1).trans_le sq.2.2.le
  have k : |c j| ≤ c 0 := by
    conv_lhs => rw [recover cp.ne',PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos cp]
    exact mul_le_of_le_one_right cp.le h
  rw [eq,PiLp.smul_apply,PiLp.smul_apply,smul_eq_mul,smul_eq_mul,abs_mul,
    abs_of_nonneg u.property.1]
  exact mul_le_mul_of_nonneg_left k u.property.1

theorem strict (act : ∃ i, q i ≠ 0) (tp : 0 < τ)
    (sq : a ∈ RayBudget.square) (ok : a ∉ exposed p q τ d x)
    (cp : 0 < c 0) (dir : angle c = a) (reg : (u,y) ∈ route p q x c)
    {f : Chart n} (cone : Fits p f y) :
    ∃ k, Ready p q k y ∧ k.1 = f ∧ threshold p q τ d f y < pivot p q k y := by
  have nn : 0 ≤ field p q y 0 := by
    rw [FlowLift.signed reg,PiLp.smul_apply,smul_eq_mul]
    exact mul_nonneg u.property.1 cp.le
  exact strong (JointWeakEntry.all sq ok cp dir reg) cone (pos act tp cone nn d).le

theorem endpt [NeZero n] (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (tp : 0 < τ)
    (sq : a ∈ RayBudget.square) (ok : a ∉ exposed p q τ d x)
    (cp : 0 < c 0) (dir : angle c = a) (lim : (u,y) ∈ closure (route p q x c)) :
    (∀ i, y ≠ p i) ∧ (∀ j, |field p q y j| ≤ field p q y 0) ∧ ∃ k, Usable p q τ d k y := by
  obtain ⟨off,eq⟩ := values hp hq lim
  have hi := cap cp (show angle c ∈ RayBudget.square from dir ▸ sq) eq
  have act : ∃ i, q i ≠ 0 := ⟨0,hq 0⟩
  have hit : y ∈ closure (Prod.snd '' route p q x c) :=
    (image_closure_subset_closure_image continuous_snd) ⟨_,lim,rfl⟩
  refine ⟨off,hi,limit act tp off ((abs_nonneg _).trans (hi 0)) hit ?_⟩
  rintro z ⟨⟨v,w⟩,hw,rfl⟩
  obtain ⟨f,fit⟩ := RayRationalFrame.select (FlowCrossing.regular hw).off
  obtain ⟨k,hk,rfl,high⟩ := strict act tp sq ok cp dir hw fit
  exact ⟨k,hk,high.le⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakPath
