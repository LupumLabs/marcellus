import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteDirection
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistDense

/-! # One generic regular inventory for every directed merge

One array has the reversal preparation, all-signing regularity,
general position, nonzero terminal rest fields, active receivers,
regular shortened endpoints and simple folds along every directed
transfer. The array can be taken arbitrarily close to any input.
The final theorem preserves the entire count table of a regular
open chamber and in particular starts with the full maximum.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteGeneric

open Electrostatics Challenge SignSpread MeasureTheory Set Filter Topology
open JointWeakDeleteMerge JointWeakDeleteTips JointWeakDeleteDirection
open JointWeakDeleteBackground JointWeakDeleteObstacle
open Chamber Height

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

def Active (q : Fin n → ℝ) := ∀ i j, q j + q i ≠ 0

theorem laws (hp : Function.Injective p) (hn : 3 ≤ n) :
    Dense {q | Active q ∧ Last p q} := by
  let S (i j : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ) + ContinuousLinearMap.proj i
  let D (a : Fin n × Fin n) := {q | S a.1 a.2 q ≠ 0}
  have op (a) : IsOpen (D a) := isOpen_ne_fun (S _ _).continuous continuous_const
  have full (a) : Dense (D a) := by
    intro q
    rw [mem_closure_iff_frequently]
    by_contra bad
    have eq : S a.1 a.2 =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
      simpa only [D,not_frequently,mem_setOf_eq,not_ne_iff,EventuallyEq] using bad
    have an : AnalyticOnNhd ℝ (S a.1 a.2) univ := fun _ _ => (S _ _).analyticAt _
    have z := congrFun (an.eq_of_eventuallyEq analyticOnNhd_const eq) (fun _ => 1)
    norm_num [S] at z
  have both := (dense_iInter_of_isOpen op full).inter_of_isOpen_left
    (JointWeakDeleteBackground.dense hn hp) (isOpen_iInter_of_finite op)
  exact both.mono fun _ h => ⟨fun i j => mem_iInter.mp h.1 (i,j),h.2⟩

theorem stable (h : Active q) :
    ∀ᶠ A : Path.P n in 𝓝 (p,q), Active A.2 := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  have ct : Continuous (fun A : Path.P n => A.2 j + A.2 i) := by fun_prop
  exact ct.continuousAt.eventually_ne (h i j)

structure Ready (p : Fin n → Space) (q : Fin n → ℝ) : Prop where
  ray : RayTwistDense.Ready (p,q)
  net : (∑ j, q j) ≠ 0
  active : Active q
  endpoint : ∀ i j, Clear p (merge q i j)
  smooth : Smooth p q

theorem Ready.prepared (r : Ready p q) : Prepared.Data p q := r.ray.data
theorem Ready.span (r : Ready p q) : GeneralPosition p := r.ray.position
theorem Ready.good (r : Ready p q) : AllGood (parameters p q) := r.ray.chamber

theorem before (hn : 4 ≤ n) (A : Path.P n) :
    ∃ᶠ B in 𝓝 A, Residual.Clear B.1 B.2 ∧ GeneralPosition B.1 ∧
      AllGood (parameters B.1 B.2) ∧ Active B.2 ∧ Last B.1 B.2 := by
  rw [← frequently_frequently_nhds]
  refine (GenericDense.boundary (by omega : 2 ≤ n) A).mono ?_
  rintro B ⟨r,pos,g⟩
  have ct : Tendsto (fun q => (B.1,q)) (𝓝 B.2) (𝓝 B) :=
    (continuous_const.prodMk continuous_id).tendsto _
  have near := (Residual.stable g.good.injective r).and (GenericDense.stable (A := B) g)
  have hit := mem_closure_iff_frequently.mp (laws g.good.injective (by omega : 3 ≤ n) B.2)
  exact ct.frequently ((hit.and_eventually (ct.eventually near)).mono
    fun _ h => ⟨h.2.1,pos,h.2.2,h.1⟩)

theorem joint {E : Path.P n → Prop} (ok : ∀ᵐ B ∂volume, E B)
    (hn : 4 ≤ n) (A : Path.P n) : ∃ᶠ B in 𝓝 A, Ready B.1 B.2 ∧ E B := by
  rw [← frequently_frequently_nhds]
  refine (before hn A).mono ?_
  rintro B ⟨_,_,g,act,last⟩
  have near := (stable (p := B.1) act).and
    (JointWeakDeleteBackground.stable g.good.injective last)
  have generic := (all_lines (n := n)).and ((all_ends (by omega : 3 ≤ n)).and ok)
  refine ((RayTwistDense.full generic hn B).and_eventually near).mono ?_
  rintro C ⟨⟨rd,lines,ends,h⟩,alive,test⟩
  have main := rd.chamber.good
  have good : Path.Good C :=
    ⟨main.injective,main.active,main.mass,.inl (rd.position.span hn)⟩
  exact ⟨⟨rd,good.mass,alive,fun i j => ⟨ends good.active i j,fun k _ => test i j k⟩,
    lines good⟩,h⟩

theorem nearby (hn : 4 ≤ n) (A : Path.P n) :
    ∃ᶠ B in 𝓝 A, Ready B.1 B.2 :=
  (joint (E := fun _ => True) (Eventually.of_forall fun _ => trivial) hn A).mono fun _ h => h.1

theorem common (hn : 4 ≤ n) (g : AllGood (parameters p q)) :
    ∃ᶠ A : Path.P n in 𝓝 (p,q), Ready A.1 A.2 ∧ Physical.count A.1 A.2 = Physical.count p q := by
  have fixed := ChamberShift.preserved g ∅
  simp only [Physical.start] at fixed
  exact (nearby hn (p,q)).and_eventually (fixed.mono fun _ h => h.2)

theorem full (hn : 4 ≤ n) :
    ∃ (p : Fin n → Space) (q : Fin n → ℝ), Ready p q ∧ DeleteStart.Full p q := by
  obtain ⟨a,b,inst⟩ := Physical.record (by omega : 0 < n)
  obtain ⟨A,ready,eq⟩ := (common hn inst.regular).exists
  have h := (congrFun eq ∅).trans inst.initial
  exact ⟨_,_,ready,by simpa only [DeleteStart.Full,Physical.count,Physical.start] using h⟩

theorem sample (r : Ready p q) (h : DeleteStart.Full p q) :
    ∃ z : Fin (maxCount n) → Space, Level.Sample p q 0 z := by
  let T := JointWeakDeleteIndex.all p q
  have size : T.card = maxCount n :=
    (Set.ncard_eq_toFinset_card _ (isolated_equilibria_finite p q).1).symm.trans h
  let e := (Fin.castOrderIso size).symm.toEquiv.trans T.equivFin.symm
  exact ⟨fun a => (e a).val,Subtype.val_injective.comp e.injective,fun a =>
    Level.zero_iff.mpr (r.prepared.initial _
      (JointWeakDeleteIndex.mem_all.mp (e a).property).1)⟩

theorem maximum (hn : 4 ≤ n) :
    ∃ (a : Path.P n) (z : Fin (maxCount n) → Space), Ready a.1 a.2 ∧
      DeleteStart.Full a.1 a.2 ∧ Level.Sample a.1 a.2 0 z := by
  obtain ⟨p,q,ready,h⟩ := full hn
  obtain ⟨z,s⟩ := sample ready h
  exact ⟨(p,q),z,ready,h,s⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteGeneric
