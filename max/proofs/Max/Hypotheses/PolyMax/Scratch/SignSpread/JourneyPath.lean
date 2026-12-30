import Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyBall

/-! # The whole regular path extends continuously to the assigned fold

Time is a coordinate on the given component. At the first singular
time isolation and approach on this component force convergence, even
if there are infinitely many equilibria outside the coordinate ball.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyPath

open Electrostatics Challenge Set Filter Topology Component Graph Transport StableChart

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)
open StableTip JourneyBall

variable {n : ℕ} {A : P n} {i : Fin n} {x z : Space} {y : Tip} {t : unitInterval}

def track (A : P n) (i : Fin n) (x : Space) (y : Tip) : Set Node :=
  insert (y.1,y.2.1) (connectedComponentIn (regular i A) (0,x))

theorem eq (h : Nondegenerate A.1 A.2 x) (i : Fin n) (y : Tip) :
    track A i x y = insert (y.1,y.2.1) (arc h i) := by
  have link : ((0:unitInterval),x) ∈ regular i A := (base h i).property
  rw [track,connectedComponentIn_eq_image link]
  rfl

theorem times (e : EndMap.Ends A.1 A.2 i x y.1 y.2.1) :
    Prod.fst '' track A i x y = Iic y.1 := by
  obtain ⟨event,h,cl⟩ := e
  rw [eq h,image_insert_eq,arc,Set.image_image]
  change insert y.1 (Graph.time '' connectedComponent (base h i)) = _
  rw [Terminal.times h event cl]
  ext s
  simp only [mem_insert_iff,mem_Iio,mem_Iic,le_iff_eq_or_lt]

theorem inside (e : EndMap.Ends A.1 A.2 i x y.1 y.2.1)
    (a : (t,z) ∈ track A i x y) :
    (t,z) ∈ closure (arc e.2.choose i) ∧ Equilibrium A.1 (move A.2 i t) z := by
  rw [eq e.2.choose] at a
  rcases a with same | mem
  · rw [Prod.mk.injEq] at same
    rw [same.1,same.2]
    exact ⟨e.2.choose_spec,e.1.1⟩
  exact ⟨subset_closure mem,(member _ i mem).1⟩

theorem isolated (g : Good i A y) (e : EndMap.Ends A.1 A.2 i x y.1 y.2.1)
    (a : (t,z) ∈ track A i x y) :
    ∀ᶠ w in 𝓝 z, field A.1 (move A.2 i t) w = 0 → w = z := by
  rw [eq e.2.choose] at a
  rcases a with same | mem
  · have m := ArcContact.isolated g.2.2.1 g.2.2.2
    simp only [Folds.force,Prepared.path] at m
    rw [Prod.mk.injEq] at same
    rwa [same.1,same.2]
  exact (member _ i mem).isolated

theorem stable (g : Good i A y) (e : EndMap.Ends A.1 A.2 i x y.1 y.2.1)
    (a : (t,z) ∈ track A i x y) {V : Set Space} (near : V ∈ 𝓝 z) :
    ∀ᶠ w : ((P n × Space) × Tip) × unitInterval in 𝓝 (((A,x),y),t),
      ∀ u, (w.2,u) ∈ track w.1.1.1 i w.1.1.2 w.1.2 →
        Nondegenerate w.1.1.1.1 w.1.1.1.2 w.1.1.2 → u ∈ V := by
  obtain ⟨cl,root⟩ := inside e a
  have c : Continuous (fun w : ((P n × Space) × Tip) × unitInterval =>
      (w.1.1,w.2)) := by fun_prop
  have interior := (c.tendsto (((A,x),y),t)).eventually
    (localize (A := A) e.2.choose cl root.1 (isolated g e a) near)
  have last : ∀ᶠ w : ((P n × Space) × Tip) × unitInterval in 𝓝 (((A,x),y),t),
      w.2 = w.1.2.1 → w.1.2.2.1 ∈ V := by
    by_cases same : t = y.1
    · have f : z = y.2.1 := by
        rw [eq e.2.choose] at a
        rcases a with j|⟨v,hv,b⟩
        · exact congrArg Prod.snd j
        exact (Terminal.absent _ e.1 e.2.choose_spec
          ⟨v,hv,(congrArg Prod.fst b).trans same⟩).elim
      rw [f] at near
      have ct : Continuous (fun w : ((P n × Space) × Tip) × unitInterval =>
          w.1.2.2.1) := by fun_prop
      filter_upwards [(ct.continuousAt (x := (((A,x),y),t))).preimage_mem_nhds near] with _ hit _
      exact hit
    exact ((continuousAt_snd.ne_iff_eventually_ne continuousAt_fst.snd.fst).mp
      same).mono fun _ diff he => (diff he).elim
  filter_upwards [interior,last] with w h l u hu reg
  rw [eq reg] at hu
  rcases hu with eq'|mem
  · rw [Prod.mk.injEq] at eq'
    rw [eq'.2]
    exact l eq'.1
  exact h reg u mem

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyPath
