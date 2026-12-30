import Max.Hypotheses.PolyMax.Scratch.SignSpread.ExitMany
import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldWindow

/-! # Each singular time accounts for at most two initial roots

The regular components of these roots need only accumulate at the
singular point. Observe each in the barrier window and compare all at
one earlier time, using the spatial two-point bound on that fiber.
Simplicity then lets us count times rather than time-position pairs.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldCap

open Set Filter Topology Metric Electrostatics Transport Graph Component FoldWindow

set_option autoImplicit false
noncomputable section


variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {t : unitInterval} {x : Space} {T : Finset Space}

theorem two (data : Prepared.Data p q) (h : Event p q i t x)
    (limits : ∀ y ∈ T, ∃ hy : Nondegenerate p q y, (t,x) ∈ closure (arc hy i)) :
    T.card ≤ 2 := by
  classical
  by_cases empty : T = ∅
  · simp [empty]
  letI : Nonempty T := (Finset.nonempty_iff_ne_empty.mpr empty).to_subtype
  obtain ⟨U,hu,only,near⟩ := fiber data h
  have off : ∀ᶠ y in 𝓝 x, ∀ j, y ≠ p j := eventually_all.mpr fun j =>
    continuousAt_id.eventually_ne (h.1.1 j)
  obtain ⟨r,pos,ball⟩ := Metric.mem_nhds_iff.mp (inter_mem hu off)
  have half : 0 < r/2 := by positivity
  have big : r/2 < r := by linarith
  have cover (y) (hy : y ∈ sphere x (r/2)) : y ∈ U ∧ ∀ j, y ≠ p j :=
    ball (mem_ball.mpr ((mem_sphere.mp hy).trans_lt big))
  have wall := barrier (t := t) (i := i) (q := q) (fun y hy => (cover y hy).2)
    (fun y hy root => by
      have e := only y (cover y hy).1 root
      exact half.ne (by simpa [e] using mem_sphere.mp hy))
  obtain ⟨V,hv,iv,sub⟩ := Window.interval (inter_mem near wall)
  let X := solutions p (move q i)
  let g (a : X) := dist a.val.2 x
  have cg : Continuous g := continuous_subtype_val.snd.dist continuous_const
  have barrier' (a : X) (ha : time a ∈ V) : g a ≠ r/2 := by
    intro eq
    have reg : Nondegenerate p (move q i (time a)) a.val.2 := a.property
    exact (sub ha).2 _ (mem_sphere.mpr eq) reg.1
  choose root cl using fun y : T => limits y y.property
  let a (y : T) := base (root y) i
  have inj : Function.Injective a := fun _ _ eq => Subtype.ext (congrArg (fun z => z.val.2) eq)
  have hit (y : T) : Exit.Reaches time V g (r/2) (a y) := by
    have band := prod_mem_nhds hv (Metric.ball_mem_nhds x half)
    obtain ⟨_,⟨z,hz,rfl⟩,u,v⟩ := ((mem_closure_iff_frequently.mp (cl y)).and_eventually band).exists
    exact ⟨z,hz,u,v⟩
  obtain ⟨s,hs,z,separate,info⟩ := ExitMany.compare
    (chart (p := p) (continuous q i)) iv cg barrier' inj (fun _ => rfl) hit
  let f (y : T) := (z y).val.2
  have maps : MapsTo f univ {y ∈ U | Nondegenerate p (move q i s) y} := by
    intro y _
    have reg : Nondegenerate p (move q i (time (z y))) (f y) := (z y).property
    rw [(info y).1] at reg
    exact ⟨(ball (mem_ball.mpr ((info y).2.trans big))).1,reg⟩
  have mono : Function.Injective f := fun u v eq => separate
    (Subtype.ext (Prod.ext ((info u).1.trans (info v).1.symm) eq))
  have bound := (encard_le_encard_of_injOn maps mono.injOn).trans (sub hs).1
  rw [encard_univ,ENat.card_eq_coe_fintype_card,Fintype.card_coe] at bound
  exact_mod_cast bound

def Hits (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (t : unitInterval) (y : Space) :=
  ∃ hy : Nondegenerate p q y, ∃ x, Event p q i t x ∧ (t,x) ∈ closure (arc hy i)

theorem capacity (data : Prepared.Data p q) (hits : ∀ y ∈ T, Hits p q i t y) : T.card ≤ 2 := by
  by_cases empty : T = ∅
  · simp [empty]
  obtain ⟨y,hy⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨_,x,h,_⟩ := hits y hy
  apply two data h
  intro z hz
  obtain ⟨reg,w,e,lim⟩ := hits z hz
  exact ⟨reg,by rwa [single data h e]⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldCap
