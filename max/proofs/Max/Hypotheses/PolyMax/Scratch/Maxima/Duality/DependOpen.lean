import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependGrid

/-! # Rational marks and observations in any open family of failures

Approximate the two observations first. With their rational coordinates
fixed, approximate both marks on the dense grid of sites with rational
distances to those observations. Both strict sides and failure of separation
survive. This step does not assert continuity of the weights of witnesses.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependOpen

open Jet Cone Exclusion DependGrid DependRays Topology Filter Set

set_option autoImplicit false
noncomputable section

variable {a b x y : V}

/-- The geometrically admissible locus with no two-point sign test. -/
structure Failure (a b x y : V) : Prop where
  ne : a ≠ b
  opp : Opposite a b x y
  fail : ¬∃ L, Certificate x y a b L

theorem failure_iff : (¬Separates) ↔ ∃ a b x y, Failure a b x y := by
  constructor
  · intro h
    by_contra! no
    exact h fun a b x y ab opp => by
      by_contra bad
      exact no a b x y ⟨ab, opp, bad⟩
  rintro ⟨a,b,x,y,h⟩ sep
  exact h.fail (sep a b x y h.ne h.opp)

theorem Failure.near {T : Type*} [TopologicalSpace T] {o : T} {A B X Y : T → V}
    (h : Failure (A o) (B o) (X o) (Y o))
    (ca : ContinuousAt A o) (cb : ContinuousAt B o)
    (cx : ContinuousAt X o) (cy : ContinuousAt Y o) :
    ∀ᶠ t in 𝓝 o, Failure (A t) (B t) (X t) (Y t) := by
  have nz := (ca.sub cb).eventually_ne (sub_ne_zero.mpr h.ne)
  have c : ContinuousAt (fun t =>
      area (B t - A t) (X t - A t) * area (B t - A t) (Y t - A t)) o := by
    unfold area
    fun_prop
  have up := c.eventually (gt_mem_nhds ((opposite_iff h.ne).mp h.opp))
  filter_upwards [nz, up, DependLimit.persists h.opp ca cb cx cy h.fail] with t hn hu bad
  have ne := sub_ne_zero.mp hn
  exact ⟨ne, (opposite_iff ne).mpr hu, bad⟩

/-- A simultaneous approximation statement with an arbitrary extra open test. -/
theorem Failure.approx {P : V → V → V → V → Prop} (h : Failure a b x y)
    (extra : ∀ᶠ z : (V × V) × (V × V) in 𝓝 ((a,b),(x,y)), P z.1.1 z.1.2 z.2.1 z.2.2) :
    ∃ A B X Y, Failure A B X Y ∧ Grid X ∧ Grid Y ∧ Good X Y A ∧ Good X Y B ∧ P A B X Y := by
  have freq := mem_closure_iff_frequently.mp ((dense.prodMap dense) (x,y))
  have near := h.near (o := (x,y)) (A := fun _ => a) (B := fun _ => b)
    (X := Prod.fst) (Y := Prod.snd)
    continuousAt_const continuousAt_const continuousAt_fst continuousAt_snd
  have c₁ : ContinuousAt (fun z : V × V => ((a,b),z)) (x,y) := by fun_prop
  obtain ⟨_,⟨⟨r,s⟩,rfl⟩,base,more⟩ :=
    (freq.and_eventually (near.and (c₁.eventually (eventually_eventually_nhds.mpr extra)))).exists
  let X := embed r
  let Y := embed s
  have f : Failure a b X Y := base
  have gd := good_dense (embed_grid r) (embed_grid s) (distinct f.opp).1
  have freq' := mem_closure_iff_frequently.mp ((gd.prod gd) (a,b))
  have near' := f.near (o := (a,b)) (A := Prod.fst) (B := Prod.snd)
    (X := fun _ => X) (Y := fun _ => Y)
    continuousAt_fst continuousAt_snd continuousAt_const continuousAt_const
  have c₂ : ContinuousAt (fun w : V × V => (w,(X,Y))) (a,b) := by fun_prop
  obtain ⟨w,⟨ga,gb⟩,fail,test⟩ :=
    (freq'.and_eventually (near'.and (c₂.eventually more))).exists
  exact ⟨w.1,w.2,X,Y,fail,embed_grid r,embed_grid s,ga,gb,test⟩

theorem rational_failure (h : ¬Separates) :
    ∃ a b x y, Failure a b x y ∧ Grid x ∧ Grid y ∧ Good x y a ∧ Good x y b := by
  obtain ⟨a,b,x,y,f⟩ := failure_iff.mp h
  obtain ⟨A,B,X,Y,bad,hx,hy,ha,hb,_⟩ :=
    f.approx (P := fun _ _ _ _ => True) (Eventually.of_forall fun _ => trivial)
  exact ⟨A,B,X,Y,bad,hx,hy,ha,hb⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependOpen
