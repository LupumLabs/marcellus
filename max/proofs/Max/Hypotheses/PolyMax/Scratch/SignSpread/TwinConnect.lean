import Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplaySharp

/-! # The first singular limit on a parametrized graph

A connected regular segment through the start and a continuous limit
suffice. The time parameter need not be inverted at the singular point.
This statement uses no genericity of the array or of its other paths.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinConnect

open Electrostatics Transport Component Graph EndMap Set Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {T : ℝ → unitInterval} {X : ℝ → Space} {S : Set ℝ} {a z : ℝ}

theorem arrive (ha : a ∈ S) (begin : T a = 0) (cl : z ∈ closure S)
    (conn : IsPreconnected S) (c : ContinuousOn T S) (tip : ContinuousAt T z)
    (x : Continuous X)
    (ok : ∀ b ∈ S, Nondegenerate p (move q i (T b)) (X b))
    (stop : FoldWindow.Event p q i (T z) (X z)) :
    Ends p q i (X a) (T z) (X z) := by
  have init := ok a ha
  rw [begin,start] at init
  let f (u : ℝ) := (T u,X u)
  have cont : ContinuousOn f S := c.prodMk x.continuousOn
  have mem : ((0:unitInterval),X a) ∈ f '' S := ⟨a,ha,Prod.ext begin rfl⟩
  have incl : f '' S ⊆ solutions p (move q i) := by
    rintro _ ⟨b,hb,rfl⟩
    exact ok b hb
  have sub := (conn.image f cont).subset_connectedComponentIn mem incl
  rw [connectedComponentIn_eq_image (incl mem)] at sub
  have near : ContinuousAt f z := tip.prodMk_nhds x.continuousAt
  exact ⟨stop,init,near.continuousWithinAt.mem_closure cl (fun b hb => sub ⟨b,hb,rfl⟩)⟩

theorem first {s t : unitInterval} {x y w : Space} (a : Ends p q i x t y)
    (b : Ends p q i x s w) : t = s :=
  Terminal.unique (hit a) (hit b)

theorem interval {t : unitInterval} {x y : Space} (a : Ends p q i x t y) :
    ∃ e : Nondegenerate p q x, time '' connectedComponent (base e i) = Iio t := by
  obtain ⟨ev,e,h⟩ := a
  exact ⟨e,Terminal.times e ev h⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinConnect
