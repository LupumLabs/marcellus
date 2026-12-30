import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustPath
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Window
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependRoute

/-! # Density of distinct radii with invertible interpolation

Use the physical rational deformation to the checked nonsymmetric example.
The compact angular coordinates require the squared distance between the
observations, so its square root need not be rational along the path.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustMove

open Jet Inversion Exclusion DependRoute DependPath DependOpen WindowChart Filter Topology
open Window (sample project)
open TrustPath (witness)

set_option autoImplicit false
noncomputable section

variable {D A X Y : ℝ → V} {a b x y : V}

private theorem reflect (h : Motion D) (h₀ : D 0 ≠ 0) (h₁ : D 1 ≠ 0) :
    Motion (fun t => invert (D t)) := by
  have s : Fraction (fun t => radius (D t) ^ 2) := by
    simp only [radius_sq]
    exact h.length
  have n := s.nonzero (pow_ne_zero _ (radius_pos h₀).ne') (pow_ne_zero _ (radius_pos h₁).ne')
  exact Motion.smul ((Fraction.const 1).div s n) h

/-- Rationality of one ray along the deformation. -/
theorem ray (mx : Motion X) (my : Motion Y)
    (xy : X 0 ≠ Y 0) (xy' : X 1 ≠ Y 1)
    (ax : Displacement (fun t => A t - X t)) (ay : Displacement (fun t => A t - Y t)) :
    TrustPath.Path (fun t => coordRay (X t) (Y t) (A t)) := by
  have r : Fraction (fun t => ratio (X t) (Y t) (A t)) := ax.dist.div ay.dist ay.away
  have pos : ∀ᶠ t in ends, 0 < ratio (X t) (Y t) (A t) := by
    filter_upwards [ax.away,ay.away] with t p q
    exact div_pos (lt_of_le_of_ne (Real.sqrt_nonneg _) p.symm)
      (lt_of_le_of_ne (Real.sqrt_nonneg _) q.symm)
  have d := my.sub mx
  have i := reflect d (sub_ne_zero.mpr xy.symm) (sub_ne_zero.mpr xy'.symm)
  have j := Motion.smul ((Fraction.const 1).div (ay.dist.pow 2)
    (ay.away.mono fun _ hn => pow_ne_zero _ hn)) ay.toMotion
  have u : Motion (fun t => Rectangle.direction (X t) (Y t) (A t)) :=
    Motion.smul (r.inv (pos.mono fun _ e => e.ne')) (i.add j)
  have n : Fraction (fun t => -(Y t - X t).2) := by
    simpa only [zero_sub] using (Fraction.const 0).sub d.snd
  exact ⟨(r.sub (Fraction.const 1)).div (r.add (Fraction.const 1))
      (pos.mono fun _ e => (add_pos e one_pos).ne'),
    (d.fst.mul u.fst).add (d.snd.mul u.snd), (n.mul u.fst).add (d.fst.mul u.snd)⟩

theorem sample_ne : witness (project sample) ≠ 0 := by
  rw [Window.project_sample, witness]
  apply mul_ne_zero _ (WindowSolve.unit WindowRank.injective).ne_zero
  norm_num [WindowSample.pair,WindowSample.first,WindowSample.second]

/-- The order here is marks followed by observations. -/
abbrev Quad := (V × V) × (V × V)

/-- Density at every strictly straddling quadruple. The starting system may
be singular and all three initial compact radii may coincide. -/
theorem density (ne : a ≠ b) (opp : Opposite a b x y) :
    ∃ᶠ z : Quad in 𝓝 ((a,b),(x,y)), witness (params z.2.1 z.2.2 z.1.1 z.1.2) ≠ 0 := by
  let A := line a sample.2.1
  let B := line b sample.2.2
  have ha : Motion A := segment _ _
  have hb : Motion B := segment _ _
  obtain ⟨ux,uy⟩ := DependRays.off_line opp ne
  have ab : sample.2.1 ≠ sample.2.2 := by norm_num [sample]
  obtain ⟨vx,vy⟩ := DependRays.off_line Window.straddles ab
  obtain ⟨X,x₀,x₁,mx,ax,bx⟩ := deform ha hb (x := x) (y := sample.1.1)
    (by simpa [A,B] using ux) (by simpa [A,B] using vx)
  obtain ⟨Y,y₀,y₁,my,ay,by'⟩ := deform ha hb (x := y) (y := sample.1.2)
    (by simpa [A,B] using uy) (by simpa [A,B] using vy)
  have xy : X 0 ≠ Y 0 := by rw [x₀,y₀]; exact (distinct opp).1
  have xy' : X 1 ≠ Y 1 := by rw [x₁,y₁]; exact (distinct Window.straddles).1
  let p := fun t => params (X t) (Y t) (A t) (B t)
  have f : Fraction (fun t => witness (p t)) := TrustPath.rational
    (ray mx my xy xy' ax ay) (ray mx my xy xy' bx by')
  have nz : witness (p 1) ≠ 0 := by simpa [p,A,B,project,x₁,y₁] using sample_ne
  have lim : Tendsto (fun t => ((A t,B t),(X t,Y t))) (𝓝 0) (𝓝 ((a,b),(x,y))) := by
    simpa [A,B,x₀,y₀] using ((ha.cont.prodMk hb.cont).prodMk (mx.cont.prodMk my.cont)).tendsto
  intro bad
  exact f.frequent nz (lim.eventually bad)

/-- Any failure of the full dual problem has a generic failed interpolation system. -/
theorem failure (h : ¬Separates) :
    ∃ a b x y, Failure a b x y ∧ witness (params x y a b) ≠ 0 := by
  obtain ⟨a,b,x,y,f⟩ := failure_iff.mp h
  have c : ContinuousAt (@id Quad) ((a,b),(x,y)) := continuousAt_id
  have near := f.near c.fst.fst c.fst.snd c.snd.fst c.snd.snd
  obtain ⟨z,hz,fz⟩ := ((density f.ne f.opp).and_eventually near).exists
  exact ⟨_,_,_,_,fz,hz⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustMove
