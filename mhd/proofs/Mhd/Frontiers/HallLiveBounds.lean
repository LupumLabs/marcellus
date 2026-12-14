import Mhd.Frontiers.HallLiveAsymptotic

/-! Numerical separation of the live and ambient rate coefficients.
Use nonnegative factors throughout, including the cross term in the
penalty of the zero block. -/

namespace Mhd.HallContrast
noncomputable section
open Mhd.Certificates (NonnegBounds)
open Mhd.Certificates.NonnegBounds

namespace SplitContact
variable {A : SplitContact}

structure Weights (A : SplitContact) : Prop where
  c : NonnegBounds A.C 0.049447201870558389893202178001937 0.049447201870558389893202178001938
  d : NonnegBounds A.D 0.014250560754749256444661434039 0.01425056075474925644466143404
  e : NonnegBounds A.E 2.652631336426362206949273304108 2.652631336426362206949273304109
  f : NonnegBounds A.F 0.0519908775393010893703683200013 0.0519908775393010893703683200014

set_option maxHeartbeats 800000 in
theorem weights (h : A.Enclosure) : Weights A := by
  have a := (lit 1).add (h.v.div (lit 2))
  have t := h.t.sq.add ((((lit 3).mul h.r).mul h.t).div (lit 2))
  have c : NonnegBounds A.C 0.049447201870558389893202178001937 0.049447201870558389893202178001938 := by
    have j := (h.t.sq.div (lit 3)).add ((h.r.mul h.t).div (lit 2))
    exact ((a.sub (h.v.sq.div (lit 3))).div (h.r.mul (j.sub (lit 1)))).widen
  have f : NonnegBounds A.F 0.0519908775393010893703683200013 0.0519908775393010893703683200014 := by
    exact (((h.t.mul c).add (a.mul h.u)).sub h.v).widen
  exact ⟨c,(c.sub ((h.r.mul f).div (lit 2))).widen,(c.mul t).widen,f⟩

theorem gain_bounds (h : A.Enclosure) :
    NonnegBounds (A.contrastGain A.design) 1.2523810500392181450567434679 1.25238105003921814505674346791 := by
  obtain ⟨c,_,e,f⟩ := weights h
  have y := (h.r.mul h.z).sub (lit (7/20))
  rw [contrastGain,fast_eq,gain,A.hx,A.hy]
  rw [show 7/20-A.r*A.q.Z = -(A.r*A.q.Z-7/20) by ring, mul_neg,sub_neg_eq_add]
  have z := ((((lit 4).mul e).div (lit 3)).sub ((lit 4).mul c)).mul h.z
  exact ((lit (2/3)).mul ((z.add ((((lit 2).mul c).mul h.t).mul y)).sub
    (((lit 2).mul f).mul (lit (1/4))))).widen

private theorem cost_eq (A : SplitContact) :
    let x := 4*A.q.Z/3
    let w := x-A.r/4
    let y := 2*(-A.p.Y)/3
    let z := 2*(A.r*A.q.Z-7/20)/3
    A.cost A.design = 15/4*((1+A.v/2)*(x-y*A.u)^2+(w+y*A.v)^2+
      A.C*(z*A.t-x)^2+A.D*w^2+A.E*z^2+2*A.F*w*z) := by
  simp only [cost,weight,Block.eval,penaltyBlock,design,A.hz,A.hl,A.hy,A.hw,SplitDesign.fast]
  ring

set_option maxHeartbeats 1200000 in
private theorem cost_bounds (h : A.Enclosure) :
    NonnegBounds (A.cost A.design) 3.19954399419127379094446049044 3.19954399419127379094446049045 := by
  obtain ⟨c,d,e,f⟩ := weights h
  have x := ((lit 4).mul h.z).div (lit 3)
  have w := x.sub (h.r.div (lit 4))
  have y := ((lit 2).mul h.y).div (lit 3)
  have z := ((lit 2).mul ((h.r.mul h.z).sub (lit (7/20)))).div (lit 3)
  have slow := (((lit 1).add (h.v.div (lit 2))).mul (x.sub (y.mul h.u)).sq).add
    (w.add (y.mul h.v)).sq
  have fast := (slow.add (c.mul ((z.mul h.t).sub x).sq)).add (d.mul w.sq)
  rw [cost_eq]
  exact ((lit (15/4)).mul ((fast.add (e.mul z.sq)).add
    ((((lit 2).mul f).mul w).mul z))).widen

theorem coefficient_bounds (A : SplitContact) :
    1.5983644044866342804305846349 < Real.sqrt A.coefficientSq ∧
    Real.sqrt A.coefficientSq < 1.5983644044866342804305846350 := by
  let B := splitContact_bracket.choose
  have h : B.Enclosure := splitContact_bracket.choose_spec.2
  have hk := (cost_bounds h).div (gain_bounds h)
  rw [A.coefficient_unique B]
  exact ⟨(Real.lt_sqrt (by norm_num)).mpr (lt_of_lt_of_le (by norm_num) hk.lo),
    (Real.sqrt_lt B.coefficientSq_pos.le (by norm_num)).mpr (lt_of_le_of_lt hk.hi (by norm_num))⟩

end SplitContact

open Filter Topology HallSixLayer.Locality in
theorem sharp_live_rate :
    ∃ K : ℝ, (1.5983644044866342804305846349 < K ∧ K < 1.5983644044866342804305846350) ∧
      Tendsto (fun c => minimumRate c * Real.sqrt (splitCritical-c)) (𝓝[<] splitCritical) (𝓝 K) := by
  obtain ⟨A⟩ := splitContact_exists
  exact ⟨_,A.coefficient_bounds,A.rate_limit⟩

end
end Mhd.HallContrast
