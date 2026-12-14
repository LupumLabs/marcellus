import Navier.Analysis.ShearColumnPhasePolynomial
import Navier.Analysis.ShearColumnPhaseDensity

/-!
# Recover the physical density from the nineteen signed coefficients
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate

open Replay Replay.Ball

set_option autoImplicit false
noncomputable section

open Real

def actual (T t : ℝ) (X P Q dX dP dQ : ℤ → ℝ) (j : ℤ) :=
  factors 0 1.72 0.53 (t/2) (exp (-(T-t))) (sourceRow t j) ((j:ℝ)^2) X P Q dX dP dQ j

private theorem expansion (z : Factors ℝ) (a b c d : ℝ) :
    eval (expand 2 z) a b c d =
      2 * (z.work - z.p*(z.ax*a + z.bx*b + z.q*d^2 + z.qc*c*d)) +
      2 * (z.u + z.ua*a + z.ub*b + z.q*d^2 + z.qc*c*d)^2 +
      2 * (z.v*d + z.vc*c + z.va*a*d + z.vb*b*d)^2 := by
  rw [eval_eq]
  simp only [expand]
  ring

set_option maxHeartbeats 1200000 in
theorem row_eq (a b c d T t : ℝ) (X P Q dX dP dQ : ℤ → ℝ) (j : ℤ) :
    Phased.row a b c d T t X P Q dX dP dQ j =
      eval (expand 2 (actual T t X P Q dX dP dQ j)) (a-1.72) (b+0.53) c d := by
  have heat : exp (-(T-t)) * exp (-(T-t)) * (exp (-(T-t)) * exp (-(T-t))) =
      exp (-4*(T-t)) := by rw [← exp_add, ← exp_add]; congr 1; ring
  rw [expansion]
  simp only [Phased.row, transportRow, imagRow, actual, factors, heat]
  congr 2
  · ring
  · congr 2; ring
  · apply congrArg (fun y : ℝ => y^2)
    ring

structure Tracks (boxes : Factors Ball) (values : Factors ℝ) : Prop where
  work : boxes.work.Holds values.work
  p : boxes.p.Holds values.p
  ax : boxes.ax.Holds values.ax
  bx : boxes.bx.Holds values.bx
  u : boxes.u.Holds values.u
  ua : boxes.ua.Holds values.ua
  ub : boxes.ub.Holds values.ub
  q : boxes.q.Holds values.q
  qc : boxes.qc.Holds values.qc
  v : boxes.v.Holds values.v
  vc : boxes.vc.Holds values.vc
  va : boxes.va.Holds values.va
  vb : boxes.vb.Holds values.vb

theorem Tracks.expand_ok {u : Factors Ball} {v : Factors ℝ} (h : Tracks u v) (k : Term) :
    (expand (whole 2) u k).Holds (expand 2 v k) := by
  have two : (whole 2).Holds 2 := by simpa using holds_whole 2
  cases k
  · exact two.mul (h.work.add (h.u.mul h.u))
  · exact two.mul (((two.mul h.u).mul h.ua).sub (h.p.mul h.ax))
  · exact two.mul (((two.mul h.u).mul h.ub).sub (h.p.mul h.bx))
  · exact two.mul (h.ua.mul h.ua)
  · exact two.mul (h.ub.mul h.ub)
  · exact two.mul ((two.mul h.ua).mul h.ub)
  · exact two.mul ((((two.mul h.u).mul h.q).sub (h.p.mul h.q)).add (h.v.mul h.v))
  · exact two.mul ((((two.mul h.u).mul h.qc).sub (h.p.mul h.qc)).add ((two.mul h.v).mul h.vc))
  · exact two.mul (h.vc.mul h.vc)
  · exact two.mul (two.mul ((h.ua.mul h.q).add (h.v.mul h.va)))
  · exact two.mul (two.mul ((h.ub.mul h.q).add (h.v.mul h.vb)))
  · exact two.mul (two.mul ((h.ua.mul h.qc).add (h.vc.mul h.va)))
  · exact two.mul (two.mul ((h.ub.mul h.qc).add (h.vc.mul h.vb)))
  · exact two.mul (h.va.mul h.va)
  · exact two.mul (h.vb.mul h.vb)
  · exact two.mul ((two.mul h.va).mul h.vb)
  · exact two.mul (h.q.mul h.q)
  · exact two.mul ((two.mul h.q).mul h.qc)
  · exact two.mul (h.qc.mul h.qc)

theorem factor_ok {a b h e src gap : Ball} {T t : ℝ} {x p q dx dp dq : ℤ → Ball}
    {X P Q dX dP dQ : ℤ → ℝ} {j : ℤ}
    (ha : a.Holds 1.72) (hb : b.Holds 0.53) (hh : h.Holds (t/2))
    (he : e.Holds (exp (-(T-t)))) (hs : src.Holds (sourceRow t j))
    (hg : gap.Holds ((j:ℝ)^2))
    (hx : ∀ i, (x i).Holds (X i)) (hp : ∀ i, (p i).Holds (P i)) (hq : ∀ i, (q i).Holds (Q i))
    (hdx : (dx j).Holds (dX j)) (hdp : (dp j).Holds (dP j)) (hdq : (dq j).Holds (dQ j)) :
    Tracks (factors (point 0) a b h e src gap x p q dx dp dq j)
      (actual T t X P Q dX dP dQ j) := by
  have zero : (point 0).Holds 0 := by simp [Holds,point]
  have fourth := (he.mul he).mul (he.mul he)
  have ax := he.mul ((hx (j-1)).sub (hx (j+1)))
  have bx := fourth.mul ((hx (j-2)).sub (hx (j+2)))
  have r := (hdx.add (hg.mul (hx j))).add ((ha.mul ax).sub (hb.mul bx))
  have s := ((hdp.sub (hg.mul (hp j))).add
    ((ha.mul (he.mul ((hp (j-1)).sub (hp (j+1))))).sub
      (hb.mul (fourth.mul ((hp (j-2)).sub (hp (j+2))))))).add hs
  have w (i : ℤ) := (hx i).sub (hh.mul (hp i))
  have va := he.mul ((hq (j-1)).sub (hq (j+1)))
  have vb := fourth.mul ((hq (j-2)).sub (hq (j+2)))
  exact ⟨(hs.mul (hx j)).sub ((hp j).mul r), hp j, ax, bx, r.sub (hh.mul s),
    he.mul ((w _).sub (w _)), fourth.mul ((w _).sub (w _)), hq j,
    zero.sub (fourth.mul ((hq _).add (hq _))),
    ((hdq.add (hg.mul (hq j))).add ((ha.mul va).sub (hb.mul vb))).sub (w j),
    fourth.mul ((w _).add (w _)), va, vb⟩

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate
