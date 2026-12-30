import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayMass
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayCount

/-! # At most one bisector maximum with a single bisected near pole

The first comparison forces any two bisector maxima on the selected side
to straddle the pole with negative gradient coefficient. The mass comparison
then requires a near source below the harmonic mean of the two observation
heights, with strictly positive horizontal offset. This is impossible for a
single bisected near source.

All far sites may move independently throughout the closed far side. Both
negative strengths are arbitrary. The statement imposes no restrictions
on the existence of additional maxima off the bisector.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayUnique

open Electrostatics Challenge Ridge RidgeFar RidgeAxisFrame RidgeRayField
  RidgeRayDualAtom RidgeRayDualMark RidgeRayDual RidgeRayCount Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i l k : Fin n} {v e : Space}
  {b x y : ℝ} (A : Axes p i l v e b)

/-- The curvature-mass contribution of one unit source. -/
def contribution (x y : ℝ) (j : Fin n) :=
  RidgeRayMass.jet (x / y) (ratio A x y) (x - A.z j) (y - A.z j)
    (dist (A.axis x) (p j)) (dist (A.axis y) (p j))

private theorem zero {j : Fin n} (hm : j = i ∨ j = l) (hy : 0 < y)
    (off : ∀ j, A.axis x ≠ p j) (out : ∀ j, A.axis y ≠ p j) :
    contribution A x y j = 0 := by
  obtain ⟨hz,hB⟩ := RidgeRayUpper.mark A hm
  have equal (t : ℝ) : dist (A.axis t) (p j) = dist (A.axis t) (p i) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,dist_sq,hz,hB,sub_zero,(A.mark_dist t).1]
  rw [contribution,ratio,← equal x,← equal y]
  exact RidgeRayMass.zero (dist_pos.mpr (off j)) (dist_pos.mpr (out j))
    (by rw [hz,sub_zero,sub_zero,div_mul_cancel₀ _ hy.ne']) (diff A j x y)

private theorem formula (q : Fin n → ℝ) (off : ∀ j, A.axis x ≠ p j)
    (out : ∀ j, A.axis y ≠ p j) :
    (∑ j, q j * contribution A x y j) =
      let c := RidgeRayMass.c (x / y) (ratio A x y)
      let w := RidgeRayMass.wall (x / y) (ratio A x y) (ratio A x y)
      c * iteratedFDeriv ℝ 2 (potential q p) (A.axis x) ![A.u,A.u] +
        (c - 1) * (∑ j, weight p q (A.axis x) j) +
        w / 3 * iteratedFDeriv ℝ 2 (potential q p) (A.axis y) ![A.u,A.u] +
        (1 + w / 3) * (∑ j, weight p q (A.axis y) j) := by
  dsimp only
  rw [Offplane.hessian_self off,Offplane.hessian_self out,A.up,one_pow,mul_one,mul_one]
  simp only [proj,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold contribution RidgeRayMass.jet curvature weight
  ring

private theorem strict (hx : 0 < x) (xy : x < y) (sg : scale (x / y) (ratio A x y) ≤ 0)
    (h : Maximum p q v b (A.axis x)) (h' : Maximum p q v b (A.axis y)) :
    ∑ j, q j * contribution A x y j < 0 := by
  have off := (mem_iff.mp h.1).1
  have out := (mem_iff.mp h'.1).1
  have mx := ((Offplane.crest_iff A.f.unit A.f.level h.2.1 off).mp h.2.2).1
  have my := ((Offplane.crest_iff A.f.unit A.f.level h'.2.1 out).mp h'.2.2).1
  have T : 0 < ratio A x y := div_pos (dist_pos.mpr (out i)) (dist_pos.mpr (off i))
  obtain ⟨hc,hw⟩ := RidgeRayMass.signs (div_pos hx (hx.trans xy)) T sg
  rw [formula A q off out]
  have lo := mul_neg_of_pos_of_neg (zero_lt_one.trans_le hc) (h.2.2 _ A.vertical A.u_ne)
  have l := add_neg_of_neg_of_nonpos lo
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc) mx.le)
  exact add_neg_of_neg_of_nonpos
    (add_neg_of_neg_of_nonpos l (mul_nonpos_of_nonneg_of_nonpos
      (by positivity) (h'.2.2 _ A.vertical A.u_ne).le))
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) my.le)

private theorem inside {z : ℝ} (hx : 0 < x) (xy : x < y)
    (le : (x - z) ^ 2 < (x / y * (y - z)) ^ 2) :
    0 < z ∧ (x + y) * z < 2 * x * y ∧ (x - z) ^ 2 ≤ (y - z) ^ 2 := by
  have hy := hx.trans xy
  have r := div_pos hx hy
  have lt := (div_lt_one hy).mpr xy
  have hi : (x - z) ^ 2 < (y - z) ^ 2 := by
    rw [mul_pow] at le
    exact le.trans_le (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith))
  have nz : 0 < z := by
    by_contra! nonpos
    have lo : x / y * (y - z) ≤ x - z := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hy]
      nlinarith [mul_nonneg_of_nonpos_of_nonpos nonpos (sub_nonpos.mpr xy.le)]
    exact le.not_ge (pow_le_pow_left₀ (mul_nonneg r.le (by linarith)) lo 2)
  refine ⟨nz,?_,hi.le⟩
  have eq : ((x / y * (y - z)) ^ 2 - (x - z) ^ 2) * y ^ 2 =
      (y - x) * z * (2 * x * y - (x + y) * z) := by
    field_simp
    ring
  have hit := eq.symm.trans_gt (mul_pos (sub_pos.mpr le) (pow_pos hy 2))
  exact sub_pos.mp (pos_of_mul_pos_right hit (mul_pos (sub_pos.mpr xy) nz).le)

/-- For nonpositive gradient coefficient a pair of genuine maxima requires
a near source below their harmonic mean and outside a cone around the bisector. -/
theorem witness (pos : ∀ j, j ≠ i → j ≠ l → 0 ≤ q j) (hx : 0 < x) (xy : x < y)
    (sg : scale (x / y) (ratio A x y) ≤ 0)
    (h : Maximum p q v b (A.axis x)) (h' : Maximum p q v b (A.axis y)) :
    ∃ j ∈ rest i l, 0 < q j ∧ p j ∈ side p i e ∧
      (x + y) * A.z j < 2 * x * y ∧ 2 * (x - A.z j) ^ 2 < B A j := by
  have off := (mem_iff.mp h.1).1
  have out := (mem_iff.mp h'.1).1
  obtain ⟨j,neg⟩ : ∃ j, q j * contribution A x y j < 0 := by
    by_contra! none
    exact (strict A hx xy sg h h').not_ge (sum_nonneg fun j _ => none j)
  have nm : ¬(j = i ∨ j = l) := by
    intro hm
    rw [zero A hm (hx.trans xy) off out,mul_zero] at neg
    exact lt_irrefl _ neg
  obtain ⟨ji,jl⟩ := not_or.mp nm
  have bad := neg_of_mul_neg_right neg (pos j ji jl)
  have nz : 0 < q j := (pos j ji jl).lt_of_ne fun eq =>
    by rw [← eq,zero_mul] at neg; exact lt_irrefl _ neg
  have hr := div_pos hx (hx.trans xy)
  have T : 0 < ratio A x y := div_pos (dist_pos.mpr (out i)) (dist_pos.mpr (off i))
  have hR := dist_pos.mpr (off j)
  have hS := dist_pos.mpr (out j)
  have small : (x - A.z j) ^ 2 < (x / y * (y - A.z j)) ^ 2 :=
    lt_of_not_ge fun ge => bad.not_ge (RidgeRayMass.far hr T sg hR hS ge (diff A j x y))
  obtain ⟨up,mean,le⟩ := inside hx xy small
  refine ⟨j,mem_rest.mpr ⟨ji,jl⟩,nz,(A.mem_side _).mpr up,mean,lt_of_not_ge ?_⟩
  intro low
  exact bad.not_ge (RidgeRayMass.central hr T sg hR hS (by rw [dist_sq]; linarith)
    (by rw [dist_sq]; linarith))

/-- No pair on the same bisector ray with an axial near pole. All other
positive sites can be anywhere on the closed opposite side. -/
theorem exclude (s : Single p q i l k v e b) (equidistant : dist (p k) (p i) = dist (p k) (p l))
    (hx : 0 < x) (xy : x < y) (h : Maximum p q v b (A.axis x))
    (h' : Maximum p q v b (A.axis y)) : False := by
  have sg := (straddle A s equidistant hx xy h h').2.2.2
  obtain ⟨j,hj,_,up,_,large⟩ := witness A (fun j ji jl => (s.pos j ji jl).le) hx xy sg.le h h'
  obtain ⟨ji,jl⟩ := mem_rest.mp hj
  have eq : j = k := by_contra fun ne => (s.far j ji jl ne).not_gt up
  rw [eq,B,A.site k equidistant,dist_self,zero_pow (by decide : 2 ≠ 0)] at large
  exact large.not_ge (by positivity)

/-- Global uniqueness among all the maxima on the given bisector ray. -/
theorem unique (s : Single p q i l k v e b) (equidistant : dist (p k) (p i) = dist (p k) (p l)) :
    (peaks p q i l v e b).Subsingleton := by
  let A := axes s.toFrame
  intro X hx Y hy
  have ex := A.on_axis hx.2.1.2.1 (A.offset_zero hx.2.2)
  have ey := A.on_axis hy.2.1.2.1 (A.offset_zero hy.2.2)
  have mx : Maximum p q v b (A.axis (A.height X)) := by rw [ex]; exact hx.2.1
  have my : Maximum p q v b (A.axis (A.height Y)) := by rw [ey]; exact hy.2.1
  rcases lt_trichotomy (A.height X) (A.height Y) with lt | eq | gt
  · exact (exclude A s equidistant ((A.mem_side X).mp hx.1) lt mx my).elim
  · exact ex.symm.trans ((congrArg A.axis eq).trans ey)
  exact (exclude A s equidistant ((A.mem_side Y).mp hy.1) gt my mx).elim

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayUnique
