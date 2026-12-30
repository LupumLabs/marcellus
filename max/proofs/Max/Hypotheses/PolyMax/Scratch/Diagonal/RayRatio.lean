import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayEstimate

/-! # Bounded ratios of affine coordinates

A scalar observation reads N(x−b)/D(x−c). Any point with a nonzero
denominator on the same level lies in the affine tangent plane through
the first point. Two such readings with independent derivatives therefore
cut out a line. No genericity in either centre is needed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRatio

open RaySurface RayVolume Set Filter Topology Module
set_option autoImplicit false
noncomputable section

structure Frac where
  N : Space →L[ℝ] ℝ
  D : Space →L[ℝ] ℝ
  b : Space
  c : Space

def num (r : Frac) (x : Space) := r.N (x-r.b)
def den (r : Frac) (x : Space) := r.D (x-r.c)
def read (r : Frac) (x : Space) := num r x / den r x
def Valid (r : Frac) (x : Space) := den r x ≠ 0 ∧ |read r x| ≤ 1

variable {r : Frac} {x y : Space}

theorem continuous_den (r : Frac) : Continuous (den r) := by unfold den; fun_prop

theorem measurable (r : Frac) : MeasurableSet {x | Valid r x} := by
  have m : Measurable (read r) := by unfold read num den; fun_prop
  exact ((continuous_den r).measurable (measurableSet_singleton 0).compl).inter
    (measurableSet_le (by simpa only [Real.norm_eq_abs] using m.norm) measurable_const)

theorem smooth (h : den r x ≠ 0) : ContDiffAt ℝ 1 (read r) x := by
  exact (r.N.contDiff.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const)).div
    (r.D.contDiff.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const)) h

theorem differential (h : den r x ≠ 0) (v : Space) :
    den r x * fderiv ℝ (read r) x v = r.N v - read r x * r.D v := by
  have a : HasFDerivAt (num r) r.N x :=
    r.N.hasFDerivAt.comp x ((hasFDerivAt_id _).sub_const r.b)
  have b : HasFDerivAt (den r) r.D x :=
    r.D.hasFDerivAt.comp x ((hasFDerivAt_id _).sub_const r.c)
  have eq : num r =ᶠ[𝓝 x] fun y => den r y * read r y := by
    filter_upwards [b.continuousAt.eventually_ne h] with y hy
    rw [read,mul_div_cancel₀ _ hy]
  have product := b.fun_mul ((smooth h).differentiableAt one_ne_zero).hasFDerivAt
  have d := a.unique (product.congr_of_eventuallyEq eq)
  have e := DFunLike.congr_fun d v
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul] at e
  linarith only [e]

theorem chord (hx : den r x ≠ 0) (hy : den r y ≠ 0) (h : read r y = read r x) :
    fderiv ℝ (read r) x (y-x) = 0 := by
  apply (mul_eq_zero.mp (show den r x * _ = 0 from ?_)).resolve_left hx
  rw [differential hx]
  have eq (z) (nz : den r z ≠ 0) : r.N (z-r.b) = read r z * r.D (z-r.c) :=
    (div_mul_cancel₀ _ nz).symm
  have e := eq y hy
  rw [h] at e
  rw [show r.N (y-x) = r.N (y-r.b) - r.N (x-r.b) by rw [← map_sub,sub_sub_sub_cancel_right],
    show r.D (y-x) = r.D (y-r.c) - r.D (x-r.c) by rw [← map_sub,sub_sub_sub_cancel_right],
    e,eq x hx,mul_sub,sub_self]

abbrev Test := Frac × Frac

def probe (R : Test) (x : Space) : Plane := (read R.1 x,read R.2 x)

def Legal (R : Test) (x : Space) := Valid R.1 x ∧ Valid R.2 x

variable {R : Test}

theorem measurable_legal (R : Test) : MeasurableSet {x | Legal R x} :=
  (measurable R.1).inter (measurable R.2)

theorem regular (h : Legal R x) : ContDiffAt ℝ 1 (probe R) x :=
  (smooth h.1.1).prodMk (smooth h.2.1)

theorem fiber (hx : Legal R x) (hy : Legal R y) (h : probe R y = probe R x) :
    fderiv ℝ (probe R) x (y-x) = 0 := by
  have d := ((smooth hx.1.1).differentiableAt one_ne_zero).hasFDerivAt.prodMk
    ((smooth hx.2.1).differentiableAt one_ne_zero).hasFDerivAt
  rw [show fderiv ℝ (probe R) x = _ from d.fderiv]
  exact Prod.ext (chord hx.1.1 hy.1.1 (congrArg Prod.fst h))
    (chord hx.2.1 hy.2.1 (congrArg Prod.snd h))

theorem line (hx : Legal R x) (onto : Function.Surjective (fderiv ℝ (probe R) x)) :
    ∃ w : Space, w ≠ 0 ∧ ∀ y, Legal R y → probe R y = probe R x →
      ∃ t : ℝ, x + t • w = y := by
  let D := (fderiv ℝ (probe R) x).toLinearMap
  have rank := D.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (show Function.Surjective D from onto),
    finrank_top,show finrank ℝ Plane = 2 by simp [Plane,finrank_prod],
    show finrank ℝ Space = 3 by simp [Space]] at rank
  obtain ⟨v,nz,all⟩ := finrank_eq_one_iff'.mp
    (show finrank ℝ (LinearMap.ker D) = 1 by omega)
  refine ⟨v.val,fun eq => nz (Subtype.ext eq),?_⟩
  intro y hy same
  obtain ⟨t,eq⟩ := all ⟨y-x,fiber hx hy same⟩
  have e : t • v.val = y-x := congrArg Subtype.val eq
  exact ⟨t,by rw [e,add_sub_cancel]⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRatio
