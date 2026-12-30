import Max.Hypotheses.PolyMax.Scratch.Diagonal.InertiaIndex
import Max.Hypotheses.PolyMax.Scratch.Diagonal.InertiaCauchy
import Max.Hypotheses.PolyMax.Scratch.Diagonal.InertiaFormula

/-! # Strict signs on the two reflection subspaces

Taking equal coefficients at reflected points leaves a sum of two
positive Cauchy forms. Opposite coefficients leave a strictly negative
Cauchy form after a nonvanishing diagonal rescaling. All signs here
are relative to the nonzero common coefficient.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.InertiaParity

open Finset InertiaCircle InertiaFormula InertiaIndex
set_option autoImplicit false
noncomputable section

variable {J : Type*}

def lift (t : ℝ) : (J → ℝ) →ₗ[ℝ] (J × Bool → ℝ) where
  toFun v a := if a.2 then v a.1 else t*v a.1
  map_add' v w := by ext a; simp; split <;> ring
  map_smul' k v := by ext a; simp; split <;> ring

theorem lift_inj (t : ℝ) : Function.Injective (lift (J := J) t) := by
  intro u v e
  exact funext fun i => congrFun e (i,true)

def pair (r : J → Radius) (i : J × Bool) : Branch := (r i.1,i.2)

theorem pair_inj {r : J → Radius} (inj : Function.Injective r) :
    Function.Injective (pair r) := by
  intro i j h
  exact Prod.ext (inj (congrArg Prod.fst h)) (congrArg (fun z : Branch => z.2) h)

def principal (r : J → Radius) (w : ℝ) (i j : J × Bool) :=
  w * core (pair r i) (pair r j)

def radii (r : J → Radius) (i : J) := (r i).val
def tilt (r : J → Radius) (v : J → ℝ) (i : J) := v i * b (r i) / (r i).val^2

variable [Fintype J]

theorem even (r : J → Radius) (w : ℝ) (v : J → ℝ) :
    form (principal r w) (lift 1 v) =
      4*w*(InertiaCauchy.form (radii r) v +
        2*InertiaCauchy.form (radii r) (fun i => v i / (r i).val)) := by
  simp only [form,InertiaCauchy.form,Fintype.sum_prod_type,Fintype.sum_bool,
    mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp [lift,principal,core,pair,rad,ordinate,radii,div_eq_mul_inv,mul_inv_rev]
  ring

theorem odd (r : J → Radius) (w : ℝ) (v : J → ℝ) :
    form (principal r w) (lift (-1) v) =
      -8*w*InertiaCauchy.form (radii r) (tilt r v) := by
  simp only [form,InertiaCauchy.form,Fintype.sum_prod_type,Fintype.sum_bool,
    mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp [lift,principal,core,pair,rad,ordinate,radii,tilt,div_eq_mul_inv,mul_inv_rev]
  ring

theorem strict {r : J → Radius} (inj : Function.Injective r) {w : ℝ}
    (hw : 0 < w) {v : J → ℝ} (nz : v ≠ 0) :
    0 < form (principal r w) (lift 1 v) ∧ form (principal r w) (lift (-1) v) < 0 := by
  have ir : Function.Injective (radii r) := fun _ _ h => inj (Subtype.ext h)
  have pos (i : J) : 0 < radii r i := (r i).property.1
  have ne : tilt r v ≠ 0 := by
    intro z
    apply nz
    funext i
    have := (r i).property.1
    have h : v i * b (r i) / (r i).val^2 = 0 := congrFun z i
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right (by positivity))).resolve_right
      (b_pos (r i)).ne'
  rw [even,odd]
  constructor
  · exact mul_pos (by positivity) (add_pos_of_pos_of_nonneg (InertiaCauchy.positive ir pos nz)
      (mul_nonneg (by norm_num) (InertiaCauchy.nonneg ir pos _)))
  exact mul_neg_of_neg_of_pos (by linarith) (InertiaCauchy.positive ir pos ne)

theorem neg (r : J → Radius) (w : ℝ) (u : J × Bool → ℝ) :
    form (principal r (-w)) u = -form (principal r w) u := by
  simp only [form,principal,neg_mul,mul_neg,sum_neg_distrib]

theorem directions {r : J → Radius} (inj : Function.Injective r) {w : ℝ}
    (hw : w ≠ 0) :
    ∃ c d : ℝ, (∀ v ≠ 0, 0 < form (principal r w) (lift c v)) ∧
      (∀ v ≠ 0, form (principal r w) (lift d v) < 0) := by
  rcases lt_or_gt_of_ne hw with h|h
  · have f {u : J → ℝ} (hu : u ≠ 0) := strict inj (neg_pos.mpr h) hu
    refine ⟨-1,1,?_,?_⟩
    · intro v hv
      have g := (f hv).2
      rw [neg] at g
      exact neg_neg_iff_pos.mp g
    intro v hv
    have g := (f hv).1
    rw [neg] at g
    exact neg_pos.mp g
  exact ⟨1,-1,fun _ hv => (strict inj h hv).1,fun _ hv => (strict inj h hv).2⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.InertiaParity
