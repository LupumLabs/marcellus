import Max.Hypotheses.PolyMax.Scratch.SignSpread.InfinityJet
import Max.Hypotheses.PolyMax.Scratch.SignSpread.Window
import Max.Hypotheses.PolyMax.Scratch.SignSpread.Obstacle

/-! # At most one starting point can be lost at infinity

Inversion is centered at the reversed site, which the regular trajectory
avoids. This keeps the dipole about that site fixed throughout the
reversal. At the unique neutral time a nonzero dipole gives local
uniqueness in inverted coordinates, even from opposite sides in time.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.InfinityCap

open Set Topology Filter Electrostatics Transport Component Graph Obstacle Escape

set_option autoImplicit false
noncomputable section

open EuclideanGeometry Conditioned.Exterior InfinityJet

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n} {x y : Space}
  {t s : unitInterval}

def sites (p : Fin n → Space) (i : Fin n) := fun j => p j - p i

def moment (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) := ∑ j, q j • sites p i j

theorem fixed (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (t : unitInterval) :
    moment p (move q i t) i = moment p q i := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases eq : j = i
  · subst j
    simp [sites]
  rw [move,Function.update_of_ne eq]

theorem unique (active : q i ≠ 0) (a : (∑ j, move q i t j) = 0)
    (b : (∑ j, move q i s j) = 0) : t = s := by
  have eq := a.trans b.symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (move q i s) (Finset.mem_univ i)] at eq
  have same : ∑ j ∈ Finset.univ.erase i, move q i t j =
      ∑ j ∈ Finset.univ.erase i, move q i s j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [move,Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [same,add_left_inj,move,move,Function.update_self,Function.update_self] at eq
  exact Subtype.ext (by linarith [mul_right_cancel₀ active eq])

def observe (z : solutions p (move q i)) := inversion 0 1 (z.val.2 - p i)

theorem translate (h : Equilibrium p q x) (i : Fin n) :
    field (sites p i) q (x - p i) = 0 := by
  simpa [field,weight,sites,dist_sub_right] using
    (show field p q x = 0 from h.2)

theorem single (nz : moment p q i ≠ 0) (zero : (∑ j, move q i t j) = 0) :
    Window.Single time (observe (p := p) (q := q) (i := i)) t := by
  have nonzero : moment p (move q i t) i ≠ 0 := by rwa [fixed]
  obtain ⟨e,bij⟩ := InfinityJet.bijective (q := move q i t) (p := sites p i) nonzero
  refine Window.implicit (F := InfinityJet.total (sites p i) e)
    (continuous q i).continuousAt (differential _ _ _) (InfinityJet.neutral zero) bij ?_
  filter_upwards with v
  rintro u rfl
  have h : Nondegenerate p (move q i (time u)) u.val.2 := u.property
  exact transformed_zero e (norm_pos_iff.mpr (sub_ne_zero.mpr (h.1.1 i))) (translate h.1 i)

theorem touch (h : Nondegenerate p q x) (far : Far (arc h i) t) :
    Window.Touch time observe (base h i) t := by
  rw [Window.Touch,mem_closure_iff_frequently]
  intro no
  obtain ⟨U,u,W,w,sub⟩ := mem_nhds_prod_iff.mp no
  obtain ⟨r,pos,ball⟩ := Metric.mem_nhds_iff.mp w
  obtain ⟨s,⟨y,⟨z,hz,eq⟩,big⟩,hs⟩ :=
    ((far (1/r + ‖p i‖)).and_eventually (eventually_mem_set.mpr u)).exists
  have lower : 1/r < ‖y - p i‖ := by linarith [norm_sub_norm_le y (p i)]
  have small : inversion 0 1 (y - p i) ∈ W := by
    apply ball
    rw [Metric.mem_ball,dist_zero_right,inversion_norm]
    exact (div_lt_iff₀ ((by positivity : 0 < 1/r).trans lower)).mpr
      (by rw [mul_comm]; exact (div_lt_iff₀ pos).mp lower)
  exact sub (show (s,inversion 0 1 (y - p i)) ∈ U ×ˢ W from ⟨hs,small⟩)
    ⟨z,hz,by simp [time,observe,eq]⟩

theorem one (active : q i ≠ 0) (nz : moment p q i ≠ 0)
    {hx : Nondegenerate p q x} {hy : Nondegenerate p q y}
    (a : Infinity hx i) (b : Infinity hy i) : x = y := by
  obtain ⟨t,zero,far⟩ := a
  obtain ⟨s,zero',far'⟩ := b
  have eq := unique active zero zero'
  subst s
  have c : Continuous (observe (p := p) (q := q) (i := i)) := by
    refine continuous_const.inversion continuous_const
      (continuous_subtype_val.snd.sub continuous_const) ?_
    intro z
    have reg : Nondegenerate p (move q i (time z)) z.val.2 := z.property
    exact sub_ne_zero.mpr (reg.1.1 i)
  have separate : ∀ u v : solutions p (move q i), time u = time v →
      observe u = observe v → u = v := by
    intro u v first second
    exact Subtype.ext (Prod.ext first (sub_left_inj.mp (inversion_injective _ one_ne_zero second)))
  have same := Window.one (chart (p := p) (continuous q i)) c separate (single nz zero)
    rfl rfl (touch hx far) (touch hy far')
  exact congrArg (fun z => z.val.2) same

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.InfinityCap
