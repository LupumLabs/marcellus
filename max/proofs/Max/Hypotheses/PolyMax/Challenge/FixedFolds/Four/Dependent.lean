import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Incidence
import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Axial
import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Reflect
import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Bisector

/-! # Excluding exceptional sites on a generic path -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four


set_option autoImplicit false
section

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace
noncomputable section

variable {p : Fin 4 → Space} {q : Fin 4 → ℝ} {x y v w X Y : Space}
  {s : Set (Fin 4 × Fin 3)}

private theorem metric (x : Space) {i j k : Fin 4}
    (h : ‖(x-p k)-(x-p i)‖ = ‖(x-p k)-(x-p j)‖) :
    dist (p i) (p k) = dist (p j) (p k) := by
  simpa only [dist_eq_norm,sub_sub_sub_cancel_left] using h

theorem dependent (hs : 11 ≤ s.ncard)
    (ind : AlgebraicIndependent ℚ (fun i : s => p i.val.1 i.val.2))
    (aff : AffineIndependent ℝ p) (hq : ∀ i, q i ≠ 0) (left : Equilibrium p q x)
    (right : Equilibrium p q y) (nv : v ≠ 0) (nw : w ≠ 0)
    (loc : ∀ i, Site (x-y) v w (x-p i) (y-p i))
    (exc : Exceptional (x-y) v w X Y) : False := by
  let e := x-y
  have out : w ∉ ℝ ∙ e := by
    intro sw
    have sv := exc.mem (Submodule.mem_span_singleton_self e) sw
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp sv
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp sw
    exact axial aff nv nw ⟨a,ha.symm⟩ ⟨b,hb.symm⟩ loc
  have dim := dimension exc.ne out
  obtain ⟨i,j,ij,di,dj⟩ := two_inside aff hq left right exc out loc
  obtain ⟨a,b,ab,oa,ob⟩ := two_outside aff hq left dim
  have mi := exc.inside out (loc i) di
  have mj := exc.inside out (loc j) dj
  have ai : a ≠ i := fun h => oa (h.symm ▸ mi)
  have aj : a ≠ j := fun h => oa (h.symm ▸ mj)
  have bi : b ≠ i := fun h => ob (h.symm ▸ mi)
  have bj : b ≠ j := fun h => ob (h.symm ▸ mj)
  have ea := exc.outside (loc a) oa
  have eb := exc.outside (loc b) ob
  have ra := (exc.equal out ea).1
  have rb := (exc.equal out eb).1
  by_cases one : r X Y = 1
  · have eq : ratio X Y = 1 := (Odd.strictMono_pow (by decide : Odd 3)).injective
      (one.trans (one_pow 3).symm)
    have no : ‖x-p i‖ ≠ ‖y-p i‖ := fun t => di
      (((Exceptional.norm_iff (loc i)).mpr t).trans one.symm)
    have first := first_mem e w
    have last := last_mem e w
    have refl := reflect dim first (exc.mem first last) last nv (exc.symmetry eq) mi mj
      (loc i) (loc j) (fun z => ij (aff.injective (sub_right_inj.mp z))) no
    have fixed (u) (h : r (x-p u) (y-p u) = r X Y) :
        ‖x-p u‖ = ‖(x-p u)-e‖ := by
      rw [show (x-p u)-e = y-p u by unfold e; abel]
      exact (Exceptional.norm_iff (loc u)).mp (h.trans one)
    exact Gram.asymmetric hs ind aff.injective ij ai.symm bi.symm aj.symm bj.symm ab
      (metric x (refl _ (fixed a ra))) (metric x (refl _ (fixed b rb)))
  have da : r (x-p i) (y-p i) ≠ r (x-p a) (y-p a) := by rw [ra]; exact di
  have nz := ea.nonzero out nw (loc i) da
  have bis {z} (hz : z ∈ plane (x-y) w) := ea.bisector out nz (by rwa [ra]) eb hz
  exact Gram.asymmetric hs ind aff.injective ab ai aj bi bj ij
    (metric x (bis mi)) (metric x (bis mj))

end
end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four
