import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Planar
import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Eliminate

/-! # The two-dipole equation in five Gram parameters -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four


set_option autoImplicit false
section

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace
noncomputable section

def ratio (X Y : Space) := ‖X‖ / ‖Y‖
def r (X Y : Space) := (ratio X Y)^3
def u (e v X : Space) := 3 * ‖e‖^2 * ⟪X,v⟫ / ‖X‖^2
def k (e w X Y : Space) := r X Y * u e w Y
def h (e v w X Y : Space) := u e v X - k e w X Y
def pin (e v : Space) := ‖e‖^2 * ‖v‖^2
def both (e v w : Space) := ‖e‖^2 * ⟪v,w⟫

structure Site (e v w X Y : Space) : Prop where
  offset : X-Y = e
  ne : e ≠ 0
  nx : X ≠ 0
  ny : Y ≠ 0
  eq : tidal v X = tidal w Y

namespace Site

variable {e v w X Y : Space} (s : Site e v w X Y)
include s

theorem flip : Site (-e) w v Y X :=
  ⟨by rw [← s.offset,neg_sub],neg_ne_zero.mpr s.ne,s.ny,s.nx,s.eq.symm⟩

theorem pos : 0 < ratio X Y := div_pos (norm_pos_iff.mpr s.nx) (norm_pos_iff.mpr s.ny)

theorem rp : 0 < r X Y := pow_pos s.pos _

theorem flip_h : h (-e) w v Y X = -h e v w X Y / r X Y := by
  have nx := norm_ne_zero_iff.mpr s.nx
  have ny := norm_ne_zero_iff.mpr s.ny
  simp only [h,k,u,r,ratio,norm_neg]
  field_simp
  ring

theorem link :
    u e v X • X - k e w X Y • Y = ‖e‖^2 • v - (‖e‖^2 * r X Y) • w := by
  have nx := norm_ne_zero_iff.mpr s.nx
  have ny := norm_ne_zero_iff.mpr s.ny
  have eq := s.eq
  rw [tidal_eq,tidal_eq] at eq
  have g : u e v X • X - k e w X Y • Y - (‖e‖^2 • v - (‖e‖^2 * r X Y) • w) =
      (-‖e‖^2 * ‖X‖^3) • (((1 / ‖X‖^3) • v - (3 * ⟪X,v⟫ / ‖X‖^5) • X) -
      ((1 / ‖Y‖^3) • w - (3 * ⟪Y,w⟫ / ‖Y‖^5) • Y)) := by
    unfold u k
    unfold u r ratio
    match_scalars <;> field_simp
  rw [eq,sub_self,smul_zero] at g
  exact sub_eq_zero.mp g

theorem left :
    h e v w X Y • X =
      ‖e‖^2 • v - (‖e‖^2 * r X Y) • w - k e w X Y • e := by
  rw [← s.link,h]
  linear_combination (norm := module) -k e w X Y • s.offset

theorem right :
    h e v w X Y • Y =
      ‖e‖^2 • v - (‖e‖^2 * r X Y) • w - u e v X • e := by
  rw [← s.link,h]
  linear_combination (norm := module) -u e v X • s.offset

end Site

end
end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four
