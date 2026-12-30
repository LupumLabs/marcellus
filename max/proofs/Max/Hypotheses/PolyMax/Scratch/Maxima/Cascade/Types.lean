import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Limit
import Max.Hypotheses.PolyMax.Offplane.Field

/-! # The two signs at the planar roots and the off-plane roots

We use the spatial field determinant. The field is the negative potential
gradient. A negative spatial determinant is the two-negative-eigenvalue
orientation of the potential Hessian. A crest also requires nonpositive
total weight. Off the site plane that weight vanishes exactly.

The reusable saddle condition is open in the weight and determinant.
For field eigenvalues μ, −τ on the plane, with 0 < τ < μ, the normal
eigenvalue W is τ − μ. Its smallness test is precisely 4τ < μ.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Types

open Electrostatics Challenge Filter Topology Offplane Scale Limit Split
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {s a z : Space} {c t : ℝ}
variable {v x : Space} {b W d : ℝ}

def Crest (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : Prop :=
  x ∈ Lone.light p q ∧ (linear p q x).det < 0

/-- A negative weight equilibrium of the opposite orientation with a
quantitative bound on the small principal curvature. -/
def Small (W d : ℝ) : Prop := W < 0 ∧ 0 < d ∧ 9*d < 4*(-W)^3

def Saddle (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : Prop :=
  Equilibrium p q x ∧ Small (mass p q x) (linear p q x).det

theorem weight_zero (level : ∀ j, ⟪v,p j⟫ = b) (off : ⟪v,x⟫ ≠ b)
    (root : Equilibrium p q x) : mass p q x = 0 :=
  ((Offplane.equilibrium_iff level off).mp (mem_iff.mpr root)).1

theorem in_plane (level : ∀ j, ⟪v,p j⟫ = b) (root : Equilibrium p q x)
    (neg : mass p q x < 0) : ⟪v,x⟫ = b :=
  by_contra fun off => neg.ne (weight_zero level off root)

/-- At negative weight, testing the spatial orientation suffices. -/
theorem maximum_iff (unit : ‖v‖ = 1) (level : ∀ j, ⟪v,p j⟫ = b) :
    Peak.Maximum p q v b x ↔
      Equilibrium p q x ∧ mass p q x < 0 ∧ (linear p q x).det < 0 := by
  constructor
  · intro h
    have root := mem_iff.mp h.crit
    obtain ⟨m,d⟩ := (crest_iff unit level h.plane root.1).mp h.down
    exact ⟨root,m,(det_field unit level h.plane root.1).trans_lt (mul_neg_of_neg_of_pos m d)⟩
  rintro ⟨root,m,d⟩
  have on := in_plane level root m
  apply Peak.maximum unit level on (mem_iff.mpr root)
  apply (crest_iff unit level on root.1).mpr
  unfold linear at d
  rw [det_field unit level on root.1] at d
  exact ⟨m,pos_of_mul_neg_right d m.le⟩

theorem of_maximum (unit : ‖v‖ = 1) (level : ∀ j, ⟪v,p j⟫ = b)
    (m : Peak.Maximum p q v b x) : Crest p q x := by
  obtain ⟨_,hm,hd⟩ := (maximum_iff unit level).mp m
  exact ⟨⟨m.crit,hm.le⟩,hd⟩

theorem of_spatial (level : ∀ j, ⟪v,p j⟫ = b) (off : ⟪v,x⟫ ≠ b)
    (root : Equilibrium p q x) (neg : (linear p q x).det < 0) : Crest p q x :=
  ⟨⟨mem_iff.mpr root, (weight_zero level off root).le⟩,neg⟩

theorem distinct (saddle : Saddle p q s) (peak : Crest p q x) : s ≠ x :=
  fun e => saddle.2.2.1.not_ge (e.symm ▸ peak.2.le)

theorem regular_crest (h : Crest p q x) : Nondegenerate p q x :=
  ⟨mem_iff.mp h.1.1, bijective h.2.ne⟩

theorem regular_saddle (h : Saddle p q x) : Nondegenerate p q x :=
  ⟨h.1, bijective h.2.2.1.ne'⟩

theorem ratio {μ τ : ℝ} (pl : 0 < τ) (lt : τ < μ) :
    Small (τ-μ) (μ * τ * (μ-τ)) ↔ 4*τ < μ := by
  have p := pl.trans lt
  have factor : 4*(-(τ-μ))^3 - 9 * (μ * τ * (μ-τ)) =
      (μ-τ) * (4*μ-τ) * (μ-4*τ) := by ring
  have hp : 0 < (μ-τ) * (4*μ-τ) := mul_pos (sub_pos.mpr lt) (by linarith)
  have d := mul_pos (mul_pos p pl) (sub_pos.mpr lt)
  unfold Small
  rw [and_iff_right (sub_neg.mpr lt), and_iff_right d, ← sub_pos, factor,
    mul_pos_iff_of_pos_left hp, sub_pos]

theorem near_small {α : Type*} {l : Filter α} {m a : α → ℝ}
    (hm : Tendsto m l (𝓝 W)) (hd : Tendsto a l (𝓝 d)) (h : Small W d) :
    ∀ᶠ x in l, Small (m x) (a x) := by
  have dif := ((hm.neg.pow 3).const_mul 4).sub (hd.const_mul 9)
  filter_upwards [hm.eventually (gt_mem_nhds h.1),hd.eventually (lt_mem_nhds h.2.1),
    dif.eventually (lt_mem_nhds (sub_pos.mpr h.2.2))] with x l r cmp
  exact ⟨l,r,sub_pos.mp cmp⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Types
