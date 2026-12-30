import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Cube

/-! # The largest edge scales occur at the closest weak site -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Moments

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

namespace PathTest

open Sheet Lift Electrostatics

variable {n : ℕ} {p : Fin n → Space} {i o j : Fin n} {e : Equiv.Perm (Fin n)}
  {B : ℝ} (d : Fin n → ℕ)

def Closest (p : Fin n → Space) (o i : Fin n) :=
  i ≠ o ∧ ∀ l, l ≠ o → dist (p i) (p o) ≤ dist (p l) (p o)

private theorem compare (hp : Function.Injective p) (near : Closest p o i) (hn : 2 ≤ n)
    (inc : Incident e i j) {l : Fin n} (ne : l ≠ o) :
    ∀ᶠ k in atTop, weight p l o e k j ≤ weight p i o e k j := by
  by_cases join : Incident e l j
  · refine Eventually.of_forall fun k => ?_
    rw [incident_weight p o hn join,incident_weight p o hn inc]
    have pos : 0 < dist (p i) (p o) := dist_pos.mpr (hp.ne near.1)
    gcongr
    exact near.2 l ne
  have left : j ≠ e.symm l := fun eq => join (.inl (e.apply_eq_iff_eq_symm_apply.mpr eq))
  have right : j ≠ (finRotate n).symm (e.symm l) := fun eq => join
    (.inr (e.apply_eq_iff_eq_symm_apply.mpr ((finRotate n).apply_eq_iff_eq_symm_apply.mpr eq)))
  have a := dist_pos.mpr (hp.ne (edge_ne hn e j))
  have b := dist_pos.mpr (hp.ne near.1)
  have pow : Tendsto (fun k : ℕ => (k:ℝ)^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have grow := pow.atTop_mul_const (show 0 <
    dist (p (e j)) (p (e (finRotate n j))) / dist (p i) (p o) / 2 by positivity)
  filter_upwards [grow.eventually (eventually_ge_atTop (weight p l o e 1 j))] with k hk
  rwa [incident_weight p o hn inc,away p l o e left right]

private theorem all_scales (gp : General p) (o : Fin n) (hn : 2 ≤ n) (e : Equiv.Perm (Fin n))
    (j : Fin n) (big : 1 < B) :
    ∀ᶠ k in atTop, ∀ z, system p (input d o k) z = 0 → RealPosition z →
      ∃ l, l ≠ o ∧ |(edge e (radii z) j).re| ≤ B * weight p l o e k j := by
  have localize (u) (l : Fin n) (ne : l ≠ o) :
      ∀ᶠ k in atTop, ∀ y ∈ Metric.closedBall (p l) (1 / width k),
        Equilibrium p (charges (ray d o k) u) y →
        |(edge e (radii (signed p u y)) j).re| ≤ B * weight p l o e k j := by
    obtain ⟨z,_,lim,eq⟩ := cube d gp.injective ne hn e u
    have parity_one : |parity e u j| = 1 := by simpa [character] using abs_char e {j} u
    have v := (lim j).abs
    rw [parity_one] at v
    filter_upwards [eq,v.eventually (ge_mem_nhds big),eventually_gt_atTop 0] with k same hk pk
    intro y hy root
    have w := weight_pos gp.injective ne hn pk e j
    rw [same y hy root]
    rwa [abs_div,abs_of_pos w,div_le_iff₀ w] at hk
  filter_upwards [ray_full d gp o,eventually_all.mpr (dominant_signs d gp.injective o),
    eventually_all.mpr fun u => eventually_all.mpr fun l => eventually_all.mpr (localize u l)]
    with k full dom atSite
  intro z root real
  obtain ⟨u,y,rfl⟩ := lift_of_real root real
  have hy := ((signed_iff (q := ray d o k)).mp (full.simple _ root)).1
  obtain ⟨l,ne,h⟩ := (dom u).localize hy
  exact ⟨l,ne,atSite u l ne y h hy⟩

theorem Closest.edge_bound (gp : General p) (near : Closest p o i) (hn : 2 ≤ n)
    (inc : Incident e i j) (big : 1 < B) :
    ∀ᶠ k in atTop, ∀ z, system p (input d o k) z = 0 → RealPosition z →
      |(edge e (radii z) j).re| ≤ B * weight p i o e k j := by
  filter_upwards [all_scales d gp o hn e j big,eventually_all.mpr fun l : Fin n =>
    eventually_all.mpr (compare gp.injective near hn inc (l := l))] with k all cmp
  intro z root real
  obtain ⟨l,ne,bnd⟩ := all z root real
  exact bnd.trans (mul_le_mul_of_nonneg_left (cmp l ne) (zero_le_one.trans big.le))

end PathTest

end
end Max.Hypotheses.PolyMax.ComplexDegree.Moments
