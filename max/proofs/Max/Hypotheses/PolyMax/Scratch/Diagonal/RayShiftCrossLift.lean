import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftCrossScale
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyTrap

/-! # A full compact regular lift under the local inverse bound

Confine the component issuing from the selected zero by the field
on its surrounding sphere. Closedness uses only the local pole
clearance and derivative gain. Coincident and inactive labels away
from the ball are allowed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftCrossLift

open Electrostatics Conditioned Resolution.SplitScale RayShiftCrossScale
open RayChart RayTube RayTrace Level Metric Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x y c : Space} {t : unitInterval}

theorem regular (act : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i) (g : Gain p q x L)
    (near : dist x y ≤ reach p x L) : Function.Bijective (fderiv ℝ (field p q) y) := by
  have inj : Function.Injective (fderiv ℝ (field p q) y) := by
    intro v w eq
    have le := Resolution.SplitGain.nearby act off g near (v-w)
    rw [map_sub,eq,sub_self,norm_zero,mul_zero] at le
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right le (slope_pos act off)))
  exact ⟨inj,(LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (field p q) y).toLinearMap)).mp inj⟩

theorem bound (act : ∃ i, q i ≠ 0) (root : Equilibrium p q x) (g : Gain p q x L)
    (near : dist x y ≤ reach p x L) (eq : field p q y = path c t) :
    slope p q x * dist x y ≤ 2 * 2^L * ‖c‖ := by
  have le := JointWeakDeleteGain.lower act root g
    (show dist x y ≤ 2 * reach p x L by linarith [reach_pos root.1 L])
  rw [eq,path,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1] at le
  exact le.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg c) t.property.2) (by positivity))

variable {R : ℝ}

omit [NeZero n] in
theorem trap (rp : 0 < R) (edge : ∀ z, dist x z = R → ∀ u, field p q z ≠ path c u)
    (hit : (t,y) ∈ route p q x c) : dist x y < R := by
  have base := connectedComponentIn_nonempty_iff.mp
    (show (route p q x c).Nonempty from ⟨_,hit⟩)
  let a : locus p q (path c) := ⟨(0,x),base⟩
  have eq : route p q x c = RayEnd.arc a := connectedComponentIn_eq_image base
  rw [eq] at hit
  obtain ⟨b,hb,e⟩ := hit
  by_contra! far
  have out : R ≤ dist (point b) x := by
    rw [show point b = y from congrArg Prod.snd e,dist_comm]
    exact far
  obtain ⟨z,_,hz⟩ := RayCopyTrap.before (a := a) (time_cont c) rfl hb
    (mem_ball_self rp) out
  exact edge (point z) ((dist_comm _ _).trans (mem_sphere.mp hz)) _ (reg z).value

omit [NeZero n] in
theorem closed (inside : ∀ t z, (t,z) ∈ route p q x c → dist x z < R)
    (legal : ∀ z, dist x z ≤ R → (∀ i, z ≠ p i) ∧ Function.Bijective (fderiv ℝ (field p q) z)) :
    IsCompact (route p q x c) := by
  have sub : route p q x c ⊆ univ ×ˢ closedBall x R := by
    rintro ⟨t,y⟩ hit
    exact ⟨mem_univ _,mem_closedBall.mpr
      ((dist_comm _ _).trans_le (inside _ _ hit).le)⟩
  have cp := (isCompact_univ (X := unitInterval)).prod (isCompact_closedBall x R)
  refine cp.of_isClosed_subset ?_ sub
  rw [← closure_subset_iff_isClosed]
  rintro ⟨t,y⟩ lim
  have near : dist x y ≤ R :=
    (dist_comm _ _).trans_le (mem_closedBall.mp ((closure_minimal sub cp.isClosed lim).2))
  obtain ⟨off,bij⟩ := legal y near
  have val : field p q y = path c t := by
    have ct : ContinuousAt (fun z : unitInterval × Space => field p q z.2) (t,y) :=
      (hasStrictFDerivAt_field (q := q) off).continuousAt.comp (f := Prod.snd)
        (x := (t,y)) continuousAt_snd
    by_contra ne
    have bad := (ct.ne_iff_eventually_ne ((time_cont c).comp continuous_fst).continuousAt).mp ne
    obtain ⟨z,hz,e⟩ := ((mem_closure_iff_frequently.mp lim).and_eventually bad).exists
    have live : z ∈ locus p q (path c) := connectedComponentIn_subset _ _ hz
    exact e (show Regular p q (path c z.1) z.2 from live).value
  let z : locus p q (path c) := ⟨(t,y),off,val,bij⟩
  have base := connectedComponentIn_nonempty_iff.mp
    (show (route p q x c).Nonempty from closure_nonempty_iff.mp ⟨_,lim⟩)
  rw [route,connectedComponentIn_eq_image base] at lim ⊢
  exact ⟨z,(IsInducing.subtypeVal.isClosed_iff'.mp isClosed_connectedComponent) z lim,rfl⟩

omit [NeZero n] in
theorem terminal (root : Nondegenerate p q x) (cp : IsCompact (route p q x c)) :
    ∃ y, (1,y) ∈ route p q x c := by
  have base : (0,x) ∈ locus p q (path c) := by
    change Regular p q (path c 0) x
    simpa [path] using (zero_iff.mpr root)
  let a : locus p q (path c) := ⟨(0,x),base⟩
  have eq : route p q x c = RayEnd.arc a := connectedComponentIn_eq_image base
  rw [eq] at cp ⊢
  obtain ⟨b,hb,t⟩ := RayEnd.top (a := a) (time_cont c) rfl cp
  exact ⟨point b,b,hb,Prod.ext t rfl⟩

theorem inside (act : ∃ i, q i ≠ 0) (root : Equilibrium p q x) (g : Gain p q x L)
    (short : 2 * 2^L * ‖c‖ < slope p q x * reach p x L)
    (hit : (t,y) ∈ route p q x c) : dist x y < reach p x L := by
  refine trap (reach_pos root.1 L) ?_ hit
  intro z edge u eq
  have le := bound act root g edge.le eq
  rw [edge] at le
  exact short.not_ge le

theorem compact (act : ∃ i, q i ≠ 0) (root : Equilibrium p q x) (g : Gain p q x L)
    (short : 2 * 2^L * ‖c‖ < slope p q x * reach p x L) :
    IsCompact (route p q x c) := by
  refine closed (fun _ _ => inside act root g short) (fun z near => ⟨?_,regular act root.1 g near⟩)
  exact off_near root.1 (show dist x z ≤ 2 * reach p x L by linarith [reach_pos root.1 L])

theorem complete (act : ∃ i, q i ≠ 0) (root : Nondegenerate p q x) (g : Gain p q x L)
    (short : 2 * 2^L * ‖c‖ < slope p q x * reach p x L) :
    ∃ y, (1,y) ∈ route p q x c :=
  terminal root (compact act root.1 g short)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftCrossLift
