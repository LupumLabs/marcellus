import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakCage

/-! # All regular paths over a widened strip

With 0 < γ ≤ 1/2 the covered bearings are those in the full open
square with second coordinate above γ. One spatial enclosure controls
every height on each such bearing and every limit, without a rank
assumption at the limit.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakWide

open BranchArcSystem BranchCircleInverse BranchPairsData BranchPairsRayJet
open BranchPairsRayRegion BranchPairsRayBasin BranchPairsRayRoute
open BranchPairsRayWeakJet BranchPairsRayWeakCage
open Diagonal RayTrace RaySurface RayTube RayChart RayAngle
open Set Metric
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {a : Data (N m)} {x y c : Space} {v : unitInterval}
  {h r γ P : ℝ} {d : Plane}

def window (γ : ℝ) := {d ∈ RayBudget.square | γ < d.2}

def Stays (a : Data (N m)) (z : Fin (2*m) → Space) (h γ : ℝ) :=
  ∀ j c, 0 < c 0 → angle c ∈ window γ → ∀ v y,
    (v,y) ∈ closure (route a.1 a.2 (z j) c) → y ∈ zone m h

theorem subset (small : γ ≤ 1/2) : strip ⊆ window γ :=
  fun _ h => ⟨⟨h.1,by linarith [h.2.1],h.2.2⟩,small.trans_lt h.2.1⟩

theorem cone (gp : 0 < γ) (hd : d ∈ window γ) : Wide γ⁻¹ (dir d) := by
  have small (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : x^2 ≤ 1 := by
    nlinarith [hx.1,hx.2]
  have v : ‖dir d‖^2 ≤ 3 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dir,Fin.sum_univ_succ,sq_abs]
    linarith [small _ hd.1.1,small _ hd.1.2]
  have eq : axial (dir d) = d.2 := by
    simp [axial,Z,BranchCircleData.e,EuclideanSpace.inner_single_left,dir]
  unfold Wide
  rw [eq,mul_assoc]
  have l : 1 < γ⁻¹ * d.2 := (lt_inv_mul_iff₀ gp).mpr (by simpa using hd.2)
  nlinarith

theorem dilate (hc : Wide P c) {s : ℝ} (hs : 0 ≤ s) : Wide P (s • c) := by
  rw [Wide,axial,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs,real_inner_smul_right,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left hc hs

theorem closure_in (wall : Cage P a h r) (start : x ∈ region m h r)
    (hc : Wide P c) (hit : (v,y) ∈ closure (route a.1 a.2 x c)) :
    y ∈ zone m h := by
  let T := route a.1 a.2 x c
  have conn : IsPreconnected T := isPreconnected_connectedComponentIn
  have lim : y ∈ closure (Prod.snd '' T) :=
    image_closure_subset_closure_image continuous_snd (mem_image_of_mem _ hit)
  have sample : T.Nonempty := closure_nonempty_iff.mp ⟨_,hit⟩
  have root : ((0:unitInterval),x) ∈ T :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp sample)
  have all : ∀ z ∈ Prod.snd '' T, Wide P (evaluate a z) := by
    rintro _ ⟨⟨u,z⟩,hz,rfl⟩
    have e : evaluate a z = path c u :=
      (show Level.Regular a.1 a.2 (path c u) z from
        connectedComponentIn_subset (locus a.1 a.2 (path c)) _ hz).value
    change Wide P (evaluate a z)
    rw [e]
    exact dilate hc (unitInterval.nonneg u)
  have seed : x ∈ Prod.snd '' T := mem_image_of_mem _ root
  have sub : Prod.snd '' T ⊆ interior (region m h r) := by
    refine (conn.image _ continuous_snd.continuousOn).subset_of_closure_inter_subset
      isOpen_interior ⟨x,seed,(wall x start (all x seed)).1⟩ ?_
    intro z hz
    exact (wall _ (closure_minimal interior_subset (closed m h r) hz.1) (all _ hz.2)).1
  have incl : Prod.snd '' T ⊆ zone m h :=
    fun z hz => (wall z (interior_subset (sub hz)) (all z hz)).2
  exact closure_minimal incl isClosed_closedBall lim

theorem lift (gp : 0 < γ) (wall : Cage γ⁻¹ a h r) {z : Fin (2*m) → Space}
    (atStart : ∀ j, z j ∈ region m h r) : Stays a z h γ := by
  intro j c cp view v y hit
  have up := dilate (cone gp view) cp.le
  rw [← RayAngle.recover cp.ne'] at up
  exact closure_in wall (atStart j) up hit

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakWide
