import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailVisit

/-! # Share one pair of planes across all usable centres in a cell

Centres can move freely at the smaller spatial scale. For each fixed
bearing one admissible centre takes over all the excursions. It need
not lie on any ray. The bound counts physical positions with the same
multiplicity as the original integral.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailBox

open Electrostatics Level RaySurface RayAngle RayTrace RayIntegral RayAtlas
open Resolution.SplitScale JointTailNamed JointTailPlane JointTailChord JointTailPass
open JointTailSection JointTailTally JointTailSlice JointTailVisit
open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace Classical

set_option autoImplicit false
noncomputable section

variable {n m L K M d : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {U : Set Space} {c w x y v : Space} {a : Plane} {τ : ℝ}

def Close (p : Fin n → Space) (U : Set Space) (M : ℕ) :=
  ∀ c ∈ U, ∀ w ∈ U, dist c w ≤ reach p c M / 64

theorem compare (off : ∀ i, c ≠ p i) (near : dist c w ≤ reach p c M / 64) :
    reach p w M ≤ 2 * reach p c M ∧ reach p c M ≤ 2 * reach p w M := by
  have lo : dist c w ≤ 2 * reach p c M := by linarith [reach_pos off M]
  have u := gap_ratio off lo (centre off M)
  have v := gap_ratio off (centre off M) lo
  unfold reach
  constructor <;> rw [← mul_div_assoc] <;> gcongr

theorem share (off : ∀ i, c ≠ p i) (near : dist c w ≤ reach p c M / 64)
    (hx : dist w x < reach p w M / 64) (hv : 4 * reach p w M < dist w v) :
    dist c x < reach p c M / 8 ∧ reach p c M < dist c v := by
  obtain ⟨left,right⟩ := compare off near
  have h := dist_triangle w c v
  rw [dist_comm w c] at h
  constructor <;> linarith only [dist_triangle c w x,h,near,left,right,hx,hv,reach_pos off M]

theorem choose_pair (s : Sample p q 0 z) (small : Close p U (bits L K)) (a : Plane) :
    ∃ P, Capped p q P a 2 ∧ ∀ y ∈ seen s U L K, y ∈ Domain p q →
      bearing p q y = a → y ∈ collects s P := by
  by_cases fit : ∃ c ∈ U, ∃ e, Chart p q c e a L K
  · obtain ⟨c,mem,e,h⟩ := fit
    refine ⟨_,two h,?_⟩
    rintro y ⟨j,arr,w,hit,f,_,_,⟨⟨u,x⟩,hx,nx⟩,⟨t,v⟩,hv,fv⟩ legal eq
    obtain ⟨inr,out⟩ := share h.off (small c mem w hit) nx fv
    exact ⟨j,arr,pass h legal.2 eq hx hv inr out⟩
  refine ⟨∅,by simp [Capped,fiber],?_⟩
  rintro y ⟨_,_,w,hit,e,h,_⟩ _ eq
  exact (fit ⟨w,hit,e,eq ▸ h⟩).elim

variable {ι : Type} [Fintype ι]

def paid (s : Sample p q 0 z) (τ : ℝ) (d L K : ℕ) (U : ι → Set Space) :=
  core s τ d ∩ ⋃ i, seen s (U i) L K

theorem split (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (d : ℕ) {U : ι → Set Space}
    (small : ∀ i, Close p (U i) (bits L K)) :
    unpaid s τ d = RayApart.charge p q (core s τ d \ paid s τ d L K U) +
      RayApart.charge p q (paid s τ d L K U) ∧
    RayApart.charge p q (paid s τ d L K U) ≤ ↑(Fintype.card ι * 2) := by
  choose P cap use using fun a i => choose_pair s (small i) a
  obtain ⟨A⟩ := JointTailSlice.charts hp hq s τ d
  have mc : MeasurableSet (core s τ d) := A.cover ▸ MeasurableSet.iUnion A.measurable
  apply JointTailTally.split hp hq s inter_subset_left
    (mc.inter (MeasurableSet.iUnion fun i => JointTailVisit.measured s (U i) L K))
    (P := P) _ (fun a _ => cap a)
  intro y hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp hy.2
  exact ⟨i,use _ i y hi (RayReached.sub s hy.1.1.1) rfl⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailBox
