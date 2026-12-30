import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterGrid
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterModel

/-! # One open region for all passing centres

Take the open ball of one quarter of the comparison radius around
each successful critical point. In each occupied cell any one such
centre controls the entire union of these smaller balls. The union
is open without any measurable choice of comparison models.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterZone

open Electrostatics Resolution Resolution.SplitScale Resolution.HeightMomentGrid
open RayClusterGrid RayClusterModel RayExposeBall RayExposeFrame RayClusterBand
open RayExposeLocal Set Metric

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x y z : Space} {C : ℝ} {v : Cell n L}

def passes (p : Fin n → Space) (q : Fin n → ℝ) (L : ℕ) (C : ℝ) (x : Space) : Prop :=
  Discriminant.critical p q x ∧ ∃ M, Fits p q x L C M

def zone (p : Fin n → Space) (q : Fin n → ℝ) (L : ℕ) (C : ℝ) :=
  ⋃ x, ⋃ (_ : passes p q L C x), ball x (reach p x L / 4)

def centres (p : Fin n → Space) (q : Fin n → ℝ) (C : ℝ) (v : Cell n L) :=
  {x | passes p q L C x ∧ x ∈ bucket p q v ∧ reachAt p q v.1 ≤ gap p x}

def part (p : Fin n → Space) (q : Fin n → ℝ) (C : ℝ) (v : Cell n L) :=
  ⋃ x ∈ centres p q C v, ball x (reach p x L / 4)

theorem isOpen (p : Fin n → Space) (q : Fin n → ℝ) (L : ℕ) (C : ℝ) :
    IsOpen (zone p q L C) := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball

theorem includes (h : passes p q L C x) : x ∈ zone p q L C :=
  mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨h,mem_ball_self
    (div_pos (reach_pos h.1.1 L) (by norm_num))⟩⟩

theorem owner (hc : Constants C) (active : ∃ i, q i ≠ 0) (h : passes p q L C x) :
    ∃ v : Cell n L, x ∈ centres p q C v := by
  obtain ⟨M,fit⟩ := h.2
  obtain ⟨i,u,hi,ok⟩ := RayClusterScale.locate hc.pos hc.cap h.1 active (visible h.1.1 fit)
  obtain ⟨j,pos,le,lt⟩ := band (gap_pos h.1.1) ok
  let w : Label n L := (i,u,j)
  have hit : dist x (p i) < 2 * reachAt p q w := by rwa [← hi]
  obtain ⟨v,hv⟩ := HeightMomentGrid.find L 6 pos hit
  exact ⟨(w,v),h,⟨⟨pos,hit,by change radius _ _ _ ≤ _; linarith⟩,hv⟩,le⟩

theorem cover (hc : Constants C) (active : ∃ i, q i ≠ 0) :
    zone p q L C ⊆ ⋃ v : Cell n L, part p q C v := by
  intro z hz
  obtain ⟨x,hz⟩ := mem_iUnion.mp hz
  obtain ⟨hx,near⟩ := mem_iUnion.mp hz
  obtain ⟨v,hv⟩ := owner hc active hx
  exact mem_iUnion.mpr ⟨v,mem_iUnion₂.mpr ⟨x,hv,near⟩⟩

theorem half (hx : x ∈ centres p q C v) (hy : y ∈ centres p q C v) :
    dist x y ≤ reach p x L / 2 := by
  apply (diameter hx.2.1.1.1 hx.2.1.2 hy.2.1.2).trans
  rw [width,reach,show L+6+21 = L+27 by omega,pow_add]
  have gp := gap_pos hx.1.1.1
  field_simp
  linarith only [gp,hx.2.2]

theorem contain (hx : x ∈ centres p q C v) :
    part p q C v ⊆ closedBall x (reach p x L) := by
  intro z hz
  obtain ⟨y,hy,hz⟩ := mem_iUnion₂.mp hz
  have near := half hx hy
  have rp := reach_pos hx.1.1.1 L
  have comp := gap_ratio hx.1.1.1
    (show dist x y ≤ 2 * reach p x L by linarith) (centre hx.1.1.1 L)
  have le : reach p y L ≤ 2 * reach p x L := by
    rw [reach,reach,← mul_div_assoc]
    exact div_le_div_of_nonneg_right comp (by positivity)
  rw [mem_closedBall]
  rw [mem_ball] at hz
  linarith only [hz,le,near,dist_triangle z y x,dist_comm y x]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterZone
