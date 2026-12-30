import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointColumns

/-! # Parallel observations within each bias column

A transverse position is used by at most two named starts. The
exact critical-locus cut through a source then bounds all rows on a
specified line, even if the target heights vary. Cross-column pairs
are handled by directional choice and do not enter this sum.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointParallel

open Electrostatics RaySurface JointScreen JointRows JointPicking JointAvoid RaySignedPlan
open Set MeasureTheory JointColumns SignSpread

set_option autoImplicit false
noncomputable section

open scoped ENNReal Classical

variable {κ ι : Type} {n l b L : ℕ} [NeZero n] {C D : ℝ}
  {p : Fin n → Space} {q : Fin n → ℝ} {π : κ → ι → Plan n l}
  {I : Finset κ} {T U V : Finset Space} {W : Set Space} {Y : κ → Set Plane}
  {a : κ → Plane} {g : κ → Space → Space}

omit [NeZero n] in
theorem pinned (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) {a : Plane}
    {f : Space → Space} (h : Placement p q a T f) (sub : U ⊆ T)
    (i : Fin n) (w : Space) (onLine : ∀ x ∈ U, ∃ t : ℝ, f x - p i = t • w) :
    U.card ≤ 2 * RayLines.cost n := by
  let Z := {t : ℝ | Discriminant.critical p q (p i + t • w)}
  obtain ⟨fin,bound⟩ := Discriminant.site_line hp hq i w
  have inc : (↑(U.image f) : Set Space) ⊆ (fun t : ℝ => p i + t • w) '' Z := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨t,e⟩ := onLine x hx
    have eq : p i + t • w = f x := by rw [← e,add_sub_cancel]
    exact ⟨t,show Discriminant.critical p q _ by rw [eq]; exact (h.legal x (sub hx)).1,eq⟩
  have le := (encard_mono inc).trans (encard_image_le _ _)
  rw [encard_coe_eq_coe_finsetCard,← (show Z.Finite from fin).cast_ncard_eq,
    ENat.coe_le_coe] at le
  exact (h.capacity _ sub).trans (Nat.mul_le_mul_left _ (le.trans bound))

def clash (p : Fin n → Space) (g : κ → Space → Space) (I : Finset κ) (x y : Space) :=
  ∃ j ∈ I, ∃ (i r : Fin n) (t : ℝ), t ≠ 0 ∧ g j y - p r = t • (g j x - p i)

omit [NeZero n] in
theorem sym {x y : Space} (h : clash p g I x y) : clash p g I y x := by
  obtain ⟨j,hj,i,r,t,ne,eq⟩ := h
  exact ⟨j,hj,r,i,t⁻¹,inv_ne_zero ne,by rw [eq,inv_smul_smul₀ ne]⟩

def cost (n m : ℕ) := m * n^2 * (2 * RayLines.cost n)

theorem degree (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Bundle p q π L b D W Y I U a g) (x : Space) :
    (U.filter (clash p g I x)).card ≤ cost n I.card := by
  let V := I ×ˢ (Finset.univ : Finset (Fin n × Fin n))
  let F (e : κ × Fin n × Fin n) := U.filter fun y =>
    ∃ t : ℝ, g e.1 y - p e.2.2 = t • (g e.1 x - p e.2.1)
  have sub : U.filter (clash p g I x) ⊆ V.biUnion F := by
    intro y hy
    obtain ⟨mem,j,hj,i,r,t,_,eq⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_biUnion.mpr ⟨(j,i,r),Finset.mem_product.mpr ⟨hj,Finset.mem_univ _⟩,
      Finset.mem_filter.mpr ⟨mem,t,eq⟩⟩
  have le (e) (he : e ∈ V) : (F e).card ≤ 2 * RayLines.cost n :=
    pinned hp hq (h.runs _ (Finset.mem_product.mp he).1).actual
      (Finset.filter_subset ..) e.2.2 (g e.1 x - p e.2.1) (fun _ m => (Finset.mem_filter.mp m).2)
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ V, 2 * RayLines.cost n := Finset.sum_le_sum le
    _ = cost n I.card := by simp [V,cost,sq]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointParallel
