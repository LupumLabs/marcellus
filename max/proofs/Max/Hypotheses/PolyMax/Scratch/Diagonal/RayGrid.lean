import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTaylor
import Max.Hypotheses.PolyMax.Resolution.HeightMomentGrid

/-! # Absolute multiplicity over spatial shells

A shell at centre a and radius R admits arbitrary observations within
2R whose nearest-pole gaps are at least R/256. Use one common Taylor
model per occupied grid cell, at an observation in that cell. The cost
has exactly three powers of the inverse grid spacing and is independent
of the condition, orientation and number of critical sheets.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayGrid

open Electrostatics Resolution Resolution.SplitScale Resolution.HeightMomentGrid
open RayTaylor RayAtlas RayBall Set
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x c a : Space} {t R : ℝ} {S : Set Space}

abbrev Cells (L : ℕ) := Grid L 6

def Shell (p : Fin n → Space) (a : Space) (R : ℝ) (x : Space) :=
  0 < R ∧ dist x a < 2*R ∧ R ≤ 256 * gap p x

theorem close {w : Cells L} (h : Shell p a R c)
    (hc : HeightMomentGrid.box a R w c) (hx : HeightMomentGrid.box a R w x) :
    dist c x ≤ reach p c L := by
  apply (diameter h.1 hc hx).trans
  rw [width,reach,show L+6+21 = L+27 by omega,pow_add,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h.2.2 (show (0:ℝ) ≤ 2^L by positivity)]

def Controlled (p : Fin n → Space) (q : Fin n → ℝ) (t : ℝ) (L : ℕ) (x : Space) :=
  gap p x * Conditioned.slope p q x ≤ (4:ℝ)^L * t ∧ t ≤ ‖field p q x‖

theorem cell (active : ∃ i, q i ≠ 0) (sub : S ⊆ Domain p q)
    (tp : 0 < t) (ctrl : ∀ x ∈ S, Controlled p q t L x)
    (a : Space) (R : ℝ) (w : Cells L) :
    ∃ M : Ball, ∀ x ∈ S, Shell p a R x → HeightMomentGrid.box a R w x → Covers M p q x := by
  by_cases occ : ∃ c ∈ S, Shell p a R c ∧ HeightMomentGrid.box a R w c
  · obtain ⟨c,mem,h,hc⟩ := occ
    refine ⟨modelAt p q L c (sub mem).1.1 tp,fun x hx _ hit => ?_⟩
    exact fits active _ tp (close h hc hit) (ctrl _ mem).1 (ctrl _ hx).2
  exact ⟨⟨0,0,0,1,1,one_pos,one_pos⟩,fun x hx h hit => (occ ⟨x,hx,h,hit⟩).elim⟩

def price (n L : ℕ) := 2^(3*(L+29)) * (154893312 * RayLines.cost n)

theorem count {ι : Type} [Fintype ι] (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (mass : (∑ i, q i) ≠ 0) (sub : S ⊆ Domain p q) (A : Atlas S)
    (tp : 0 < t) (ctrl : ∀ x ∈ S, Controlled p q t L x) (a : ι → Space) (R : ι → ℝ)
    (cover : ∀ x ∈ S, ∃ i, Shell p (a i) (R i) x) :
    RayApart.charge p q S ≤ Fintype.card ι * price n L := by
  have active : ∃ i, q i ≠ 0 := ⟨0,hq 0⟩
  choose M fit using fun i w => cell active sub tp ctrl (a i) (R i) w
  apply (estimate hp hq mass sub A (fun z : ι × Cells L => M z.1 z.2) ?_).trans_eq
  · have sz : Fintype.card (Cells L) = 2^(3*(L+29)) := by
      simp [Cells,Grid,← pow_mul,Nat.mul_comm]
    rw [Fintype.card_prod,sz,price]
    push_cast
    ring
  intro y hy _
  obtain ⟨i,h⟩ := cover y hy
  obtain ⟨w,hw⟩ := find L 6 h.1 h.2.1
  exact ⟨(i,w),fit i w y hy h hw⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayGrid
