import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusCases
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusCount

/-! # Joining separated radii into one annulus

The long-band alternative is tested at the smallest and largest
observed radii. All intervening radii then use the very same mask,
exterior inverse and pair of cones. The sample can meet arbitrarily
many disjoint dyadic bands. Only its common near-label set is fixed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusStretch

open Electrostatics Conditioned HeightAnnulusSplit HeightAnnulusCases HeightAnnulusOuter
open BranchSpectrum LiftProject Finset

set_option autoImplicit false
noncomputable section

variable {n L K : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c x y : Space}
  {A : Finset (Fin n)} {S : Finset Space}

def Long (A : Finset (Fin n)) (p : Fin n → Space) (q : Fin n → ℝ)
    (c : Space) (L : ℕ) (x : Space) : Prop :=
  0 < farSlope A p q c ∧ mass A q / dist x c^3 ≤ tol L * farSlope A p q c ∧
    ‖force A p q c‖ ≤ tol L * farSlope A p q c * dist x c ∧
    2 * farSlope A p q c < 2^(L+4)*‖linear A p q c‖

theorem boundary (h : Split A p c x (tol L)) (i : Fin n) :
    dist c (p i) ≤ dist x c/8/1024 ↔ i ∈ A := by
  have pos := h.pos
  have small := mul_le_mul_of_nonneg_right (tiny L) pos.le
  constructor
  · intro close
    by_contra bad
    have far := h.far i bad
    linarith only [close,pos,far,mul_le_mul_of_nonneg_right (tiny L)
      (dist_nonneg (x := c) (y := p i)),dist_nonneg (x := c) (y := p i)]
  intro mem
  linarith only [small,pos,h.near i mem]

theorem regime (a : Split A p c x (tol L)) (b : Split A p c y (tol L))
    (long : Long A p q c L x) :
    ∃ r w, Regime p q c (dist x c/8) (8*dist y c) (1024*tol L) r w (L+4) ∧
      ¬ Flat r w c (L+4) := by
  obtain ⟨sp,weak,small,pay⟩ := long
  have nonempty : ∃ i, i ∉ A := by
    by_contra! full
    simp [farSlope,Conditioned.slope,outside,full] at sp
  obtain ⟨j,out⟩ := nonempty
  let r (i) := if i ∈ A then p j else p i
  let w := outside A q
  have far (i) : dist y c ≤ tol L * dist c (r i) := by
    unfold r
    split
    · exact b.far j out
    rename_i miss
    exact b.far i miss
  have off (i) : c ≠ r i :=
    dist_pos.mp (pos_of_mul_pos_right (b.pos.trans_le (far i)) b.ep.le)
  have mask : Mask p q c (dist x c/8) r w := by
    refine ⟨off,?_,?_⟩
    · intro i near
      simp [w,outside,(boundary a i).mp near]
    intro i far
    simp [r,w,outside,mt (boundary a i).mpr far]
  have eq : slope r w c = farSlope A p q c := by
    rw [← mask.slope_eq,HeightLaurentWeight.exterior,farSlope,Conditioned.slope]
    apply sum_congr rfl
    intro i _
    by_cases mem : i ∈ A <;> simp [HeightLaurentWeight.outerWeight,boundary a,outside,mem]
  have f : field r w c = force A p q c := by
    rw [force,field,field]
    apply sum_congr rfl
    intro i _
    by_cases mem : i ∈ A <;> simp [r,w,outside,weight,mem]
  have d : fderiv ℝ (field r w) c = linear A p q c := by
    rw [fderiv_field off,linear,jacobian_eq,jacobian_eq]
    apply sum_congr rfl
    intro i _
    ext v : 1
    by_cases mem : i ∈ A <;> simp [r,w,outside,WeakSite.derivative_apply,mem]
  have cost : HeightLaurentWeight.interior p q c (dist x c/8) =
      512 * (mass A q / dist x c^3) := by
    rw [HeightLaurentWeight.interior,mass,sum_div,mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases mem : i ∈ A
    · rw [HeightLaurentWeight.innerWeight,if_pos ((boundary a i).mpr mem),inside,if_pos mem]
      ring
    simp [HeightLaurentWeight.innerWeight,boundary a,inside,mem]
  have xp := a.pos
  have yp := b.pos
  have ep := a.ep
  refine ⟨r,w,⟨mask,by positivity,by positivity,by positivity,?_,?_,eq.symm ▸ sp,?_,?_,?_⟩,?_⟩
  · linarith only [tiny L,ep]
  · rw [pow_add]
    linarith only [price L]
  · intro i
    linarith only [far i,yp]
  · rw [cost,eq]
    linarith only [weak,mul_nonneg ep.le sp.le]
  · rw [f,eq]
    linarith only [small,norm_nonneg (force A p q c)]
  rwa [Flat,d,eq,not_le]

theorem count (split : ∀ x ∈ S, Split A p c x (tol L))
    (long : ∀ x ∈ S, Long A p q c L x) (roots : ∀ x ∈ S, Equilibrium p q x)
    (low : ∀ x ∈ S, 1 ≤ (2:ℝ)^K * |relative p q x|) : S.card ≤ 4*(K+53) := by
  rcases S.eq_empty_or_nonempty with eq|ne
  · simp [eq]
  obtain ⟨a,ha,lo⟩ := exists_min_image S (fun x => dist x c) ne
  obtain ⟨b,hb,hi⟩ := exists_max_image S (fun x => dist x c) ne
  obtain ⟨r,w,h,strong⟩ := regime (split a ha) (split b hb) (long a ha)
  apply HeightAnnulusCount.count h strong roots _ low
  intro x hx
  exact ⟨by linarith only [lo x hx],by linarith only [hi x hx]⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusStretch
