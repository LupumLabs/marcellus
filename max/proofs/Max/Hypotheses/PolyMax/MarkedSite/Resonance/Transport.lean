import Max.Hypotheses.PolyMax.MarkedSite.Resonance.Quartet
import Max.Hypotheses.PolyMax.MarkedSite.Resonance.Pullback

/-! # Transport of a four-site test under inversion

An affine relation acquires an extra coefficient at the center, minus
its second moment. At each other point the coefficient acquires a
squared-distance factor. This cancels the change of charge exactly.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Resonance

open Electrostatics Electrostatics.SevenSystem Electrostatics.Kelvin EuclideanGeometry
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Space} {q b : ι → ℝ}
  {c : Space} {L : ℝ} {A : Finset (Option ι)}

def second (p : ι → Space) (b : ι → ℝ) := ∑ i, b i * ‖p i‖^2

theorem second_eq (hb : Relation p b) (x : Space) :
    ∑ i, b i * dist x (p i) ^ 2 = second p b := by
  have h := congrArg (fun y => ⟪x,y⟫) hb.2
  simp only [inner_sum,real_inner_smul_right,inner_zero_right] at h
  simp only [dist_eq_norm,norm_sub_sq_real,mul_sub,mul_add,mul_left_comm (b _) (2:ℝ),
    Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,h,
    hb.1,zero_mul,mul_zero,zero_add,sub_zero,second]

theorem second_zero (hb : b ∈ zeroRelations p) : second p b = 0 :=
  (second_eq (mem_moments.mp hb.1) 0).symm.trans (hb.2 0)

/-- Add a temporary point, even when the original set spans space. -/
def addCenter (c : Space) (p : ι → Space) (i : Option ι) := i.elim c p

def addZero (q : ι → ℝ) (i : Option ι) := i.elim 0 q

omit [Fintype ι] in
theorem injective (hp : Function.Injective p) (off : c ∉ Set.range p) :
    Function.Injective (addCenter c p) := by
  rintro (_|i) (_|j) eq
  · rfl
  · exact False.elim (off ⟨j,eq.symm⟩)
  · exact False.elim (off ⟨i,eq⟩)
  exact congrArg some (hp eq)

private def adjusted (c : Space) (p : ι → Space) (b : ι → ℝ) (i : Option ι) :=
  i.elim (-second p b) (fun j => b j * dist (p j) c ^ 2)

private theorem scale (c x : Space) :
    dist x c ^ 2 • (inversion c 1 x - c) = x - c := by
  by_cases ne : x = c
  · simp [ne]
  rw [show inversion c 1 x - c = (1 / dist x c)^2 • (x-c) from inversion_vsub_center c 1 x,
    smul_smul,← mul_pow,mul_one_div_cancel (dist_ne_zero.mpr ne),one_pow,one_smul]

private theorem transported (off : c ∉ Set.range p) (hb : Relation p b) :
    adjusted c p b ∈ zeroRelations (correctedSites (addCenter c p)) := by
  let u := adjusted c p b
  let y := correctedSites (addCenter c p)
  have total : ∑ i, u i = 0 := by
    rw [Fintype.sum_option]
    change -second p b + ∑ i, b i * dist (p i) c ^2 = 0
    simp_rw [dist_comm _ c]
    rw [second_eq hb,neg_add_cancel]
  have first : ∑ i, u i • (y i - c) = 0 := by
    have eq (i) : u (some i) • (y (some i)-c) = b i • (p i - c) := by
      change (b i * dist (p i) c ^2) • (inversion c 1 (p i) - c) = _
      rw [mul_smul,scale]
    rw [Fintype.sum_option]
    simp only [eq,show y none = c from inversion_self c 1, sub_self,smul_zero,zero_add,
      smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hb.1,hb.2,zero_smul]
  have rel : Relation y u := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,total,zero_smul,sub_zero] at first
    exact ⟨total,first⟩
  refine ⟨mem_moments.mpr rel,fun x => (second_eq rel x).trans ((second_eq rel c).symm.trans ?_)⟩
  have eq (i) : u (some i) * dist c (y (some i))^2 = b i := by
    change b i * dist (p i) c ^ 2 * dist c (inversion c 1 (p i))^2 = b i
    rw [dist_comm c,dist_inversion_center,one_pow]
    field_simp [dist_ne_zero.mpr (show p i ≠ c from fun h => off ⟨i,h⟩)]
  rw [Fintype.sum_option]
  simp only [eq,show y none = c from inversion_self c 1,dist_self,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,mul_zero,zero_add,hb.1]

/-- A triple at infinity and an ordinary quartet have the same cubic
test. In the latter case the second moment vanishes. -/
theorem cube_identity (hp : Function.Injective p) (off : c ∉ Set.range p)
    (h : ChargedRound (correctedSites (addCenter c p))
      (correctedCharges (addCenter c p) (addZero q) L) A)
    (size : A.card = 4) (hb : Relation p b) (sub : ∀ i, i ∉ A.eraseNone → b i = 0)
    (mom : none ∉ A → second p b = 0) :
    (∑ i, root (q i ^ 2 * b i)) ^ 3 = L ^ 2 * second p b := by
  have supp (i) (hi : i ∉ A) : adjusted c p b i = 0 := by
    cases i with
    | none => exact neg_eq_zero.mpr (mom hi)
    | some i => exact mul_eq_zero_of_left (sub _ (mt Finset.mem_eraseNone.mp hi)) _
  have sum := h.cube_sum (correctedSites_injective (injective hp off))
    size (transported off hb) supp
  rw [Fintype.sum_option] at sum
  change root ((-L)^2 * -second p b) +
    ∑ i, root ((q i / dist (p i) c)^2 * (b i * dist (p i) c ^ 2)) = 0 at sum
  have eq (i) : (q i / dist (p i) c)^2 * (b i * dist (p i) c ^ 2) = q i ^ 2 * b i := by
    field_simp [dist_ne_zero.mpr (show p i ≠ c from fun h => off ⟨i,h⟩)]
  simp_rw [eq] at sum
  rw [add_eq_zero_iff_neg_eq.mp sum |>.symm,Odd.neg_pow (by decide : Odd 3),root_cube]
  ring

end
end Max.Hypotheses.PolyMax.MarkedSite.Resonance
