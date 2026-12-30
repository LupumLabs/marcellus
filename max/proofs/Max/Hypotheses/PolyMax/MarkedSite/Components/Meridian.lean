import Max.Hypotheses.PolyMax.Meridian.Count
import Max.Hypotheses.PolyMax.Meridian.Annihilation.Rows
import Max.Hypotheses.PolyMax.Axial.Orbit
import Max.Hypotheses.Electrostatics.LineProfiles

/-! # The orbit count on an arbitrary axis

An infinite set of exceptional samples contains a point off the axis.
Its meridian representatives with opposite radial signs are distinct.
Different families are distinguished by their distances to the sites.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Components

open Electrostatics Meridian Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Space} {q a : ι → ℝ}
  {o e x : Space} {S : Set Space}

private theorem off_axis [Nonempty ι] (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (pos : ∀ i, p i = o + a i • e) (unit : ‖e‖ = 1)
    (inf : S.Infinite) (ex : ∀ x ∈ S, Exceptional p q x) :
    ∃ x ∈ S, x - o - ⟪x-o,e⟫ • e ≠ 0 := by
  by_contra! all
  let T := range fun t : ℝ => o + t • e
  have hT : IsLine T := ⟨o,e,unit,rfl⟩
  have many : {x | x ∈ T ∧ Exceptional p q x}.Infinite := by
    apply inf.mono
    intro x hx
    exact ⟨⟨⟪x-o,e⟫,by dsimp only; rw [← sub_eq_zero.mp (all x hx)]; abel⟩,ex x hx⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  have bad := (hT.whole hp hq many _ (show p i ∈ T from ⟨a i,(pos i).symm⟩)).1
  exact bad.1.1 i rfl

omit [Fintype ι] in
private theorem signed_radii (pos : ∀ i, p i = o + a i • e) (unit : ‖e‖ = 1)
    (ne : x - o - ⟪x-o,e⟫ • e ≠ 0) :
    ∃ d : Bool → ℝ × ℝ, Function.Injective d ∧ ∀ b, (d b).2 ≠ 0 ∧
      ∀ i, dist (plane (d b)) (axis (a i)) = dist x (p i) := by
  let t := ⟪x-o,e⟫
  let r := ‖x-o-t • e‖
  have hr : 0 < r := norm_pos_iff.mpr ne
  let d (b : Bool) := (t, if b then r else -r)
  refine ⟨d,?_,fun b => ⟨?_,fun i => ?_⟩⟩
  · intro b c
    cases b <;> cases c <;> simp [d] <;> linarith
  · cases b <;> simp [d,hr.ne']
  have sq (b : Bool) : (d b).2 ^ 2 = r^2 := by cases b <;> simp [d]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [Annihilation.dist_sq (d b).1 (d b).2,sq,pos,dist_eq_norm,
    show x-(o+a i • e) = x-o-a i • e by abel]
  change (t-a i)^2 + ‖x-o-t • e‖^2 = _
  rw [norm_sub_sq_real,norm_sub_sq_real (x-o),norm_smul,norm_smul,unit,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_one,mul_one,sq_abs,sq_abs,
    real_inner_smul_right,real_inner_smul_right]
  unfold t
  ring

private theorem zero_force (pos : ∀ i, p i = o + a i • e) (unit : ‖e‖ = 1)
    (hx : Exceptional p q x) {n : ℕ} (g : Fin n ≃ ι) {z : ℝ × ℝ}
    (distances : ∀ i, dist (plane z) (axis (a i)) = dist x (p i)) :
    force (a ∘ g) (q ∘ g) z = 0 := by
  have eq (i) : weight (axis ∘ (a ∘ g)) (q ∘ g) (plane z) i = weight p q x (g i) := by
    simp only [weight,Function.comp_apply,distances]
  have zero := ((exceptional_iff ..).mp hx).2
  have vec : ∑ i, weight p q x i • (p i - o) = 0 := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,zero.2,zero.1,zero_smul,sub_zero]
  have sum := congrArg (fun v => ⟪v,e⟫) vec
  simp only [pos,add_sub_cancel_left,sum_inner,real_inner_smul_left,
    real_inner_self_eq_norm_sq,unit,one_pow,mul_one,inner_zero_left] at sum
  have mass : total (a ∘ g) (q ∘ g) z = 0 := by
    simp only [total,eq]
    exact (g.sum_comp (weight p q x)).trans zero.1
  refine Prod.ext ?_ (by rw [force_second,mass,zero_mul]; rfl)
  rw [force_first]
  simp only [eq,Function.comp_apply,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  rw [g.sum_comp (weight p q x),g.sum_comp (fun i => weight p q x i * a i),
    zero.1,sum,zero_mul,sub_zero]
  rfl

/-- Count infinite sets of exceptional points, separated by their
distance data on a collinear array. No orbit parametrization is assumed. -/
theorem count_axial [Nonempty ι] (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (line : Collinear ℝ (range p)) {J : Type*} [Fintype J] (X : J → Set Space)
    (inf : ∀ j, (X j).Infinite) (ex : ∀ j, ∀ x ∈ X j, Exceptional p q x)
    (sep : ∀ i j, ∀ x ∈ X i, ∀ y ∈ X j, (∀ l, dist x (p l) = dist y (p l)) → i = j) :
    2 * Fintype.card J < Fintype.card ι := by
  classical
  obtain ⟨o,u,ne,b,site⟩ := Axial.parametrize line
  let e := NormedSpace.normalize u
  let a i := b i * ‖u‖
  have unit := NormedSpace.norm_normalize ne
  have pos (i) : p i = o + a i • e := by
    simp only [site,Axial.point,a,e,mul_smul,NormedSpace.norm_smul_normalize]
  have ha : Function.Injective a := fun i j eq => hp (by rw [pos,pos,eq])
  choose x mem off using fun i => off_axis hp hq pos unit (inf i) (ex i)
  choose d inj good using fun i => signed_radii pos unit (off i)
  let g := (Fintype.equivFin ι).symm
  let D (i : J × Bool) := d i.1 i.2
  have embed : Function.Injective D := by
    rintro ⟨i,b⟩ ⟨j,c⟩ (eq : d i b = d j c)
    have ij := sep i j _ (mem i) _ (mem j) (fun l => by
      rw [← (good i b).2 l,← (good j c).2 l,eq])
    subst j
    exact congrArg (Prod.mk i) (inj i eq)
  obtain ⟨l⟩ := ‹Nonempty ι›
  have count := Meridian.count (a ∘ g) (q ∘ g) (ha.comp g.injective)
    ⟨g.symm l,by simp [hq]⟩ (Finset.univ.image D) (by
      intro z hz
      obtain ⟨⟨i,b⟩,_,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨(good i b).1,zero_force pos unit (ex i _ (mem i)) g (good i b).2⟩)
  simpa [Finset.card_image_of_injective _ embed,Fintype.card_prod,Nat.mul_comm] using count

end
end Max.Hypotheses.PolyMax.MarkedSite.Components
