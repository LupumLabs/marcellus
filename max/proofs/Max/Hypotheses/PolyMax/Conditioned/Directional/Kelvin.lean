import Max.Hypotheses.PolyMax.Conditioned.Directional.Harmonic
import Max.Hypotheses.PolyMax.Energy.Residue.Potential

/-! # Kelvin transform of one signed field

Inverting a component introduces both a reflected ordinary field and a
potential. Each of these is harmonic at the origin, even though the
formula using inversion was initially valid only off the origin.
-/

namespace Max.Hypotheses.PolyMax.Conditioned.Directional

open Electrostatics Energy InnerProductSpace EuclideanGeometry Filter Topology Laplacian
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {x y a : Space} {r : ℝ}

theorem Harm.add {f g : Space → ℝ} (h : Harm f x) (k : Harm g x) :
    Harm (fun z => f z + g z) x :=
  ⟨h.smooth.add k.smooth, h.harmonic.add k.harmonic⟩

theorem Harm.sub {f g : Space → ℝ} (h : Harm f x) (k : Harm g x) :
    Harm (fun z => f z - g z) x :=
  ⟨h.smooth.sub k.smooth, h.harmonic.sub k.harmonic⟩

theorem Harm.scale {f : Space → ℝ} (c : ℝ) (h : Harm f x) :
    Harm (fun z => c * f z) x :=
  ⟨contDiffAt_const.mul h.smooth, h.harmonic.const_smul (c := c)⟩

theorem Harm.sum {ι : Type*} (s : Finset ι) {f : ι → Space → ℝ}
    (h : ∀ i ∈ s, Harm (f i) x) : Harm (fun z => ∑ i ∈ s, f i z) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨contDiffAt_const, harmonicAt_const _⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem smooth_of_projections {F : Space → Space}
    (h : ∀ b : Space →L[ℝ] ℝ, Harm (b ∘ F) x) : ContDiffAt ℝ ⊤ F x :=
  (contDiffAt_piLp 2).mpr fun i => (h (EuclideanSpace.proj i)).smooth

theorem dual (b : Space →L[ℝ] ℝ) : ∃ v : Space, ∀ z, ⟪z,v⟫ = b z := by
  refine ⟨(toDual ℝ Space).symm b,fun z => ?_⟩
  rw [real_inner_comm]
  exact toDual_symm_apply

theorem field_harmonic {n : ℕ} {p : Fin n → Space} (q : Fin n → ℝ)
    (b : Space →L[ℝ] ℝ) (away : ∀ i, x ≠ p i) : Harm (b ∘ field p q) x := by
  have sm := b.contDiff.contDiffAt.comp x (analyticAt_field away q).contDiffAt
      (n := ⊤)
  refine ⟨sm,sm.of_le le_top,?_⟩
  obtain ⟨v,hv⟩ := dual b
  rw [show b ∘ field p q = fun y => ⟪field p q y,v⟫ from funext fun _ => (hv _).symm]
  filter_upwards [eventually_all.mpr fun i => eventually_ne_nhds (away i)] with y hy
  exact Mean.laplacian_component q v hy

/-- Inversion in the unit sphere. The pole is assigned zero. -/
def flip (x : Space) := inversion 0 1 x

theorem flip_eq (x : Space) : flip x = (‖x‖^2)⁻¹ • x := by
  simp [flip,inversion,inv_pow]

@[simp] theorem flip_flip (x : Space) : flip (flip x) = x :=
  inversion_inversion 0 one_ne_zero x

@[simp] theorem norm_flip (x : Space) : ‖flip x‖ = 1 / ‖x‖ := by
  rw [← dist_zero_right, flip,dist_inversion_center,dist_zero_right,one_pow]

theorem dist_flip (hx : x ≠ 0) (ha : a ≠ 0) :
    dist (flip x) (flip a) = dist x a / (‖x‖ * ‖a‖) := by
  rw [flip,flip,dist_inversion_inversion hx ha,dist_zero_right,dist_zero_right,one_pow]
  ring

def source (a : Space) (q : ℝ) (z : Space) := (q / dist z a ^ 3) • (z - a)

theorem source_harm (q : ℝ) (b : Space →L[ℝ] ℝ) (ha : x ≠ a) :
    Harm (b ∘ source a q) x := by
  rw [show source a q = field (fun _ : Fin 1 => a) (fun _ => q) by
    funext z; simp [source,field,weight]]
  exact field_harmonic (n := 1)
    (p := fun _ => a) (fun _ => q) b (x := x) (fun _ => ha)

private theorem potential_harm (q : ℝ) (ha : x ≠ a) : Harm (fun z => q / dist z a) x := by
  have sm : ContDiffAt ℝ ⊤ (fun z => q / dist z a) x :=
    contDiffAt_const.div (contDiffAt_id.dist ℝ contDiffAt_const ha) (dist_ne_zero.mpr ha)
  refine ⟨sm,sm.of_le le_top,?_⟩
  filter_upwards [eventually_ne_nhds ha] with y hy
  rw [show (fun z => q / dist z a) = Kelvin.potential (fun _ : Fin 1 => a) (fun _ => q) by
    funext z; simp [Kelvin.potential]]
  exact laplacian_potential (n := 1)
    (p := fun _ => a) (fun _ => q) (x := y) (fun _ => hy)

open Classical in
def inverted (a : Space) (q : ℝ) (z : Space) : Space :=
  if a = 0 then q • z else
  let b := flip a
  let w := q / ‖a‖^3
  source b w z - (2 * ⟪b,source b w z⟫ + w / dist z b) • a

theorem inverted_harm (q : ℝ) (b : Space →L[ℝ] ℝ) (ha : ‖a‖ * ‖x‖ < 1) :
    Harm (b ∘ inverted a q) x := by
  by_cases hz : a = 0
  · have e : b ∘ inverted a q = fun z => q * b z := by
      ext z
      simp [inverted,hz]
    rw [e]
    apply Harm.scale
    refine ⟨b.contDiff.contDiffAt,b.contDiff.contDiffAt,?_⟩
    filter_upwards with z
    simp [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ),
      iteratedFDeriv_two_apply, show fderiv ℝ b = fun _ => b by funext w; exact b.fderiv]
  have away : x ≠ flip a := by
    rintro rfl
    rw [norm_flip, mul_one_div, div_self (norm_ne_zero_iff.mpr hz)] at ha
    exact lt_irrefl _ ha
  let w := q / ‖a‖^3
  have e : b ∘ inverted a q = fun z => b (source (flip a) w z) -
      b a * (2 * ⟪flip a,source (flip a) w z⟫ + w / dist z (flip a)) := by
    ext z
    simp [inverted,hz,w,mul_comm]
  rw [e]
  exact (source_harm w b away).sub
    (((source_harm w (innerSL ℝ (flip a)) away).scale 2).add
      (potential_harm w away) |>.scale (b a))

private theorem simplified (q : ℝ) (ha : a ≠ 0) (hx : x ≠ flip a) :
    inverted a q x = ((q / ‖a‖^3) / dist x (flip a)^3) • (x - ‖x‖^2 • a) := by
  let b := flip a
  let w := q / ‖a‖^3
  let c := w / dist x b ^ 3
  have hb : b = ‖b‖^2 • a := by
    dsimp [b]
    rw [norm_flip,one_div,inv_pow,← flip_eq]
  have id : 2 * ⟪b,x-b⟫ + dist x b ^ 2 = ‖x‖^2 - ‖b‖^2 := by
    rw [dist_eq_norm, norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_comm b x]
    ring
  have scal : 2 * ⟪b, c • (x-b)⟫ + w / dist x b = c * (‖x‖^2 - ‖b‖^2) := by
    rw [← id,real_inner_smul_right]
    have ne : dist x b ≠ 0 := dist_ne_zero.mpr hx
    unfold c
    field_simp
  rw [inverted, if_neg ha]
  change c • (x-b) - (2 * ⟪b, c • (x-b)⟫ + w / dist x b) • a = c • (x - ‖x‖^2 • a)
  rw [scal,mul_smul,sub_smul,← hb]
  module

theorem inverted_flip (q : ℝ) (hx : x ≠ 0) (ha : x ≠ a) :
    inverted a q (flip x) = ‖x‖ • source a q x := by
  have nx := norm_ne_zero_iff.mpr hx
  by_cases a0 : a = 0
  · subst a
    simp only [inverted, if_true, source, sub_zero, dist_zero_right, flip_eq, smul_smul]
    congr 1
    field_simp
  have ne : flip x ≠ flip a := fun he => ha (by simpa using congrArg flip he)
  rw [simplified q a0 ne, dist_flip hx a0, norm_flip,flip_eq, one_div, inv_pow,
    ← smul_sub,smul_smul,source,smul_smul]
  congr 1
  have na := norm_ne_zero_iff.mpr a0
  have nd := dist_ne_zero.mpr ha
  field_simp

end
end Max.Hypotheses.PolyMax.Conditioned.Directional
