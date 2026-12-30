import Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier.Move
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Five fixed site labels after inversion

When no sphere or plane contains the sites, the only equation vanishing
at every site is zero. This condition is unchanged by inversion at a
free center. Five of the transformed sites therefore suffice to escape
every subspace of equation space of dimension at most four.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier

open Module Set EuclideanGeometry
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {p : ι → Space} {c : Space}

/-- No nonzero equation is common to the array. -/
def Full (p : ι → Space) := ∀ h : Form, (∀ i, value (p i) h = 0) → h = 0

theorem full_of_variation
    (spheres : ∀ o : Space, ∃ i j, dist (p i) o ≠ dist (p j) o)
    (planes : ∀ v : Space, v ≠ 0 → ∃ i j, ⟪v,p i⟫ ≠ ⟪v,p j⟫) : Full p := by
  rintro ⟨a,v,b⟩ hit
  change ∀ i, a * ‖p i‖^2 - 2 * ⟪v,p i⟫ + b = 0 at hit
  have zero : a = 0 := by
    by_contra nz
    obtain ⟨i,j,ne⟩ := spheres (a⁻¹ • v)
    apply ne
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    apply mul_left_cancel₀ nz
    rw [dist_comm,dist_comm (p j),dist_eq_norm,dist_eq_norm,norm_sub_sq_real,norm_sub_sq_real,
      real_inner_smul_left,real_inner_smul_left]
    field_simp
    linear_combination hit i - hit j
  subst a
  have zero : v = 0 := by
    by_contra nz
    obtain ⟨i,j,ne⟩ := planes v nz
    exact ne (by linarith [hit i,hit j])
  subst v
  obtain ⟨i,_⟩ := spheres 0
  have zero : b = 0 := by simpa using hit i
  subst b
  rfl

theorem Full.invert (full : Full p) (off : c ∉ range p) :
    Full (inversion c 1 ∘ p) := by
  intro h hit
  have eq : flip c h = 0 := full _ fun i => by
    rw [inversion_identity (show p i ≠ c from fun e => off ⟨_,e⟩),show value (inversion c 1 (p i)) h = 0 from hit i,mul_zero]
  exact by_contra fun ne => flip_ne c ne eq

private def restrict (V : Submodule ℝ Form) : Form →ₗ[ℝ] (V →ₗ[ℝ] ℝ) where
  toFun h :=
    { toFun := fun v => h.1 * v.val.2.2 - 2 * ⟪h.2.1,v.val.2.1⟫ + h.2.2 * v.val.1
      map_add' := by intro v w; simp [inner_add_right]; ring
      map_smul' := by intro t v; simp [real_inner_smul_right]; ring }
  map_add' := by intro h k; ext v; simp [inner_add_left]; ring
  map_smul' := by intro t h; ext v; simp [real_inner_smul_left]; ring

theorem Full.dimension (full : Full p) {V : Submodule ℝ Form}
    (include_sites : ∀ i, site (p i) ∈ V) : 5 ≤ finrank ℝ V := by
  have inj : Function.Injective (restrict V) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro h hit
    apply full
    intro i
    simpa [restrict,site,value] using LinearMap.congr_fun hit ⟨_,include_sites i⟩
  simpa [finrank_linearMap,Form,Space,finrank_prod] using
    LinearMap.finrank_le_finrank_of_injective inj

theorem Full.anchors (full : Full p) :
    ∃ e : Fin 5 → ι, ∀ T : Submodule ℝ Form, finrank ℝ T ≤ 4 → ∃ j, site (p (e j)) ∉ T := by
  classical
  obtain ⟨κ,g,_,eq,li⟩ := exists_linearIndependent' ℝ (site ∘ p)
  letI := li.finite
  letI := Fintype.ofFinite κ
  have wide (T : Submodule ℝ Form) (all : ∀ j, site (p (g j)) ∈ T) : 5 ≤ finrank ℝ T := by
    have sub : Submodule.span ℝ (range ((site ∘ p) ∘ g)) ≤ T :=
      Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact all j)
    rw [eq] at sub
    exact full.dimension fun i => sub (Submodule.subset_span ⟨i,rfl⟩)
  have card : Fintype.card κ = 5 := by
    rw [← finrank_span_eq_card li]
    exact le_antisymm (by simpa [Form,Space,finrank_prod] using
      (Submodule.finrank_le (Submodule.span ℝ (range ((site ∘ p) ∘ g)))))
      (wide _ fun i => Submodule.subset_span ⟨i,rfl⟩)
  let a := Fintype.equivFinOfCardEq card
  refine ⟨g ∘ a.symm,fun T dim => ?_⟩
  by_contra! hit
  exact (Nat.not_succ_le_self 4) ((wide T fun j => by simpa using hit (a j)).trans dim)

end
end Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier
