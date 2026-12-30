import Max.Hypotheses.PolyMax.Bidegree.Interpolation
import Max.Hypotheses.PolyMax.Bidegree.Model
import Max.Hypotheses.PolyMax.Bidegree.Pencil
import Max.Hypotheses.PolyMax.Bidegree.Truncated.Basic

/-! # Counting branches by deformation

For a branch of F + t M = 0, a multiple f of a model equation admits
a correction g of the same degree with t f + g vanishing on the branch.
This linear condition also covers the model's spanning representatives
if we work modulo their sampled values. The exceptional parameters are
finite at any fixed interpolation degree.
-/

namespace Max.Hypotheses.PolyMax.Bidegree

open Set Filter
open scoped Pointwise

set_option autoImplicit false
noncomputable section

variable {α β ι : Type}

open Topology

variable {J : Type*} {d : Degree}

private def samples (N : Finset (Form α β)) (z : ℝ → J → Point α β) (t : ℝ) :=
  Submodule.span ℝ (range (fun e : N => eval (z t) e))

private def correctable (d : Degree) (N : Finset (Form α β)) (z : ℝ → J → Point α β) :
    Submodule ℝ (Form α β) where
  carrier := {f | ∃ g ∈ level α β d,
    ∀ᶠ t in 𝓝 (0 : ℝ), eval (z t) (t • f + g) ∈ samples N z t}
  zero_mem' := ⟨0,Submodule.zero_mem _,Eventually.of_forall fun _ => by simp⟩
  add_mem' := by
    rintro f g ⟨a,ha,hf⟩ ⟨b,hb,hg⟩
    refine ⟨a+b,Submodule.add_mem _ ha hb,?_⟩
    filter_upwards [hf,hg] with t u v
    rw [smul_add,add_add_add_comm,map_add]
    exact Submodule.add_mem _ u v
  smul_mem' := by
    rintro c f ⟨a,ha,hf⟩
    refine ⟨c • a,Submodule.smul_mem _ _ ha,?_⟩
    filter_upwards [hf] with t u
    rw [smul_comm,← smul_add,map_smul]
    exact Submodule.smul_mem _ c u

private theorem sample_mem {N : Finset (Form α β)} {z : ℝ → J → Point α β}
    (f : Form α β) (hf : f ∈ N) : f ∈ correctable d N z := by
  refine ⟨0,Submodule.zero_mem _,Eventually.of_forall fun t => ?_⟩
  rw [add_zero,map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨f,hf⟩,rfl⟩)

variable {D : ι → Degree} {F : Point α β → ι → ℝ} {M : ι → Row α β}
    {z : ℝ → J → Point α β}

private theorem rows (deg : ∀ i, (fun p => F p i) ∈ level α β (M i).d)
    (roots : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j i, F (z t j) i + t * (M i).f (z t j) = 0)
    (N : Finset (Form α β)) : Contains (correctable d N z) d (range M) := by
  rintro _ ⟨i,rfl⟩ e le g hg
  refine ⟨_,mono le (mul (deg i) hg),?_⟩
  filter_upwards [roots] with t eq
  convert Submodule.zero_mem (samples N z t) using 1
  ext j
  change t * ((M i).f (z t j) * g (z t j)) + F (z t j) i * g (z t j) = 0
  rw [← mul_assoc,← add_mul,add_comm,eq,zero_mul]

/-- It suffices to reduce at one degree where the samples interpolate. -/
theorem count_branches_at [Finite α] [Finite β] [Fintype J] {k : ℕ}
    (red : ReducesAt (range M) d k)
    (deg : ∀ i, (fun p => F p i) ∈ level α β (M i).d)
    (interp : ∀ᶠ t in 𝓝 (0 : ℝ), Interpolates (z t) d)
    (roots : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j i, F (z t j) i + t * (M i).f (z t j) = 0) :
    Fintype.card J ≤ k := by
  obtain ⟨N,size,cover⟩ := red
  let E := level α β d
  have rel : E ≤ correctable d N z := cover _ (rows deg roots N) sample_mem
  have good := pencil (fun t => (eval (z t)).comp E.subtype) (samples N z) (by
    intro f
    obtain ⟨g,hg,ok⟩ := rel f.property
    exact ⟨⟨g,hg⟩,ok⟩)
  obtain ⟨t,all,onto⟩ := (good.and (interp.filter_mono nhdsWithin_le_nhds)).exists
  exact (onto.card_le N (fun f hf => all ⟨f,hf⟩)).trans size

/-- A deformation into a system with a known reduction budget suffices.
Only the selected real branches must persist. -/
theorem count_branches [Finite α] [Finite β] [Fintype J] {k : ℕ}
    (red : Reduces (range M) k)
    (deg : ∀ i, (fun p => F p i) ∈ level α β (M i).d)
    (distinct : ∀ᶠ t in 𝓝 (0 : ℝ), Function.Injective (z t))
    (roots : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j i, F (z t j) i + t * (M i).f (z t j) = 0) :
    Fintype.card J ≤ k := by
  obtain ⟨m,red⟩ := red
  let r := m + Fintype.card J
  have le : Fintype.card J ≤ r := Nat.le_add_left _ _
  exact count_branches_at (d := (r,r)) (red (r,r) (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    deg (distinct.mono fun _ inj => interpolates_of_injective inj ⟨le,le⟩) roots

end
end Max.Hypotheses.PolyMax.Bidegree
