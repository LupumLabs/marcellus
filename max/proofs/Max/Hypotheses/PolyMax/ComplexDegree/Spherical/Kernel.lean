import Max.Hypotheses.PolyMax.ComplexDegree.Spherical.Trace
import Max.Hypotheses.PolyMax.ComplexDegree.Spherical.Gram
import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Linear

/-! # Spherical averaging of signed Ptolemy directions -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Spherical

open Filter Topology Finset Annulus ComplexRoots
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open Lift Sheet Distance

variable {n D : ℕ} {p : Fin n → Space} {a : Fin n → ℂ}
  {h : Bounded (system p) D} {x y : Space} {z : Point n}

def forms (p : Fin n → Space) (y : Space) : Forms n :=
  fun i j => Angular.form y (p i) (p j)

def kernel (p : Fin n → Space) (s : Finset (Fin n)) (y : Space) (z : Point n) :=
  detector s (entries (forms p y) z)

theorem kernel_total (gp : General p) (four : 4 ≤ n) (ha : a ∈ Moments.locus h)
    (s : Finset (Fin n)) (y : Space) :
    Moments.trace h (kernel p s y) a = (degree n:ℂ) / 2^s.card :=
  total gp four ha s _

private theorem physical_entries (off : ∀ i, x ≠ p i) (y : Space) (i j : Fin n) :
    entries (forms p y) (physical p x) i j =
      (⟪ray x y (p i),ray x y (p j)⟫ : ℂ) := by
  rw [ray_inner (off _) (off _)]
  have spatial : physical p x ∘ Sum.inl = coords x := rfl
  simp only [entries,forms,radii,spatial,physical_right,inv_inv]
  simpa only [dist_eq_norm] using Angular.form_ratio x y (p i) (p j)

theorem physical_value (off : ∀ i, x ≠ p i) (s : Finset (Fin n)) (y : Space) :
    kernel p s y (physical p x) =
      (mean (likelihood s (fun i => ray x y (p i))) : ℂ) := by
  rw [kernel,← detector_gram]
  exact congrArg (detector s) (funext fun i => funext fun j => physical_entries off y i j)

theorem center (off : ∀ i, x ≠ p i) (s : Finset (Fin n)) :
    (kernel p s x (physical p x)).re = 1 / ((s.card:ℝ)+1) := by
  simp only [physical_value off,ray_self,mean_constant s pole norm_pole,Complex.ofReal_re]

private theorem signed_entries (off : ∀ i, x ≠ p i) (y : Space) (u : Signs n) (i j : Fin n) :
    entries (forms p y) (signed p u x) i j =
      (⟪directions p x y u i,directions p x y u j⟫ : ℂ) := by
  rw [directions,directions,real_inner_smul_left,real_inner_smul_right]
  push_cast
  rw [← physical_entries off]
  have spatial : signed p u x ∘ Sum.inl = physical p x ∘ Sum.inl := rfl
  have rs : radii (signed p u x) = Path.flip u (radii (physical p x)) := radii_sign _ _
  simp only [entries,spatial,rs,Path.flip,polarity]
  cases u i <;> cases u j <;> simp [div_neg_eq_neg_div]

theorem signed_value (off : ∀ i, x ≠ p i) (s : Finset (Fin n)) (y : Space) (u : Signs n) :
    kernel p s y (signed p u x) =
      (mean (likelihood s (directions p x y u)) : ℂ) := by
  rw [kernel,← detector_gram]
  exact congrArg (detector s) (funext fun i => funext fun j => signed_entries off y u i j)

theorem real_range (hz : system p a z = 0) (real : RealPosition z)
    (s : Finset (Fin n)) (away : ∀ i, y ≠ p i) :
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧ kernel p s y z = (v : ℂ) := by
  obtain ⟨u,x,rfl⟩ := lift_of_real hz real
  have off (i) : x ≠ p i := by
    intro eq
    exact active hz i (by simp [eq])
  have range := mean_range s _ (fun i _ => (directions_unit off away u i).le)
  exact ⟨_,range.1,range.2,signed_value off s y u⟩

end
end Max.Hypotheses.PolyMax.ComplexDegree.Spherical
