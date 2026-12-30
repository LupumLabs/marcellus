import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionAxis
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionPoles

/-! # A signed axial source list with cancelling spectators

The other sources need cancel only on the two real axial segments.
Their transverse derivatives may be nonzero. Each active source has
a constant side on any connected component, although different
components can induce different numerator polynomials.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionResponse

open Electrostatics RayAngle RayPruneSectionGraph RayPruneSectionTrace
open RayPruneSectionAxis RayPruneSectionDenominator Set

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {f : Frame p q}
  {r R t u v : ℝ} {s : Finset (Fin n)} {a : Fin n → ℝ}

structure Data (f : Frame p q) (s : Finset (Fin n)) (a : Fin n → ℝ) (r R : ℝ) : Prop where
  aligned : f.e = f.e 0 • dir f.a
  sites : ∀ i ∈ s, p i = axis f (a i)
  separate : Separate s (fun i => (a i : ℂ)) r R
  cancel : ∀ t : ℝ, |t| ∈ Icc r R →
    ∑ i ∈ sᶜ, weight p q (axis f t) i • (axis f t - p i) = 0

def lineSum (s : Finset (Fin n)) (a q : Fin n → ℝ) (t : ℝ) :=
  ∑ i ∈ s, q i / |t - a i|^3 * (t - a i)

theorem exact (h : Data f s a r R) (ht : |t| ∈ Icc r R) :
    field p q (axis f t) = lineSum s a q t • f.e := by
  rw [field,← Finset.sum_add_sum_compl s,h.cancel t ht,add_zero,lineSum,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i hi
  have eq : axis f t - p i = (t-a i) • f.e := by rw [h.sites i hi,axis,axis,
    add_sub_add_left_eq_sub,sub_smul]
  rw [weight,dist_eq_norm,eq,norm_smul,Real.norm_eq_abs,f.test.weak.1,mul_one,smul_smul]

theorem straight (h : Data f s a r R) : Straight f r R := by
  intro t ht
  refine ⟨lineSum s a q t * f.e 0,?_⟩
  rw [exact h ht,← smul_smul]
  exact congrArg (fun v : Space => lineSum s a q t • v) h.aligned

theorem clearance (h : Data f s a r R) {i : Fin n} (hi : i ∈ s)
    (ht : |t| ∈ Icc r R) : t ≠ a i := by
  rintro rfl
  have gap := h.separate.gap i hi
  rw [Complex.norm_real,Real.norm_eq_abs] at gap
  rcases gap with low|high <;> linarith [h.separate.pos,ht.1,ht.2]

theorem side {A : Set ℝ} (ord : IsPreconnected A)
    (miss : ∀ t ∈ A, t ≠ v) (ht : t ∈ A) (hu : u ∈ A) : t < v ↔ u < v := by
  constructor
  · intro low
    by_contra! hi
    exact miss v (ord.ordConnected.out ht hu ⟨low.le,hi⟩) rfl
  intro low
  by_contra! hi
  exact miss v (ord.ordConnected.out hu ht ⟨low.le,hi⟩) rfl

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionResponse
