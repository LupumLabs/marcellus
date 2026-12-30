import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSection
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRuling

/-! # No common algebraic cone of small degree

The center is allowed to depend on the complete set of observations.
Use one plane in each coordinate direction, chosen away from the apex
and through a point off the cone. Each section is carried along the
rays through the center. When the center is one of the sites even
neutral arrays have the required line bound.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCone

open Electrostatics Set Module JointCurve JointNull JointSpan JointCharge JointHits
open Resolution Resolution.HeightApolloniusJet Resolution.HeightApolloniusDimension
open Resolution.HeightApolloniusCross Resolution.HeightApolloniusHilbert MvPolynomial
open JointPolynomial Filter Topology
open JointRuling JointTraces
open JointSection

set_option autoImplicit false
noncomputable section

variable {κ : Type} {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {I : Finset κ} {U B S : Finset Space} {g : κ → Space → Space}
  {P Q : Poly} {d N : ℕ}

variable {a : Space} {T : Set Space}

def rays (a : Space) (T : Set Space) :=
  {x | ∃ y ∈ T, y ≠ a ∧ ∃ t : ℝ, a + t • (y-a) = x}

theorem move (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (net : (∑ i, q i) ≠ 0 ∨ a ∈ range p) (h : Covered T) :
    Absent p q (rays a T) := by
  obtain ⟨ι,c,f,sub⟩ := h
  let U (i : ι) := rulings (fun _ => a) (fun s => f i s - a)
  have clear (j : ι) : Absent p q (U j) := by
    rcases net with h|⟨i,rfl⟩
    · exact lines hp hq h ..
    exact cone hp hq i _
  apply JointNull.countable U _ clear
  rintro _ ⟨y,hy,ne,t,rfl⟩
  obtain ⟨i,s,df,rfl⟩ := mem_iUnion.mp (sub hy)
  exact mem_iUnion.mpr ⟨i,s,t,differentiableAt_const _,df.sub_const _,sub_ne_zero.mpr ne,rfl⟩

def Radial (P : Poly) (a : Space) :=
  ∀ x ∈ sheet P, ∀ t : ℝ, t ≠ 0 → a + t • (x-a) ∈ sheet P

theorem cover (c : Radial P a) {z : Fin 3 → Space} (live : ∀ i, z i i ≠ a i) :
    sheet P ⊆ {a} ∪ ⋃ i : Fin 3, rays a {y ∈ sheet P | y i = z i i} := by
  intro x hx
  by_cases eq : x = a
  · exact Or.inl eq
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ a i := by
    by_contra! same
    exact eq (by ext j; exact same j)
  let t := (z i i - a i) / (x i - a i)
  have nz : t ≠ 0 := div_ne_zero (sub_ne_zero.mpr (live i)) (sub_ne_zero.mpr hi)
  let y := a + t • (x-a)
  have proj : y i = z i i := by
    change a i + t * (x i-a i) = z i i
    rw [show t * (x i - a i) = z i i - a i from div_mul_cancel₀ _ (sub_ne_zero.mpr hi)]
    ring
  refine Or.inr (mem_iUnion.mpr ⟨i,y,⟨c x hx t nz,proj⟩,?_,t⁻¹,?_⟩)
  · exact fun e => live i (proj.symm.trans (congrArg (fun w : Space => w i) e))
  unfold y
  rw [add_sub_cancel_left,inv_smul_smul₀ nz,add_sub_cancel]

theorem absent (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (net : (∑ i, q i) ≠ 0 ∨ a ∈ range p) (ne : P ≠ 0) (c : Radial P a) :
    Absent p q (sheet P) := by
  choose z good live using JointSection.choose ne a
  have pt : Absent p q {a} := by
    apply JointCurve.mono (curve p q (fun _ => a))
    rintro _ rfl
    exact ⟨0,differentiableAt_const _,rfl⟩
  exact JointCurve.mono (both pt (JointCurve.union fun i =>
    move hp hq net (slice ne (good i) i))) (cover c live)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCone
