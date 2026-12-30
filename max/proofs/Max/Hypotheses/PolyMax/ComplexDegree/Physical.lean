import Max.Hypotheses.PolyMax.Annulus.Physical
import Max.Hypotheses.PolyMax.Annulus.Equations
import Max.Hypotheses.PolyMax.Annulus.Symmetry
import Max.Hypotheses.PolyMax.Sheet.Coordinates

/-! # The real-position part of a simple complex fiber -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Electrostatics Lift Sheet

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {s t : Signs n} {x y : Space} {z : Point n}

/-- The inverse distances are automatically real on this locus. -/
def RealPosition (z : Point n) : Prop := ∀ j, (z (.inl j)).im = 0

/-- Change the signs of the inverse distances, leaving the position fixed. -/
def signed (p : Fin n → Space) (s : Signs n) (x : Space) := sign s (physical p x)

@[simp] theorem signed_left (p : Fin n → Space) (s : Signs n) (x : Space) (j : Fin 3) :
    signed p s x (.inl j) = (x j : ℂ) := rfl

@[simp] theorem signed_right (p : Fin n → Space) (s : Signs n) (x : Space) (i : Fin n) :
    signed p s x (.inr i) =
      (if s i then 1 else -1) * (‖x - p i‖ : ℂ)⁻¹ := rfl

theorem recover (hx : ∀ i, x ≠ p i) (eq : signed p s x = signed p t y) :
    s = t ∧ x = y := by
  have e : x = y := by
    ext j
    exact Complex.ofReal_injective (congrFun eq (.inl j))
  subst y
  refine ⟨funext fun i => ?_,rfl⟩
  have h := congrFun eq (.inr i)
  rw [signed_right,signed_right] at h
  have ne : (‖x - p i‖ : ℂ) ≠ 0 := by simp [sub_ne_zero.mpr (hx i)]
  have same := mul_right_cancel₀ (inv_ne_zero ne) h
  cases l : s i <;> cases r : t i <;> first | rfl | norm_num [l,r] at same

/-- The real and complex sign actions agree. -/
theorem charges_complex (q : Fin n → ℝ) (s : Signs n) :
    Path.flip s (fun i => (q i : ℂ)) = fun i => (charges q s i : ℂ) := by
  ext i : 1
  cases e : s i <;> simp [charges,polarity,Path.flip,e]

theorem signed_iff :
    Simple (system p (fun i => (q i : ℂ))) (signed p s x) ↔
      Nondegenerate p (charges q s) x := by
  rw [← simple_iff,← charges_complex]
  constructor
  · intro h
    simpa only [signed,involutive s _] using simple_sign s h
  intro h
  have he : Path.flip s (Path.flip s (fun i => (q i : ℂ))) = fun i => (q i : ℂ) := by
    ext i : 1
    cases e : s i <;> simp [Path.flip,e]
  simpa only [signed,he] using simple_sign s h

theorem lift_of_real {a : Fin n → ℂ} (hz : system p a z = 0) (real : RealPosition z) :
    ∃ s x, z = signed p s x := by
  let x : Space := WithLp.toLp 2 fun j => (z (.inl j)).re
  have eq (j) : z (.inl j) = (x j : ℂ) := by
    apply Complex.ext
    · rfl
    exact real j
  have same : z ∘ Sum.inl = physical p x ∘ Sum.inl := funext eq
  have chooseSign (i) : ∃ b : Bool,
      z (.inr i) = (if b then 1 else -1) * (‖x - p i‖ : ℂ)⁻¹ := by
    have square := squares hz i
    rw [same,quad_physical] at square
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp square with e|e
    · exact ⟨true,by simp [← e,radii]⟩
    exact ⟨false,by simpa [radii] using congrArg Inv.inv e⟩
  choose s hs using chooseSign
  refine ⟨s,x,?_⟩
  funext i
  cases i with
  | inl j => exact eq j
  | inr i => exact hs i

/-- The simple roots with real spatial coordinates are exactly the disjoint
union of the regular equilibria over all signings, including repeated
strength vectors when some components vanish. -/
def realEquiv (p : Fin n → Space) (q : Fin n → ℝ) :
    (Σ s : Signs n, {x // Nondegenerate p (charges q s) x}) ≃
      {z // Simple (system p (fun i => (q i : ℂ))) z ∧ RealPosition z} := by
  refine Equiv.ofBijective (fun u =>
    ⟨signed p u.1 u.2.val,signed_iff.mpr u.2.property,fun _ => rfl⟩) ⟨?_,?_⟩
  · rintro ⟨s,x⟩ ⟨t,y⟩ eq
    obtain ⟨e,f⟩ := recover x.property.1.1
      (show signed p s x.val = signed p t y.val from congrArg Subtype.val eq)
    subst t
    exact congrArg (Sigma.mk s) (Subtype.ext f : x = y)
  rintro ⟨z,hz,real⟩
  obtain ⟨s,x,rfl⟩ := lift_of_real hz.root real
  exact ⟨⟨s,x,signed_iff.mp hz⟩,rfl⟩

end
end Max.Hypotheses.PolyMax.ComplexDegree
