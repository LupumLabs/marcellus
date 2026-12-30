import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusSigns
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBlocks

/-! # A fixed set of observations determining all low-degree choices

Select the retained rows and at most max(1,4r) markers before any
squared function is given. Two degree-r rational functions with the
same square on the entire population agree on all retained positions
if they agree and are nonzero at the markers. The exception price
is polynomial in the site count and r, independent of the number of
different squared functions being tested.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusMarkers

open HeightApolloniusJet HeightApolloniusRestriction HeightApolloniusCore
open HeightApolloniusFactors HeightApolloniusCoprime HeightApolloniusThin
open HeightApolloniusSigns HeightApolloniusBlocks Set

set_option autoImplicit false
noncomputable section

variable {S T : Set Space} {r n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {L : Finset (Fin n)} {f g : Space → ℝ}

def toll (r n m : ℕ) := 4*r*(2*price (4*r) n m)

def Identifies (S T : Set Space) (R : Finset Space) (r : ℕ) :=
  ∀ f g, Choice S r f → Choice S r g → (∀ y ∈ S, f y ^ 2 = g y ^ 2) →
    (∀ y ∈ R, f y ≠ 0) → EqOn f g R → EqOn f g T

def Linked (S : Set Space) (r : ℕ) (x z : Space) :=
  ∀ f g, Choice S r f → Choice S r g → (∀ y ∈ S, f y ^ 2 = g y ^ 2) →
    f x * g z = g x * f z

def Represents (S T : Set Space) (R : Finset Space) (r : ℕ) :=
  ∀ x ∈ T, ∃ z ∈ R, Linked S r x z

theorem identifies {R : Finset Space} (h : Represents S T R r) : Identifies S T R r := by
  intro f g a b sq nz sameAt x hx
  obtain ⟨z,hz,link⟩ := h x hx
  have eq := link f g a b sq
  rw [← sameAt hz] at eq
  exact mul_right_cancel₀ (nz z hz) eq

theorem cross (h : Pair T f g) {x z : Space} (hx : x ∈ T) (hz : z ∈ T) :
    f x * g z = g x * f z := by
  rcases h with ok | neg
  · rw [ok hx,ok hz]
  rw [neg _ hx,neg _ hz]
  ring

theorem linked {x z : Space} (u : United S (4*r) x z) (hx : x ∈ S) (hz : z ∈ S) :
    Linked S r x z := by
  intro f g a b sq
  obtain ⟨R,deg,vanish,zero,force⟩ := comparison a b sq
  by_cases e : R = 0
  · exact cross (zero e) hx hz
  have eq : Equation S (4*r) R := ⟨e,deg,vanish⟩
  obtain ⟨A,ir,ax,az,div⟩ := u.resolve_left (fun h => h ⟨R,eq⟩)
  exact cross (force A ir (div _ eq)) ⟨hx,ax⟩ ⟨hz,az⟩

theorem markers (ev : Population p q L S) (r : ℕ) :
    ∃ T ⊆ S, (S \ T).encard ≤ toll r n L.card ∧
      ∃ R : Finset Space, (R : Set Space) ⊆ T ∧ R.card ≤ max 1 (4*r) ∧ Represents S T R r := by
  obtain ⟨T,sub,cap,R,inc,num,rep⟩ := HeightApolloniusBlocks.select ev (4*r)
  refine ⟨T,sub,cap,R,inc,num,?_⟩
  intro x hx
  obtain ⟨z,hz,u⟩ := rep x hx
  exact ⟨z,hz,linked u (sub hx) (sub (inc hz))⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusMarkers
