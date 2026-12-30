import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBlocks

/-! # A common alternative at an observation and its marker

A finite menu of equations may be ambiguous and have arbitrary
cardinality. Charge the sum of degrees. If some alternative holds
at every point of the original sample, one alternative holds both
at the selected observation and its preassigned marker. Consequently
even infinitely many deterministic menus using that same sample
give at most max(1,d) distinct signatures on the retained positions.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusAlternatives

open HeightApolloniusJet HeightApolloniusRestriction HeightApolloniusFactors
open HeightApolloniusCoprime HeightApolloniusBlocks MvPolynomial Set

set_option autoImplicit false
noncomputable section

variable {S T : Set Space} {x z : Space} {d : ℕ} {ι : Type*} {F : Finset ι}
  {P : ι → Poly} {R : Finset Space}

def Menu (S : Set Space) (d : ℕ) (F : Finset ι) (P : ι → Poly) :=
  (∑ i ∈ F, (P i).totalDegree) ≤ d ∧ ∀ y ∈ S, ∃ i ∈ F, read y (P i) = 0

def Codes (S : Set Space) (d : ℕ) (g : Space → ι) : Prop :=
  ∃ (F : Finset ι) (P : ι → Poly), Menu S d F P ∧
    ∀ y ∈ S, ∀ i ∈ F, read y (P i) = 0 → g y = i

theorem shared (u : United S d x z) (h : Menu S d F P) :
    ∃ i ∈ F, read x (P i) = 0 ∧ read z (P i) = 0 := by
  classical
  let W := ∏ i ∈ F, P i
  by_cases zero : W = 0
  · obtain ⟨i,hi,e⟩ := Finset.prod_eq_zero_iff.mp zero
    exact ⟨i,hi,by rw [e,map_zero],by rw [e,map_zero]⟩
  have eq : Equation S d W := by
    refine ⟨zero,(totalDegree_finsetProd ..).trans h.1,?_⟩
    intro y hy
    obtain ⟨i,hi,e⟩ := h.2 y hy
    rw [show W = _ from rfl,map_prod]
    exact Finset.prod_eq_zero hi e
  obtain ⟨A,ir,ax,az,div⟩ := u.resolve_left (fun a => a ⟨W,eq⟩)
  obtain ⟨i,hi,B,e⟩ := (ir.prime.dvd_finsetProd_iff P).mp (div W eq)
  refine ⟨i,hi,?_,?_⟩
  · rw [e,map_mul,show read x A = 0 from ax,zero_mul]
  rw [e,map_mul,show read z A = 0 from az,zero_mul]

theorem same {g : Space → ι} (u : United S d x z) (hx : x ∈ S) (hz : z ∈ S)
    (h : Codes S d g) : g x = g z := by
  obtain ⟨_,_,m,p⟩ := h
  obtain ⟨i,hi,a,b⟩ := shared u m
  exact (p x hx i hi a).trans (p z hz i hi b).symm

theorem signatures {κ : Type*} (sub : T ⊆ S) (inc : (R : Set Space) ⊆ T)
    (link : Representatives S T R d) (g : κ → Space → ι) (h : ∀ i, Codes S d (g i)) :
    (fun x i => g i x) '' T = (fun x i => g i x) '' (R : Set Space) := by
  refine Subset.antisymm ?_ (image_mono inc)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨z,hz,u⟩ := link _ hx
  exact ⟨z,hz,funext fun i => (same u (sub hx) (sub (inc hz)) (h i)).symm⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusAlternatives
