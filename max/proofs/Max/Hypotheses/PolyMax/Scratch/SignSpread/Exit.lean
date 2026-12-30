import Max.Hypotheses.PolyMax.Scratch.SignSpread.Sheet

/-! # A unique exit can account for at most one initial point

Suppose that during a time interval V a continuous gauge never equals
a threshold R, and solutions with gauge less than R are unique at each
time. Two components through time zero cannot both reach that region.
Compare the two witnesses at the earlier of the two observed times.
This does not assume a common limit time, or monotone motion in space.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.Exit

open Set Topology Function

set_option autoImplicit false
noncomputable section

variable {X : Type*} [TopologicalSpace X] [T2Space X] {f : X → unitInterval}
  {V : Set unitInterval} {x y u v : X} {g : X → ℝ} {R : ℝ}

theorem band (map : IsLocalHomeomorph f) (x : X) (iv : OrdConnected V) :
    IsPreconnected (connectedComponent x ∩ f ⁻¹' V) := by
  letI : Nonempty X := ⟨x⟩
  let C := connectedComponent x
  have h : Sheet.Patch f C :=
    ⟨Interval.components map x,isPreconnected_connectedComponent,Sheet.injective map x⟩
  have con := ((h.con.image _ map.continuous.continuousOn).ordConnected.inter iv).isPreconnected
  have eq : invFunOn f C '' (f '' C ∩ V) = C ∩ f ⁻¹' V := by
    ext z
    constructor
    · rintro ⟨t,⟨ht,vt⟩,rfl⟩
      exact ⟨invFunOn_mem ht,show f (invFunOn f C t) ∈ V by rwa [invFunOn_eq ht]⟩
    rintro ⟨hz,hv⟩
    exact ⟨f z,⟨mem_image_of_mem _ hz,hv⟩,h.inj.leftInvOn_invFunOn hz⟩
  exact eq ▸ con.image _ ((Sheet.inverse map h).mono inter_subset_left)

structure Unique (f : X → unitInterval) (V : Set unitInterval) (g : X → ℝ) (R : ℝ) :
    Prop where
  interval : OrdConnected V
  continuous : Continuous g
  barrier : ∀ z, f z ∈ V → g z ≠ R
  single : ∀ a b, f a ∈ V → f a = f b → g a < R → g b < R → a = b

def Reaches (f : X → unitInterval) (V : Set unitInterval) (g : X → ℝ) (R : ℝ) (x : X) :=
  ∃ u ∈ connectedComponent x, f u ∈ V ∧ g u < R

theorem earlier (map : IsLocalHomeomorph f) (h : Unique f V g R)
    (start : f x = 0) (endpt : f y = 0)
    (au : u ∈ connectedComponent x) (iv : f u ∈ V) (gu : g u < R)
    (bv : v ∈ connectedComponent y) (jv : f v ∈ V) (gv : g v < R)
    (le : f u ≤ f v) : x = y := by
  have low : f y ≤ f u := by rw [endpt]; exact unitInterval.nonneg _
  obtain ⟨z,hz,eq⟩ := isPreconnected_connectedComponent.intermediate_value
    mem_connectedComponent bv map.continuous.continuousOn (show f u ∈ Icc (f y) (f v) from ⟨low,le⟩)
  have small : g z < R := by
    by_contra! big
    obtain ⟨w,hw,cross⟩ := (band map y h.interval).intermediate_value
      ⟨bv,jv⟩ ⟨hz,show f z ∈ V by rwa [eq]⟩ h.continuous.continuousOn
      (show R ∈ Icc (g v) (g z) from ⟨gv.le,big⟩)
    exact h.barrier w hw.2 cross
  have same := h.single u z iv eq.symm gu small
  have uy : u ∈ connectedComponent y := same.symm ▸ hz
  have pair := (connectedComponent_eq au).trans (connectedComponent_eq uy).symm
  exact Sheet.injective map x mem_connectedComponent (pair.symm ▸ mem_connectedComponent)
    (start.trans endpt.symm)

theorem one (map : IsLocalHomeomorph f) (h : Unique f V g R)
    (start : f x = 0) (endpt : f y = 0)
    (a : Reaches f V g R x) (b : Reaches f V g R y) : x = y := by
  obtain ⟨u,au,iv,gu⟩ := a
  obtain ⟨v,bv,jv,gv⟩ := b
  rcases le_total (f u) (f v) with le|le
  · exact earlier map h start endpt au iv gu bv jv gv le
  exact (earlier map h endpt start bv jv gv au iv gu le).symm

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.Exit
