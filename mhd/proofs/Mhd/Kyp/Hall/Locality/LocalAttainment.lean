import Mhd.Kyp.Hall.Locality.RadiusCost
import Mhd.Kyp.Hall.Locality.AutomaticWindow
import Mhd.Kyp.Hall.Locality.LiveAverage

/-!
# Attainment at fixed radius

The ambient storage can be unbounded on inputs outside the live space.
On live inputs its action lies in a compact box. The range of the restriction
map is finite dimensional, so pointwise limits still have realizations
with the prescribed linear constraints.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Matrix Mhd.HallCycle Filter Topology

variable {m : ℕ}

private abbrev Action (m : ℕ) := {x : State m // Live x} → State m

private def restrictLive (V : Submodule ℝ (Storage m)) : V →ₗ[ℝ] Action m where
  toFun B x := B.val *ᵥ x.val
  map_add' B D := by funext x; exact add_mulVec B.val D.val x.val
  map_smul' a B := by funext x; exact smul_mulVec a B.val x.val

section
variable [NeZero (2*m)]

/-- Test the positive form at twice the input minus its image.
The upper bound at the image uses preservation. -/
private theorem image_bound {B : Storage m} {c l : ℝ} (hp : Preserves B) (hs : LiveSymm B)
    (hw : Weak c l B) (x : State m) (hx : Live x) :
    (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤ 4*(x ⬝ᵥ x) := by
  have b (w : State m) (h : Live w) :
      0 ≤ w ⬝ᵥ (B *ᵥ w) ∧ w ⬝ᵥ (B *ᵥ w) ≤ 2*(w ⬝ᵥ w) := by
    by_cases hn : w = 0
    · simp [hn]
    obtain ⟨lo,hi⟩ := Window.physical hw hs w h hn
    exact ⟨le_trans (by have := Window.positive hn; positivity) lo.le,hi.le⟩
  have hy := hp x hx
  have h := (b ((2:ℝ) • x - B *ᵥ x) (by
    intro i
    rw [dotProduct_sub,dotProduct_smul,hx i,hy i,smul_zero,sub_zero])).1
  simp only [mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,hs x _ hx hy] at h
  linarith only [h,(b x hx).2,(b _ hy).2]

private def bound (x : {x : State m // Live x}) : State m :=
  fun _ => Real.sqrt (4*(x.val ⬝ᵥ x.val))

private theorem restricted_bound {V : Submodule ℝ (Storage m)} {B : V} {c l : ℝ}
    (hp : Preserves B.val) (hs : LiveSymm B.val) (hw : Weak c l B.val) :
    restrictLive V B ∈ Set.Icc (-bound) bound := by
  have e (x : {x : State m // Live x}) (i : Index m) :
      (restrictLive V B x i)^2 ≤ 4*(x.val ⬝ᵥ x.val) := by
    apply le_trans _ (image_bound hp hs hw x.val x.property)
    rw [sq]
    exact Finset.single_le_sum (f := fun j => (B.val *ᵥ x.val) j * (B.val *ᵥ x.val) j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  exact ⟨fun x i => (abs_le.mp (Real.abs_le_sqrt (e x i))).1,
    fun x i => (abs_le.mp (Real.abs_le_sqrt (e x i))).2⟩

/-- Weak feasibility is closed in the rate for every linear family of
live-preserving, live-symmetric storage matrices. -/
theorem isClosed_weak_of_preserving (V : Submodule ℝ (Storage m))
    (hV : ∀ B ∈ V, Preserves B ∧ LiveSymm B) (c : ℝ) :
    IsClosed {l | ∃ B ∈ V, Weak c l B} := by
  let K := Set.Icc (-bound) bound ∩ ((restrictLive V).range : Set (Action m))
  have hc : IsCompact K :=
    isCompact_Icc.inter_right (restrictLive V).range.closed_of_finiteDimensional
  apply isClosed_of_closure_subset
  intro l hl
  by_contra hn
  have bad : ∀ᶠ L in 𝓝 l, ∀ f ∈ K, ∀ D : V, restrictLive V D = f → ¬Weak c L D.val := by
    apply hc.eventually_forall_of_forall_eventually
    intro f hf
    obtain ⟨B,rfl⟩ := LinearMap.mem_range.mp hf.2
    have h : ¬Weak c l B.val := fun h => hn ⟨B.val,B.property,h⟩
    unfold Weak at h
    push Not at h
    obtain ⟨x,hx,hneg⟩ := h
    let P (z : ℝ × Action m) :=
      let y := z.2 ⟨x,hx⟩
      supply x + 4*z.1*(y ⬝ᵥ G c x) - 15/4 *
        ∑ i : Fin (2*m), ((y (2,i) - 6/5*x (2,i))^2 + (y (3,i) - 6/5*x (3,i))^2)
    have ht : Continuous P := by unfold P dotProduct; fun_prop
    have hP : P (l,restrictLive V B) < 0 := hneg
    filter_upwards [ht.continuousAt.eventually (gt_mem_nhds hP)] with z hz
    rintro D hD hw
    have he : P (z.1,restrictLive V D) < 0 := by rw [hD]; exact hz
    exact he.not_ge (hw x hx)
  obtain ⟨L,⟨B,hB,hw⟩,hL⟩ := ((mem_closure_iff_frequently.mp hl).and_eventually bad).exists
  obtain ⟨hp,hs⟩ := hV B hB
  let D : V := ⟨B,hB⟩
  exact hL _ ⟨restricted_bound (B := D) hp hs hw,LinearMap.mem_range_self _ D⟩ D rfl hw

end

def radiusFamily (m R : ℕ) : Submodule ℝ (Storage m) where
  carrier := {B | Radius R B ∧ Preserves B ∧ LiveSymm B}
  zero_mem' := by
    refine ⟨fun _ _ _ => rfl,fun _ _ _ => ?_,fun _ _ _ _ => ?_⟩ <;> simp
  add_mem' := by
    rintro B D ⟨hr,hp,hs⟩ ⟨hr',hp',hs'⟩
    refine ⟨fun i j h => ?_,fun x hx b => ?_,fun x y hx hy => ?_⟩
    · rw [Matrix.add_apply,hr i j h,hr' i j h,add_zero]
    · rw [add_mulVec,dotProduct_add,hp x hx b,hp' x hx b,add_zero]
    · rw [add_mulVec,add_mulVec,dotProduct_add,add_dotProduct,hs x y hx hy,hs' x y hx hy]
  smul_mem' := by
    rintro a B ⟨hr,hp,hs⟩
    refine ⟨fun i j h => ?_,fun x hx b => ?_,fun x y hx hy => ?_⟩
    · rw [Matrix.smul_apply,hr i j h,smul_zero]
    · rw [smul_mulVec,dotProduct_smul,hp x hx b,smul_zero]
    · rw [smul_mulVec,smul_mulVec,dotProduct_smul,smul_dotProduct,hs x y hx hy]

/-- Every nonempty weak rate set at a fixed radius contains its infimum.
The original witnesses need neither preserve the live space nor be invariant
under translations. -/
theorem local_weak_attained {m R : ℕ} (hm : 3 ≤ m) (hn : (localWeakRates m R).Nonempty) :
    sInf (localWeakRates m R) ∈ localWeakRates m R := by
  haveI : NeZero (2*m) := ⟨by omega⟩
  have pos : 0 < sInf (localWeakRates m R) := by
    apply lt_of_lt_of_le (show 0 < Real.sqrt (147/32) * (m:ℝ)^2 / Real.pi^2 by positivity)
    apply le_csInf hn
    rintro l ⟨hl,inst,B,_,hs,hw⟩
    exact (rate_floor hm ⟨hl,inst,0,B,hs,hw⟩).le
  have hc := isClosed_weak_of_preserving (radiusFamily m R) (fun _ h => h.2) 0
  have h := csInf_mem_closure hn ⟨0,fun _ hl => hl.1.le⟩
  have sub : localWeakRates m R ⊆ {l | ∃ B ∈ radiusFamily m R, Weak 0 l B} := by
    rintro l ⟨_,inst,B,hr,hs,hw⟩
    obtain ⟨A,hr',hp',hs',hw'⟩ := weak_average hr hs hw
    exact ⟨A,⟨hr',hp',hs'⟩,hw'⟩
  obtain ⟨B,⟨hr,_,hs⟩,hw⟩ := closure_minimal sub hc h
  exact ⟨pos,inferInstance,B,hr,hs,hw⟩

end
end Mhd.Kyp.Hall.Model.Cycle
