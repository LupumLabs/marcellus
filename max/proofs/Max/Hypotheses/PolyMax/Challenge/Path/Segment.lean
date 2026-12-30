import Max.Hypotheses.PolyMax.Challenge.Path.Frame
import Mathlib.Algebra.Module.Submodule.Union

/-! # A straight segment to a line without interior rank loss

Interpolate the terminal scalar coordinates on a maximal independent
frame. Choose the direction of the line in the nonnegative half-space
of the resulting linear functional. On the frame the motion of the
differences is then a rank-one update of a positive multiple of the
identity. Avoid the finitely many pair directions to prevent collisions.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Path

open Set Module
open scoped Pointwise

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space}

private theorem axis {ι : Type} [Finite ι] [Nonempty ι] (w : ι → Space)
    (L : Space →ₗ[ℝ] ℝ) :
    ∃ e : Space, ‖e‖ = 1 ∧ 0 ≤ L e ∧ ∀ i, e ∉ ℝ ∙ w i := by
  let S (a : ι) := ℝ ∙ w a
  have proper (a) : S a ≠ ⊤ := by
    have h : finrank ℝ (S a) ≤ 1 := finrank_span_le_card ({w a} : Set Space)
    intro eq
    rw [eq,finrank_top,show finrank ℝ Space = 3 by simp [Space]] at h
    omega
  obtain ⟨u,avoid⟩ := Submodule.exists_forall_notMem_of_forall_ne_top S proper
  have nz : u ≠ 0 := by
    intro eq
    subst u
    exact avoid (Classical.arbitrary ι) (Submodule.zero_mem _)
  let v := ‖u‖⁻¹ • u
  have unit : ‖v‖ = 1 := by
    rw [show v = ‖u‖⁻¹ • u from rfl,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz)
  have miss (i) : v ∉ ℝ ∙ w i := by
    intro h
    have m := (S i).smul_mem ‖u‖ h
    rw [show v = ‖u‖⁻¹ • u from rfl,smul_inv_smul₀ (norm_ne_zero_iff.mpr nz)] at m
    exact avoid _ m
  rcases le_total 0 (L v) with he|he
  · exact ⟨v,unit,he,miss⟩
  exact ⟨-v,by simpa using unit,by simpa using he,fun i hv => miss i
    (by simpa using (S i).neg_mem hv)⟩

private def shear (L : Space →ₗ[ℝ] ℝ) (e : Space) (t : ℝ) :=
  (1-t) • (LinearMap.id : Space →ₗ[ℝ] Space) + t • L.smulRight e

private theorem shear_injective {L : Space →ₗ[ℝ] ℝ} {e : Space} {t : ℝ} (side : 0 ≤ L e)
    (ht : t ∈ Ico (0:ℝ) 1) : LinearMap.ker (shear L e t) = ⊥ := by
  refine LinearMap.ker_eq_bot'.mpr fun v hv => ?_
  change (1-t) • v + t • (L v • e) = 0 at hv
  have pos : 0 < 1-t + t*L e := add_pos_of_pos_of_nonneg (sub_pos.mpr ht.2) (mul_nonneg ht.1 side)
  have co : (1-t + t*L e) * L v = 0 := by
    have eq := congrArg L hv
    simp only [map_add,map_smul,smul_eq_mul,map_zero] at eq
    nlinarith
  have van := (mul_eq_zero.mp co).resolve_left pos.ne'
  rw [van,zero_smul,smul_zero,add_zero] at hv
  exact (smul_eq_zero.mp hv).resolve_left (sub_pos.mpr ht.2).ne'

def move (p : Fin n → Space) (b : Fin n → ℝ) (e : Space) (t : ℝ) (i : Fin n) : Space :=
  (1-t) • p i + t • (b i • e)

private theorem injective (hp : Function.Injective p) {e : Space}
    (miss : ∀ i j, e ∉ ℝ ∙ (p i - p j)) (b : Fin n → ℝ) {t : ℝ} (ht : t < 1) :
    Function.Injective (move p b e t) := by
  intro i j eq
  have h : (1-t) • (p i - p j) = (t*(b j-b i)) • e := by
    unfold move at eq
    rw [smul_sub,mul_smul,sub_smul (b j) (b i),smul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using eq)
  by_cases zero : t*(b j-b i) = 0
  · rw [zero,zero_smul] at h
    exact hp (sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left (sub_pos.mpr ht).ne'))
  apply (miss i j _).elim
  exact Submodule.mem_span_singleton.mpr ⟨(t*(b j-b i))⁻¹ * (1-t),by
    rw [mul_smul,h,inv_smul_smul₀ zero]⟩

private theorem interpolate {ι : Type} {v : ι → Space} (li : LinearIndependent ℝ v)
    (b : ι → ℝ) : ∃ L : Space →ₗ[ℝ] ℝ, ∀ i, L (v i) = b i := by
  obtain ⟨R,inv⟩ := (Finsupp.linearCombination ℝ v).exists_leftInverse_of_injective
    (linearIndependent_iff_ker.mp li)
  refine ⟨(Finsupp.linearCombination ℝ b).comp R,fun i => ?_⟩
  have eq := LinearMap.congr_fun inv (Finsupp.single i 1)
  simp only [LinearMap.comp_apply,LinearMap.id_apply,Finsupp.linearCombination_single,one_smul] at eq
  simp only [LinearMap.comp_apply,eq,Finsupp.linearCombination_single,one_smul]

private theorem direction {ι : Type} [Nonempty ι] (a : ι → Fin n)
    (hi : AffineIndependent ℝ (p ∘ a)) (b : Fin n → ℝ) :
    ∃ L : Space →ₗ[ℝ] ℝ, ∀ e, 0 ≤ L e → ∀ t ∈ Ico (0:ℝ) 1,
      AffineIndependent ℝ (move p b e t ∘ a) := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ j] at hi
  obtain ⟨L,matchL⟩ := interpolate hi (fun i => b (a i.val) - b (a j))
  refine ⟨L,fun e side t ht => ?_⟩
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ j]
  convert! hi.map' (shear L e t) (shear_injective side ht) using 1
  ext i : 1
  rw [Function.comp_apply]
  change _ = (1-t) • (p (a i) - p (a j)) + t • (L (p (a i) - p (a j)) • e)
  have h : L (p (a i) - p (a j)) = b (a i) - b (a j) := matchL i
  rw [h,smul_sub,sub_smul (b (a i)) (b (a j)),smul_sub]
  exact add_sub_add_comm _ _ _ _

/-- Avoid one more direction, for example the initial dipole. -/
theorem Frame.segment_avoiding (hn : 0 < n) (hp : Function.Injective p)
    (h : Frame p) (b : Fin n → ℝ) (d : Space) :
    ∃ e : Space, ‖e‖ = 1 ∧ e ∉ ℝ ∙ d ∧ ∀ t ∈ Ico (0:ℝ) 1,
      Function.Injective (move p b e t) ∧ Frame (move p b e t) := by
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  suffices ∃ L : Space →ₗ[ℝ] ℝ, ∀ e, 0 ≤ L e → ∀ t ∈ Ico (0:ℝ) 1,
      Frame (move p b e t) by
    obtain ⟨L,retain⟩ := this
    let w (a : Option (Fin n × Fin n)) := a.elim d (fun i => p i.1 - p i.2)
    obtain ⟨e,u,side,miss⟩ := axis w L
    exact ⟨e,u,miss none,fun t ht =>
      ⟨injective hp (fun i j => miss (some (i,j))) b ht.2, retain e side t ht⟩⟩
  rcases h with ⟨a,hi⟩ | hi
  · obtain ⟨L,good⟩ := direction a hi b
    exact ⟨L,fun e side t ht => Or.inl ⟨a,good e side t ht⟩⟩
  obtain ⟨L,good⟩ := direction (p := p) id hi b
  exact ⟨L,fun e side t ht => Or.inr (good e side t ht)⟩

theorem Frame.segment (hn : 0 < n) (hp : Function.Injective p)
    (h : Frame p) (b : Fin n → ℝ) :
    ∃ e : Space, ‖e‖ = 1 ∧ ∀ t ∈ Ico (0:ℝ) 1,
      Function.Injective (move p b e t) ∧ Frame (move p b e t) := by
  obtain ⟨e,u,_,move⟩ := h.segment_avoiding hn hp b 0
  exact ⟨e,u,move⟩

end
end Max.Hypotheses.PolyMax.Challenge.Path
