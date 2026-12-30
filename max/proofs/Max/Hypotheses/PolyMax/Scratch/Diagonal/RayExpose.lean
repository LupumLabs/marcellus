import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasCharge

/-! # A line through strictly exposed field values

Each position carries its own strict supporting functional against
every other position. On any affine line, two distinct positions
must have opposite strict signs on the line direction. This pays
at most two per direction even when the line is nearly tangent.
The conclusion concerns physical positions, counting preimages.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExpose

open Electrostatics RayAngle RayAtlas RayIntegral RayPartition RayBudget RaySurface
open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {F : Space → Space} {S T : Set Space}
  {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

def Supports (S : Set Space) (F : Space → Space) :=
  ∀ x ∈ S, ∃ e : Space, ∀ y ∈ S, y ≠ x → 0 < ⟪e,F y - F x⟫

theorem line (h : Supports S F) (c d : Space)
    (all : ∀ y ∈ T, y ∈ S ∧ ∃ r : ℝ, F y = c + r • d) : T.encard ≤ 2 := by
  classical
  have choose (x : Space) : ∃ e : Space, x ∈ S → ∀ y ∈ S, y ≠ x → 0 < ⟪e,F y - F x⟫ := by
    by_cases hx : x ∈ S
    · obtain ⟨e,ok⟩ := h x hx
      exact ⟨e,fun _ => ok⟩
    exact ⟨0,fun k => (hx k).elim⟩
  choose e support using choose
  let sign (x : Space) := decide (0 < ⟪e x,d⟫)
  have inj : InjOn sign T := by
    intro x hx y hy same
    by_contra ne
    obtain ⟨ax,t,fx⟩ := all x hx
    obtain ⟨ay,u,fy⟩ := all y hy
    have a := support x ax y ay (Ne.symm ne)
    have b := support y ay x ax ne
    rw [fx,fy,add_sub_add_left_eq_sub,← sub_smul,real_inner_smul_right] at a b
    simp [sign] at same
    rcases mul_pos_iff.mp a with ap|an
    · have inv := same.mp ap.2
      exact b.not_ge (mul_nonpos_of_nonpos_of_nonneg (by linarith [ap.1]) inv.le)
    have inv := le_of_not_gt (mt same.mpr an.2.not_gt)
    exact b.not_ge (mul_nonpos_of_nonneg_of_nonpos (by linarith [an.1]) inv)
  exact (encard_le_encard_of_injOn
    (show MapsTo sign T univ from fun _ _ => mem_univ _) inj).trans_eq
    (by simp [encard_pair (by decide : false ≠ true)])

theorem fiber (h : Supports S (field p q)) (sub : T ⊆ S) (legal : T ⊆ Domain p q)
    (a : Plane) : number T (bearing p q) a ≤ 2 := by
  have cap : (T ∩ bearing p q ⁻¹' {a}).encard ≤ 2 := by
    apply line h 0 (dir a)
    rintro y ⟨hy,eq⟩
    have e : angle (field p q y) = a := eq
    refine ⟨sub hy,field p q y 0,?_⟩
    rw [zero_add,← e]
    exact recover (legal hy).2.ne'
  simpa [number] using ENat.toENNReal_mono cap

theorem area (h : Supports S (field p q)) (sub : T ⊆ S) (legal : T ⊆ Domain p q) :
    RayApart.charge p q T ≤ 2 := by
  have cmp : RayApart.charge p q T ≤ ∫⁻ a, 2 * window a :=
    lintegral_mono fun a => mul_le_mul_left (fiber h sub legal a) _
  refine cmp.trans_eq ?_
  rw [lintegral_const_mul _ RayBudget.measurable,RayBudget.unit,mul_one]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExpose
