import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftCrossPoint
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRows

/-! # All regular starts cross at sufficiently high precision

A single array floor and a common upper bound for the inverse gains
suffice. For d ≥ 2L+32 every sample row crosses for every bearing in
the unit square. An explicit extra M bits cover any bearing family
with direction norm ≤ 2·2^M. The assignment is injective jointly in
the row and the bearing, with no measurability premise.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftCross

open Electrostatics Resolution.SplitScale RaySurface RayAngle RayShiftCrossPoint
open JointWeak JointWeakFloor JointWeakEntry Filter
open Conditioned (slope slope_pos)
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n L M d : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {τ : ℝ} {x : Space} {ι : Type*} {z : ι → Space}

omit [NeZero n] in
theorem gain (root : Nondegenerate p q x) : ∃ L, Gain p q x L := by
  let J := fderiv ℝ (field p q) x
  let e := ContinuousLinearEquiv.ofBijective J
    (LinearMap.ker_eq_bot.mpr root.2.1) (LinearMap.range_eq_top.mpr root.2.2)
  let A := (e.symm : Space →L[ℝ] Space)
  obtain ⟨L,h⟩ := pow_unbounded_of_one_lt (slope p q x * ‖A‖) (by norm_num : (1:ℝ) < 2)
  refine ⟨L,fun v => ?_⟩
  have inv : A (J v) = v := e.symm_apply_apply v
  have nn : 0 ≤ slope p q x := Finset.sum_nonneg fun _ _ => by positivity
  have bound := A.le_opNorm (J v)
  rw [inv] at bound
  exact (mul_le_mul_of_nonneg_left bound nn).trans
    ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right h.le (norm_nonneg (J v))))

omit [NeZero n] in
theorem common [Finite ι] (roots : ∀ i, Nondegenerate p q (z i)) :
    ∃ L, ∀ i, Gain p q (z i) L := by
  letI := Fintype.ofFinite ι
  choose l hl using fun i => gain (roots i)
  refine ⟨Finset.univ.sup l,fun i v => (hl i v).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (Finset.le_sup (f := l) (Finset.mem_univ i)))
    (norm_nonneg _)

theorem assignment (floor : Floor p q τ) (s : Level.Sample p q 0 z)
    (budget : ∀ i, Gain p q (z i) L) (hd : 2*L+32+M ≤ d)
    (W : Set Plane) (caps : ∀ a ∈ W, ‖dir a‖ ≤ 2 * 2^M) :
    ∃ f : ι × W → Space, Function.Injective f ∧
      ∀ j, Event p q τ L d (z j.1) j.2.val (f j) := by
  have roots i := Level.zero_iff.mp (s.reg i)
  choose f hf using fun j : ι × W =>
    crossing floor (roots j.1) (budget j.1) (caps j.2 j.2.property) hd
  refine ⟨f,?_,hf⟩
  intro i j eq
  have h := spatial (roots i.1).1 (roots j.1).1 (hf i) (eq.symm ▸ hf j)
  exact Prod.ext (s.inj h.1) (Subtype.ext h.2)

theorem entire (floor : Floor p q τ) (root : Nondegenerate p q x)
    (g : Gain p q x L) (hd : 2*L+32 ≤ d) :
    exposed p q τ d x = RayBudget.square := by
  ext a
  refine ⟨fun h => h.1,fun sq => ?_⟩
  obtain ⟨_,event⟩ := crossing (M := 0) floor root g
    (by simpa using RayRows.narrow sq) (by omega : 2*L+32+0 ≤ d)
  exact visible floor root event sq

theorem uniform [Finite ι] (floor : Floor p q τ) (s : Level.Sample p q 0 z) :
    ∃ L, (∀ i, Gain p q (z i) L) ∧ ∀ d ≥ 2*L+32,
      (∀ i, exposed p q τ d (z i) = RayBudget.square) ∧
      ∃ f : ι × RayBudget.square → Space, Function.Injective f ∧
        ∀ j, Event p q τ L d (z j.1) j.2.val (f j) := by
  obtain ⟨L,ok⟩ := common (fun i => Level.zero_iff.mp (s.reg i))
  refine ⟨L,ok,fun d hd => ⟨fun i => entire floor (Level.zero_iff.mp (s.reg i)) (ok i) hd,?_⟩⟩
  exact assignment (M := 0) floor s ok (by omega) _ (fun _ h => by simpa using RayRows.narrow h)

theorem eventual [Finite ι] (floor : Floor p q τ) (s : Level.Sample p q 0 z) :
    ∀ᶠ d in atTop, ∀ i, exposed p q τ d (z i) = RayBudget.square := by
  obtain ⟨L,_,h⟩ := uniform floor s
  exact (eventually_ge_atTop (2*L+32)).mono (fun d hd => (h d hd).1)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftCross
