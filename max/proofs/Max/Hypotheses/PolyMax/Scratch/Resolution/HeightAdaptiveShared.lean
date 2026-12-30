import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRadialPick

/-! # A single interpolation interface for direct and annular charts

The coordinate functions in a chart are actual rescaled spatial or
axial coordinates. The extra generator z is zero in the direct case
and is the reciprocal axial radius times the near scale in the cone.
Both types give simultaneous determinant atoms for every anchor and
every choice of signed weights, with no exceptions or height payment.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveShared

open Electrostatics LiftProject HeightLaurentCost BranchFlatMoment HeightMomentBox

set_option autoImplicit false
noncomputable section

variable {ι : Type} {x v : ι → Space} {z : ι → ℝ}
  {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c : Space}

def Direct (p : Fin n → Space) (x v : ι → Space) (z : ι → ℝ) :=
  ∃ (c : Space) (R : ℝ), 0 < R ∧ z = 0 ∧ HeightMomentIsolation.point c R v = x ∧
    ∀ i j, 64 * R ≤ dist (x i) (p j)

def Annular (p : Fin n → Space) (x v : ι → Space) (z : ι → ℝ) :=
  ∃ (A : HeightMomentFrame.Frame) (c : Space) (U T : ℝ),
    HeightLaurentPoint.Cone v z U T ∧ HeightLaurentPoint.point c T v = A ∘ x ∧
      HeightLaurentWeight.Clear (A ∘ p) c U T

variable [Fintype ι] [DecidableEq ι]

structure Chart (p : Fin n → Space) (q : Fin n → ℝ) (x v : ι → Space)
    (z : ι → ℝ) : Prop where
  physical : Direct p x v z ∨ Annular p x v z
  injective : Function.Injective v
  box : UnitBox v
  link : ∃ κ : ℝ, ∀ i, z i * v i 0 = κ
  small : ∀ i, max |z i| |v i 0| ≤ 1/4
  atom : ∀ b, Multiplier v z (fun i => if i = b then relative p q (x b) else 0) (2^72)

theorem direct [NeZero n] (off : ∀ i, c ≠ p i) (live : ∃ i, q i ≠ 0)
    (inj : Function.Injective x) (roots : ∀ i, Equilibrium p q (x i))
    (close : ∀ i, near p c L 2 (x i)) :
    ∃ v z, Chart p q x v z := by
  let R := radius p c L
  let v (i) := R⁻¹ • (x i - c)
  have rp : 0 < R := positive off L
  have small (i) : 4 * dist c (x i) ≤ R := by
    simpa only [show (2:ℝ)^2 = 4 by norm_num,near] using close i
  have size (i j) : |v i j| ≤ 1/4 := by
    rw [← Real.norm_eq_abs]
    apply (PiLp.norm_apply_le _ _).trans
    dsimp only [v]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),
      inv_mul_le_iff₀ rp,← dist_eq_norm,dist_comm]
    linarith only [small i]
  have eq : HeightMomentIsolation.point c R v = x := by
    funext i
    simp only [HeightMomentIsolation.point,v,smul_inv_smul₀ rp.ne',add_sub_cancel]
  have tiny (i j) : 64*R ≤ dist (x i) (p j) := by
    have safe : 128*R ≤ SplitScale.gap p c := HeightMomentBox.small off L
    linarith only [safe,SplitScale.nearest p c j,rp,small i,dist_triangle c (x i) (p j)]
  have one : Function.Injective v := by
    intro i j same
    exact inj (by rw [← eq]; simp only [HeightMomentIsolation.point,same])
  have box : UnitBox v := fun i j => (size i j).trans (by norm_num)
  refine ⟨v,0,.inl ⟨c,R,rp,rfl,eq,tiny⟩,one,box,⟨0,fun i => zero_mul _⟩,
    fun i => max_le (by simp) (size i 0),fun b => ?_⟩
  apply HeightLaurentCost.lift
  refine ⟨by positivity,?_⟩
  intro u M hm test d
  have iso := HeightMomentIsolation.isolate live box rp
    (eq.symm ▸ inj : Function.Injective (HeightMomentIsolation.point c R v))
    (eq.symm ▸ roots) b (eq.symm ▸ tiny b) hm test
  rw [eq] at iso
  apply (BranchFlatMoment.bounded box _ d).trans
  simpa [abs_mul,apply_ite abs] using
    iso.trans (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ)^21 ≤ 2^72) hm)

theorem annular (A : HeightMomentFrame.Frame) (inj : Function.Injective x)
    (roots : ∀ i, Equilibrium p q (x i))
    (valid : HeightAdaptiveRadialPick.Chart (A ∘ p) q c (A ∘ x)) :
    ∃ v z, Chart p q x v z := by
  obtain ⟨U,T,w,y,h,eq,small,clear,ready⟩ := valid
  have one : Function.Injective (HeightLaurentPoint.point c T w) := by
    rw [eq]
    exact A.injective.comp inj
  have reg (i) : Equilibrium (A ∘ p) q (HeightLaurentPoint.point c T w i) := by
    rw [eq]
    exact HeightMomentFrame.root A (roots i)
  have distinct : Function.Injective w := by
    intro i j same
    exact one (by simp only [HeightLaurentPoint.point,HeightLaurentPoint.time,same])
  refine ⟨w,y,.inr ⟨A,c,U,T,h,eq,clear⟩,distinct,h.box,⟨_,h.link⟩,small,fun b => ?_⟩
  have atom := HeightAdaptiveRadialAtom.atom h ready one reg b
  rw [eq,Function.comp_apply,HeightMomentFrame.invariant A (roots b).1] at atom
  exact atom

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveShared
