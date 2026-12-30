import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeDiffLaw
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Real derivatives along an angular curve

At a given parameter value the velocity of the curve may be any scalar
multiple of the angular level field. The derivative of G, and then the
derivative of DG, both acquire the same scalar factor. This includes
the dependence of the field on the position of the observation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeDiffPath

open RidgeBoxTest RidgeDiff RidgeDiffLaw

set_option autoImplicit false
noncomputable section

def curves : Ops (ℝ → ℝ) :=
  ⟨0, 1, fun _ => 3 / 2, Inv.inv, fun f t => (f t)⁻¹ * Real.sqrt (f t)⁻¹⟩

def fixed (P : Fin 6 → Site ℝ) (i : Fin 6) : Site (ℝ → ℝ) :=
  ⟨fun _ => (P i).a, fun _ => (P i).c, fun _ => (P i).q⟩

theorem value (t : ℝ) : Law curves reals (fun f a => f t = a) (fun _ _ => True) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intros <;> subst_vars <;> rfl

/-- A scalar path and its derivative, with parameter speed c. -/
def Path (t c : ℝ) (f : ℝ → ℝ) (z : D ℝ) :=
  f t = z.v ∧ HasDerivAt f (c * z.d) t

private theorem ker_deriv {f : ℝ → ℝ} {t v : ℝ} (hf : HasDerivAt f v t) (hp : 0 < f t) :
    HasDerivAt (curves.ker f) (-(3 / 2) * reals.ker (f t) * (f t)⁻¹ * v) t := by
  have hi := hf.inv hp.ne'
  have hp' : 0 < f⁻¹ t := inv_pos.mpr hp
  have h := hi.mul (hi.sqrt hp'.ne')
  have e (a : ℝ) : a * Real.sqrt (f⁻¹ t) + f⁻¹ t * (a / (2 * Real.sqrt (f⁻¹ t))) =
      3 / 2 * a * Real.sqrt (f⁻¹ t) := by
    conv_lhs => rhs; lhs; rw [← Real.sq_sqrt hp'.le]
    have hn := (Real.sqrt_pos.mpr hp').ne'
    field_simp
    ring
  rw [e] at h
  convert! h using 1
  simp only [reals, Pi.inv_apply]
  ring

private theorem constant (t c a : ℝ) : Path t c (fun _ => a) ⟨a, 0⟩ :=
  ⟨rfl, by simpa only [mul_zero] using hasDerivAt_const t a⟩

theorem path_law (t c : ℝ) :
    Law curves reals.up (Path t c) (fun _ z => 0 < z.v) := by
  refine ⟨constant .., constant .., constant .., ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f g a b hf hg
    refine ⟨congrArg₂ (· + ·) hf.1 hg.1, ?_⟩
    change HasDerivAt _ (c * (a.d + b.d)) t
    rw [mul_add]
    exact hf.2.add hg.2
  · intro f g a b hf hg
    refine ⟨congrArg₂ (· - ·) hf.1 hg.1, ?_⟩
    change HasDerivAt _ (c * (a.d - b.d)) t
    rw [mul_sub]
    exact hf.2.sub hg.2
  · intro f a hf
    refine ⟨congrArg Neg.neg hf.1, ?_⟩
    change HasDerivAt _ (c * -a.d) t
    rw [mul_neg]
    exact hf.2.neg
  · intro f g a b hf hg
    refine ⟨congrArg₂ (· * ·) hf.1 hg.1, ?_⟩
    change HasDerivAt _ (c * (a.d * b.v + a.v * b.d)) t
    convert! hf.2.mul hg.2 using 1
    rw [hf.1, hg.1]
    ring
  · intro f a hf hp
    refine ⟨congrArg Inv.inv hf.1, ?_⟩
    change HasDerivAt _ (c * (-a.d * (a.v⁻¹ * a.v⁻¹))) t
    convert! hf.2.inv ((hf.1 ▸ hp : 0 < f t).ne') using 1
    rw [hf.1]
    ring
  intro f a hf hp
  refine ⟨congrArg reals.ker hf.1, ?_⟩
  change HasDerivAt _ (c * (-(3 / 2) * reals.ker a.v * a.v⁻¹ * a.d)) t
  convert! ker_deriv hf.2 (hf.1 ▸ hp) using 1
  rw [hf.1]
  ring

variable {P : Fin 6 → Site ℝ} {x y : ℝ → ℝ} {t c : ℝ}

private theorem fixed_value (P : Fin 6 → Site ℝ) (t : ℝ) (i) :
    Same (fun f a => f t = a) (fixed P i) (P i) := ⟨rfl, rfl, rfl⟩

private theorem fixed_path (P : Fin 6 → Site ℝ) (t c : ℝ) (i) :
    Same (Path t c) (fixed P i) (reals.freeze P i) :=
  ⟨constant .., constant .., constant ..⟩

theorem along
    (ok : ∀ i, 0 < radius (x t) (y t) (P i))
    (hx : HasDerivAt x (c * X reals P (x t) (y t)) t)
    (hy : HasDerivAt y (c * Y reals P (x t) (y t)) t) :
    HasDerivAt (fun u => G reals P (x u) (y u)) (c * DG reals P (x t) (y t)) t ∧
    HasDerivAt (fun u => DG reals P (x u) (y u)) (c * DDG reals P (x t) (y t)) t := by
  have ex : Path t c x ⟨x t, X reals P (x t) (y t)⟩ := ⟨rfl, hx⟩
  have ey : Path t c y ⟨y t, Y reals P (x t) (y t)⟩ := ⟨rfl, hy⟩
  have g : G curves (fixed P) x y = fun u => G reals P (x u) (y u) :=
    funext fun u => (value u).G (fixed_value P u) rfl rfl (fun _ => trivial)
  have d : DG curves (fixed P) x y = fun u => DG reals P (x u) (y u) :=
    funext fun u => (value u).DG (fixed_value P u) rfl rfl (fun _ => trivial)
  rw [← g, ← d]
  exact ⟨((path_law t c).G (fixed_path P t c) ex ey ok).2,
    ((path_law t c).DG (fixed_path P t c) ex ey ok).2⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeDiffPath
