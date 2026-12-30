import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldUniform
import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldProduct

/-! # Smooth kernels for a normalized event

Only the second displacement occurs in a denominator. Its distance
from zero on the common shell controls all five kernels. The first
displacement is the one to the site whose strength varies.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldAtom

open Filter FoldUniform EventModel

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace

def near (x : Pair) := ‖x.1‖^2 / ‖x.2‖^3

def far (x : Pair) := ‖x.2‖⁻¹

def force (a : Axis) (x : Pair) :=
  (‖x.1‖^2 * x.2 a - ⟪x.1,x.2⟫ * x.1 a) / ‖x.2‖^3

def tide (a b : Axis) (x : Space) :=
  ‖x‖^2 * (if a = b then (1:ℝ) else 0) - 3*x a*x b

def main (a b : Axis) (x : Pair) := ‖x.1‖^4 * tide a b x.2 / ‖x.2‖^5

def shift (a b : Axis) (x : Pair) := ⟪x.1,x.2⟫ * tide a b x.1 / ‖x.2‖^3

private theorem coord (a : Axis) : ContDiff ℝ 2 (fun x : Space => x a) :=
  (EuclideanSpace.proj a : Space →L[ℝ] ℝ).contDiff

private theorem tidal_smooth (a b : Axis) : ContDiff ℝ 2 (tide a b) := by
  unfold tide
  exact ((contDiff_id.norm_sq ℝ).mul contDiff_const).sub
    ((contDiff_const.mul (coord a)).mul (coord b))

private theorem good {k : Pair → ℝ} (h : ∀ x ∈ shell, ContDiffAt ℝ 2 k x) :
    ∀ᶠ C : ℝ in atTop, Uniform k C := by
  obtain ⟨D,_,ok⟩ := uniform h
  filter_upwards [eventually_ge_atTop D] with C le
  exact fun o a b L short => (ok o a b L short).mono le

private theorem nz {x : Pair} (hx : x ∈ shell) : ‖x.2‖ ≠ 0 := by
  have h : 1/2 ≤ ‖x.2‖ := hx.2
  linarith

private theorem norm {x : Pair} (hx : x ∈ shell) :
    ContDiffAt ℝ 2 (fun z : Pair => ‖z.2‖) x :=
  contDiffAt_snd.norm ℝ (norm_ne_zero_iff.mp (nz hx))

private theorem two (a b : Axis) :
    ∀ᶠ C : ℝ in atTop, Uniform (main a b) C ∧ Uniform (shift a b) C := by
  apply Filter.Eventually.and
  · apply good
    intro x hx
    have p : ContDiffAt ℝ 2 (fun z : Pair => ‖z.1‖^2) x := contDiffAt_fst.norm_sq ℝ
    unfold main
    simp_rw [show 4 = 2*2 by decide,pow_mul]
    exact ((p.pow 2).mul ((tidal_smooth a b).contDiffAt.comp x contDiffAt_snd)).div
      ((norm hx).pow 5) (pow_ne_zero _ (nz hx))
  apply good
  intro x hx
  unfold shift
  exact ((contDiffAt_fst.inner ℝ contDiffAt_snd).mul
    ((tidal_smooth a b).contDiffAt.comp x contDiffAt_fst)).div
    ((norm hx).pow 3) (pow_ne_zero _ (nz hx))

theorem all :
    ∃ C : ℝ, 1 ≤ C ∧ Uniform near C ∧ Uniform far C ∧ (∀ a, Uniform (force a) C) ∧
      ∀ a b, Uniform (main a b) C ∧ Uniform (shift a b) C := by
  have f (a : Axis) : ∀ᶠ C : ℝ in atTop, Uniform (force a) C := by
    apply good
    intro x hx
    unfold force
    exact (((contDiffAt_fst.norm_sq ℝ).mul ((coord a).contDiffAt.comp x contDiffAt_snd)).sub
      ((contDiffAt_fst.inner ℝ contDiffAt_snd).mul
        ((coord a).contDiffAt.comp x contDiffAt_fst))).div
      ((norm hx).pow 3) (pow_ne_zero _ (nz hx))
  have m : ∀ᶠ C : ℝ in atTop, Uniform near C := by
    apply good
    exact fun _ hx => (contDiffAt_fst.norm_sq ℝ).div ((norm hx).pow 3) (pow_ne_zero _ (nz hx))
  have l : ∀ᶠ C : ℝ in atTop, Uniform far C := good fun _ hx => (norm hx).inv (nz hx)
  exact ((eventually_ge_atTop 1).and (m.and (l.and ((eventually_all.2 f).and
    (eventually_all.2 fun a => eventually_all.2 (two a)))))).exists

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldAtom
