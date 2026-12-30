import Max.Hypotheses.PolyMax.Scratch.Resolution.Floor
import Max.Hypotheses.PolyMax.Annulus.Physical
import Max.Hypotheses.PolyMax.Conditioned.Barrier

/-! # Local real sections at physical zeros of the reciprocal quartic

The real square system complexifies to the existing reciprocal lift.
The derivative is injective on the real subspace by simplicity of that
single lift. No assumption on the other complex solutions is used.
The extra variable records the inverse sum of unsigned inverse cubes.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.Lift

open Electrostatics Conditioned

set_option autoImplicit false
noncomputable section

abbrev Index (n : ℕ) := Annulus.Lift.Coord n
abbrev Vec (n : ℕ) := Index n → ℝ
abbrev Slot (n : ℕ) := Option (Index n)

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

def realSystem (p : Fin n → Space) (q : Fin n → ℝ) (z : Vec n) : Vec n :=
  Sum.elim (fun j => ∑ i, q i * z (.inr i) ^ 3 * (z (.inl j) - p i j))
    (fun i => z (.inr i) ^ 2 * (∑ j, (z (.inl j) - p i j) ^ 2) - 1)

def graph (p : Fin n → Space) (x : Space) : Vec n :=
  Sum.elim (fun j => x j) (fun i => ‖x - p i‖⁻¹)

def embed (n : ℕ) : Vec n →L[ℝ] Annulus.Lift.Point n :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

theorem apply (z : Vec n) (i : Index n) : embed n z i = (z i : ℂ) := rfl

theorem injective (n : ℕ) : Function.Injective (embed n) :=
  fun _ _ e => funext fun i => Complex.ofReal_injective (congrFun e i)

theorem agrees (p : Fin n → Space) (q : Fin n → ℝ) (z : Vec n) :
    embed n (realSystem p q z) =
      Annulus.Lift.system p (fun i => (q i : ℂ)) (embed n z) := by
  funext i
  rcases i with j | i <;> simp [apply, realSystem, Annulus.Lift.system, Annulus.quad]

theorem physical (p : Fin n → Space) (x : Space) :
    embed n (graph p x) = Annulus.Lift.physical p x := by
  funext i
  rcases i with j | i <;> simp [apply, graph]

theorem smooth (p : Fin n → Space) (q : Fin n → ℝ) (z : Vec n) :
    ContDiffAt ℝ 1 (realSystem p q) z := by
  apply contDiffAt_pi.mpr
  rintro (j | i) <;> simp only [realSystem, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

theorem solve (h : Nondegenerate p q x) : Floor.Section (realSystem p q) (graph p x) := by
  have simple := Annulus.Lift.simple h.1 h.2.1
  let F := Annulus.Lift.system p (fun i => (q i : ℂ))
  let z := graph p x
  have reg : Function.Injective (fderiv ℂ F (embed n z)) := by
    rw [show embed n z = _ from physical p x]
    exact simple.regular
  have sm := smooth p q z
  apply Floor.solve sm
  · apply injective n
    rw [agrees, physical, simple.root, map_zero]
  have complex : HasFDerivAt F (fderiv ℂ F (embed n z)) (embed n z) :=
    (Annulus.Lift.analytic_system _ _ _).differentiableAt.hasFDerivAt
  have a := (complex.restrictScalars ℝ).comp z (embed n).hasFDerivAt
  have b := (embed n).hasFDerivAt.comp z (sm.differentiableAt one_ne_zero).hasFDerivAt
  have eq : F ∘ embed n = embed n ∘ realSystem p q := funext fun w => (agrees p q w).symm
  rw [eq] at a
  have chain (u : Vec n) :
      fderiv ℂ F (embed n z) (embed n u) =
        embed n (fderiv ℝ (realSystem p q) z u) := DFunLike.congr_fun (a.unique b) u
  intro u v huv
  exact injective n (reg ((chain u).trans ((congrArg (embed n) huv).trans (chain v).symm)))

def mass (q : Fin n → ℝ) (z : Vec n) := ∑ i, |q i| * z (.inr i) ^ 3

theorem mass_eq (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :
    mass q (graph p x) = slope p q x := by
  simp only [mass, graph, Sum.elim_inr, Conditioned.slope, dist_eq_norm, div_eq_mul_inv,
    inv_pow]

def center (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : Slot n → ℝ :=
  Floor.adjoin (slope p q x)⁻¹ (graph p x)

theorem normalized (h : Nondegenerate p q x) (active : ∃ i, q i ≠ 0) :
    Floor.Section (Floor.augmented (realSystem p q) (mass q)) (center p q x) := by
  rw [center, ← mass_eq]
  apply Floor.extend (solve h)
  · unfold mass
    exact (continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((continuous_apply (Sum.inr i)).pow 3)).continuousAt
  rw [mass_eq]
  exact (slope_pos active h.1.1).ne'

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.Lift
