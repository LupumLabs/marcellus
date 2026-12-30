import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveOmit
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusReal

/-! # A height-free, finite polynomial test on all three coordinates

Use any number of projected Taylor polynomials with polynomial
multipliers. Each one has its own output direction, truncation order
and first-2n normalization. If for each coordinate Xⱼ one combination
approximates Xⱼ^m with total coefficient and tail cost strictly below
one, the whole chart contains at most m³ roots. No common leading
degree, lower determinant bound or regularity of roots is assumed.

This is conditional on the three approximations. They are tested as
polynomial identities with a coefficient error budget, independently
of the positions or spacing of any roots to be counted.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveIdeal

open MvPolynomial Finset Electrostatics BranchFormShear BranchFlatMoment BranchFlatCost
open HeightAdaptiveProjected HeightAdaptiveMap HeightAdaptiveOmit
open BranchFormMass (size)

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {c : Space} {r : ℝ} {F : Chart} {ι : Type} [Fintype ι] {v : ι → Space}

structure Term (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (r : ℝ) where
  direction : Space
  degree : ℕ
  norm : ℝ
  multiplier : Form
  valid : Bound p q c direction r norm

def Term.poly (a : Term p q c r) (F : Chart) : Form :=
  a.multiplier * truncation p q c a.direction r F a.degree

def Term.fee (a : Term p q c r) := size a.multiplier * (2*price p c r a.norm a.degree)

def bill {l : ℕ} (F : Chart) (a : Fin l → Term p q c r) (P : Form) :=
  size (P - ∑ i, (a i).poly F) + ∑ i, (a i).fee

def Certified (p : Fin n → Space) (q : Fin n → ℝ) (c : Space)
    (r : ℝ) (F : Chart) (m : ℕ) :=
  ∀ j : Fin 3, ∃ l, ∃ a : Fin l → Term p q c r, bill F a (X j ^ m) < 1

theorem contribution (a : Term p q c r) (box : UnitBox v)
    (eq : ∀ i, field p q (F.point c r (v i)) = 0) :
    Cost v (fun i => eval (v i) (a.poly F)) a.fee := by
  simpa only [Term.poly,Term.fee,map_mul] using
    (mass a.multiplier v).mul (HeightAdaptiveOmit.zero (d := a.degree) a.valid F box eq)

theorem combine {l : ℕ} (a : Fin l → Term p q c r) (P : Form) (box : UnitBox v)
    (eq : ∀ i, field p q (F.point c r (v i)) = 0) :
    Cost v (fun i => eval (v i) P) (bill F a P) := by
  have all := total fun j => contribution (a j) box eq
  exact ((mass (P - ∑ i, (a i).poly F) v).add all).congr fun i => by
    rw [map_sub,map_sum,sub_add_cancel]

theorem count (h : Certified p q c r F m) (inj : Function.Injective v)
    (box : UnitBox v) (eq : ∀ i, field p q (F.point c r (v i)) = 0) :
    Fintype.card ι ≤ m^3 := by
  have test (j : Fin 3) : ∃ A : ℝ, A < 1 ∧ Cost v (fun i => v i j ^ m) A := by
    obtain ⟨l,a,small⟩ := h j
    exact ⟨_,small,(combine a (X j ^ m) box eq).congr fun _ => by rw [map_pow,eval_X]⟩
  choose A small cost using test
  obtain ⟨j,_,peak⟩ := exists_max_image univ A univ_nonempty
  exact BranchFlatCost.count inj box (small j) fun i => (cost i).mono (peak i (mem_univ _))

def Domain (F : Chart) (c : Space) (r : ℝ) :=
  {x | ∃ w : Space, (∀ j, |w j| ≤ 1) ∧ F.point c r w = x}

theorem physical (h : Certified p q c r F m) :
    {x | Equilibrium p q x ∧ x ∈ Domain F c r}.encard ≤ (m^3 : ℕ) := by
  apply HeightAnnulusReal.finite_test
  intro T sub
  have hit (x : T) : ∃ w : Space, (∀ j, |w j| ≤ 1) ∧ F.point c r w = x :=
    (sub x x.property).2
  choose v box eq using hit
  have inj : Function.Injective v := fun i j e => Subtype.ext
    ((eq i).symm.trans ((congrArg (F.point c r) e).trans (eq j)))
  simpa using count h inj box (fun i => by rw [eq]; exact (sub i i.property).1.2)

theorem ball (h : Certified p q c r standard m) (rp : 0 < r) :
    {x | Equilibrium p q x ∧ dist c x ≤ r}.encard ≤ (m^3 : ℕ) := by
  apply le_trans _ (physical h)
  apply Set.encard_mono
  rintro x ⟨root,small⟩
  refine ⟨root,r⁻¹ • (x-c),fun j => ?_,?_⟩
  · rw [← Real.norm_eq_abs]
    apply (PiLp.norm_apply_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),inv_mul_le_iff₀ rp,
      mul_one,← dist_eq_norm,dist_comm]
    exact small
  rw [Chart.point,usual,smul_inv_smul₀ rp.ne',add_sub_cancel]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveIdeal
