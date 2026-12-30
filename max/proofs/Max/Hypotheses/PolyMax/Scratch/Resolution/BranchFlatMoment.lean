import Max.Hypotheses.PolyMax.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-! # Separation-independent moment tests on a finite sample

A sample larger than m³ admits a nonzero signed measure annihilating
all monomials with each exponent below m. A measure annihilating all
monomials is zero, by successive multiplication by affine coordinates.
Both statements hold for arbitrary distinct points and involve no
bounds on the inverse of a Vandermonde matrix.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatMoment

open Finset

set_option autoImplicit false
noncomputable section

abbrev Index := Fin 3 → ℕ

variable {ι : Type} [Fintype ι] {v : ι → Space} {m : ℕ} {u : ι → ℝ} {M : ℝ}

/-- The coordinate monomial associated to an exponent vector. -/
def mon (d : Index) (x : Space) := ∏ j, x j ^ d j

/-- The moment of the finite signed weight array u. -/
def moment (v : ι → Space) (u : ι → ℝ) (d : Index) := ∑ i, u i * mon d (v i)

/-- A common bound on the absolute moments of every degree. -/
def Profile (v : ι → Space) (u : ι → ℝ) (M : ℝ) : Prop :=
  ∀ d, |moment v u d| ≤ M

/-- Unit polydisc condition on the finite sample. -/
def UnitBox (v : ι → Space) : Prop := ∀ i j, |v i j| ≤ 1

theorem mon_zero (x : Space) : mon 0 x = 1 := by simp [mon]

theorem mon_add (d r : Index) (x : Space) : mon (d+r) x = mon d x * mon r x := by
  simp only [mon,Pi.add_apply,pow_add,prod_mul_distrib]

theorem mon_single (j : Fin 3) (k : ℕ) (x : Space) :
    mon (Pi.single j k) x = x j ^ k := by
  rw [mon,prod_eq_single j]
  · simp
  · intro i _ ne
    rw [Pi.single_eq_of_ne ne,pow_zero]
  simp

theorem bounded (box : UnitBox v) (u : ι → ℝ) : Profile v u (∑ i, |u i|) := by
  intro d
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [mon,Finset.abs_prod]
  apply prod_le_one (fun _ _ => abs_nonneg _)
  intro j _
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (box i j)

theorem separate (inj : Function.Injective v) (all : ∀ d, moment v u d = 0) : u = 0 := by
  classical
  ext i
  suffices cut : ∀ s : Finset ι, ∀ b : ι → ℝ,
      (∀ j, j ≠ i → j ∉ s → b j = 0) → (∀ d, moment v b d = 0) → b i = 0 by
    exact cut univ u (fun j _ h => (h (mem_univ _)).elim) all
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro b outside kill
    have zero := kill 0
    simp only [moment,mon_zero,mul_one] at zero
    rwa [sum_eq_single i (fun j _ h => outside j h (notMem_empty _))
      (by simp)] at zero
  | @insert a s ha ih =>
    intro b outside kill
    by_cases eq : i = a
    · exact ih b (fun j ne h => outside j ne (by simp [eq] at ne; simp [ne,h])) kill
    obtain ⟨j,ne⟩ : ∃ j, v i j ≠ v a j := by
      by_contra! no
      exact eq (inj (by ext j; exact no j))
    let w (z : ι) := b z * (v z j - v a j)
    have out (z) (zi : z ≠ i) (zs : z ∉ s) : w z = 0 := by
      by_cases za : z = a
      · simp [w,za]
      simp [w,outside z zi (by simp [za,zs])]
    have gone (d : Index) : moment v w d = 0 := by
      calc
        _ = moment v b (Pi.single j 1 + d) - v a j * moment v b d := by
          rw [moment,moment,moment,mul_sum,← sum_sub_distrib]
          refine sum_congr rfl fun z _ => ?_
          rw [mon_add,mon_single,pow_one]
          unfold w
          ring
        _ = 0 := by rw [kill,kill,mul_zero,sub_zero]
    exact (mul_eq_zero.mp (ih w out gone)).resolve_right (sub_ne_zero.mpr ne)

/-- Strictly more than m³ labels force an annihilator of the low moments. -/
theorem annihilator (v : ι → Space) (many : m^3 < Fintype.card ι) :
    ∃ u : ι → ℝ, u ≠ 0 ∧ ∀ d : Index, (∀ j, d j < m) → moment v u d = 0 := by
  let A : (ι → ℝ) →ₗ[ℝ] ((Fin 3 → Fin m) → ℝ) :=
    { toFun := fun u r => moment v u (fun j => (r j).val)
      map_add' := by
        intro a b
        ext r
        simp [moment,add_mul,sum_add_distrib]
      map_smul' := by
        intro a b
        ext r
        simp [moment,mul_sum,mul_assoc] }
  have ne : LinearMap.ker A ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa only [Module.finrank_pi,Fintype.card_fun,Fintype.card_fin] using many
  obtain ⟨u,hu,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  refine ⟨u,nz,fun d hd => ?_⟩
  exact congrFun (LinearMap.mem_ker.mp hu) (fun j => ⟨d j,hd j⟩)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatMoment
