import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormulaRegular

/-! # Isolated simultaneous zeros on a positive radical sheet

A finite family of degree-d expressions in three spatial coordinates
and b actual distances has at most 2^b(7b+6d+1)³ isolated zeros
away from the references. The number of equations does not occur
in the bound. Distinct reference positions, ordinary contacts and
any given order of vanishing are unnecessary.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormulaCount

open HeightApolloniusFormula HeightApolloniusFormulaDiff HeightApolloniusFormulaGradient
open HeightApolloniusFormulaTilt HeightApolloniusFormulaMove HeightApolloniusFormulaRegular
open Filter Topology

set_option autoImplicit false
noncomputable section

variable {b d : ℕ} {r : Fin b → Space} {f : Space → ℝ} {J : Type*} [Fintype J]
  {z : J → Space}

theorem strict (h : Built r d f) (inj : Function.Injective z)
    (away : ∀ j, Off r (z j)) (good : ∀ j, Strict f (z j)) :
    Fintype.card J ≤ 2^b*(7*b+3*d+1)^3 := by
  obtain ⟨c,y,sep,atY⟩ := common h inj away good
  obtain ⟨H,cost,eq⟩ := tilted h c
  have off := fun j => (atY j).1
  have hit := fun j => (atY j).2.1
  have zero (j i) : H i (y j) = 0 := by rw [eq _ (off j),hit,sub_self,mul_zero]
  have live (j) := regular (off j) (smooth_grad h (off j)) (hit j) (atY j).2.2.1 eq
  exact (count sep off cost zero live).trans_eq (by ring)

variable {I : Type*} [Fintype I] {F : I → Space → ℝ} {x : Space}

def Isolated (F : I → Space → ℝ) (x : Space) :=
  (∀ i, F i x = 0) ∧ ∀ᶠ y in 𝓝 x, (∀ i, F i y = 0) → y = x

def objective (F : I → Space → ℝ) (x : Space) := ∑ i, F i x ^ 2

def price (b d : ℕ) := 2^b*(7*b+6*d+1)^3

theorem zero : objective F x = 0 ↔ ∀ i, F i x = 0 := by
  simp only [objective,Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (F i x)),
    Finset.mem_univ,forall_true_left,sq_eq_zero_iff]

theorem minimum (hit : Isolated F x) : Strict (objective F) x := by
  refine ⟨zero.mpr hit.1,?_⟩
  filter_upwards [hit.2] with y lone ne
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg (F i y))
    fun eq => ne (lone (zero.mp eq.symm))

theorem sample (h : ∀ i, Built r d (F i)) (inj : Function.Injective z)
    (off : ∀ j, Off r (z j)) (hit : ∀ j, Isolated F (z j)) :
    Fintype.card J ≤ price b d := by
  have low : Built r (2*d) (objective F) :=
    HeightApolloniusFormula.sum Finset.univ fun i _ => (h i).power 2
  exact (strict low inj off fun j => minimum (hit j)).trans_eq (by unfold price; ring)

theorem bound {S : Set Space} (h : ∀ i, Built r d (F i))
    (off : ∀ y ∈ S, Off r y) (hit : ∀ y ∈ S, Isolated F y) :
    S.encard ≤ price b d := by
  by_contra! large
  have low := (ENat.add_one_le_iff (ENat.coe_ne_top _)).mpr large
  rw [← Nat.cast_one (R := ℕ∞),← Nat.cast_add] at low
  obtain ⟨T,sub,size⟩ := Set.exists_subset_encard_eq low
  letI := (Set.finite_of_encard_eq_coe size).fintype
  have cap := sample (z := fun y : T => y.val) h Subtype.val_injective
    (fun y => off _ (sub y.property)) (fun y => hit _ (sub y.property))
  rw [Set.encard,ENat.card_eq_coe_fintype_card] at size
  exact (Nat.not_succ_le_self _) ((Nat.cast_injective (R := ℕ∞) size).symm.trans_le cap)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormulaCount
