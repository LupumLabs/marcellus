import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveExtreme

/-! # One physical signed sample obstructs every projected fit

For more than m³ distinct rows in a strict box, all mapping to field
zeros, fix one coordinate and weights with moment exactly one on its
mth power. This single choice works simultaneously for all output
directions, measured bounds, truncations and polynomial multipliers.
In particular the total bill on that coordinate is always at least one.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRefusal

open MvPolynomial Finset Electrostatics BranchFormShear BranchFlatMoment BranchFlatCost
open HeightAdaptiveMap HeightAdaptiveIdeal HeightAdaptiveExtreme
open BranchFormMass (size)

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {c : Space} {r : ℝ} {F : Chart} {ι : Type} [Fintype ι] {v : ι → Space}

def Rejects (p : Fin n → Space) (q : Fin n → ℝ) (c : Space)
    (r : ℝ) (F : Chart) (m : ℕ) (v : ι → Space) :=
  ∃ (u : ι → ℝ) (j : Fin 3), Profile v u 1 ∧ moment v u (Pi.single j m) = 1 ∧
    (∀ a : Term p q c r, ∀ P : Form,
      |∑ i, u i * eval (v i) (P * a.poly F)| ≤ size P * a.fee) ∧
    ∀ l, ∀ a : Fin l → Term p q c r, 1 ≤ bill F a (X j ^ m)

theorem reject (inj : Function.Injective v) (box : Strict v)
    (eq : ∀ i, field p q (F.point c r (v i)) = 0) (many : m^3 < Fintype.card ι) :
    Rejects p q c r F m v := by
  obtain ⟨u,j,bound,sat⟩ := witness inj box many
  refine ⟨u,j,bound,sat,?_,?_⟩
  · intro a P
    have h := ((mass P v).mul (contribution a (closed box) eq)).control zero_le_one bound 0
    simpa only [moment,mon_zero,mul_one,map_mul] using h
  intro l a
  have h := (combine a (X j ^ m) (closed box) eq).control zero_le_one bound 0
  simp only [moment,mon_zero,mul_one,map_pow,eval_X] at h
  simp only [moment,mon_single] at sat
  rwa [sat,abs_one] at h

def OpenDomain (F : Chart) (c : Space) (r : ℝ) :=
  {x | ∃ w : Space, (∀ j, |w j| < 1) ∧ F.point c r w = x}

theorem physical (many : (m^3 : ℕ) <
    {x | Equilibrium p q x ∧ x ∈ OpenDomain F c r}.encard) :
    ∃ v : Fin (m^3+1) → Space, Strict v ∧ Function.Injective (F.point c r ∘ v) ∧
      (∀ i, Equilibrium p q (F.point c r (v i))) ∧ Rejects p q c r F m v := by
  have next : ((m^3+1 : ℕ) : ℕ∞) ≤
      {x | Equilibrium p q x ∧ x ∈ OpenDomain F c r}.encard := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (ENat.add_one_le_iff (by simp)).mpr many
  obtain ⟨S,sub,size⟩ := Set.exists_subset_encard_eq next
  have fin := Set.finite_of_encard_eq_coe size
  letI := fin.fintype
  rw [Set.encard_eq_coe_toFinset_card,Nat.cast_inj,Set.toFinset_card] at size
  let e := (Fintype.equivFinOfCardEq size).symm
  have hit (i) : ∃ w : Space, (∀ j, |w j| < 1) ∧ F.point c r w = e i :=
    (sub (e i).property).2
  choose v box same using hit
  have inj : Function.Injective (F.point c r ∘ v) := by
    intro i j h
    exact e.injective (Subtype.ext ((same i).symm.trans (h.trans (same j))))
  have roots (i) : Equilibrium p q (F.point c r (v i)) := by
    rw [same]
    exact (sub (e i).property).1
  exact ⟨v,box,inj,roots,reject (Function.Injective.of_comp inj) box
    (fun i => (roots i).2) (by simp)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRefusal
