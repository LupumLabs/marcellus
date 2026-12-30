import Max.Hypotheses.PolyMax.Challenge.Feasibility
import Max.Hypotheses.PolyMax.Challenge.Height
import Max.Hypotheses.PolyMax.Height.Search

/-! # Finite tests for Maxwell counts

Only the sites and charges are enumerated as integers. The internal
polynomial search allows arbitrary real roots and checks regularity at
the selected points. Other equilibria need not be regular.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Decision

open Height.Search Set

set_option autoImplicit false

variable {n : ℕ}

/-- Does this particular integer array have at least k regular equilibria? -/
def atLeast (k : ℕ) (p : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ) : Bool :=
  hasZero (Feasibility.test k p b)

theorem atLeast_iff (k : ℕ) (p : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ) :
    atLeast k p b = true ↔ (k : ℕ∞) ≤
      (nondegenerateEquilibria (fun i => (p i : ℝ)) (latticeSite ∘ b)).encard :=
  (hasZero_iff _).trans (Feasibility.test_iff k p b)

/-- A finite box may contain singular inputs. Counting only regular points
there is sound, and a globally regular array attains the maximum. -/
def inBox (n k B : ℕ) : Bool :=
  anyBox B fun p : Fin n → ℤ =>
    decide (∀ i, p i ≠ 0) &&
    anyBox B fun a : Fin n × Fin 3 → ℤ =>
      let b := Function.curry a
      decide (∀ i j, b i = b j → i = j) && atLeast k p b

theorem inBox_iff (n k B : ℕ) :
    inBox n k B = true ↔
    ∃ (p : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ),
      Function.Injective b ∧ (∀ i, p i ≠ 0) ∧ (∀ i, (p i).natAbs ≤ B) ∧
      (∀ i j, (b i j).natAbs ≤ B) ∧ (k : ℕ∞) ≤
        (nondegenerateEquilibria (fun i => (p i : ℝ)) (latticeSite ∘ b)).encard := by
  simp only [inBox,anyBox_iff,Bool.and_eq_true,decide_eq_true_eq,atLeast_iff]
  constructor
  · rintro ⟨p,sp,hp,a,sa,ha,hit⟩
    exact ⟨p,Function.curry a,fun i j => ha i j,hp,sp,fun i j => sa (i,j),hit⟩
  rintro ⟨p,b,hb,hp,sp,sb,hit⟩
  exact ⟨p,sp,hp,Function.uncurry b,fun i => sb i.1 i.2,fun _ _ eq => hb eq,hit⟩

theorem inBox_le {B k : ℕ} (ok : inBox n k B = true) : k ≤ maxCount n := by
  obtain ⟨p,b,hb,hp,_,_,hit⟩ := (inBox_iff ..).mp ok
  exact ENat.coe_le_coe.mp (hit.trans ((encard_mono (le_isolated _ (Subset.refl _))).trans
    (isolated_le_maxCount (latticeSite_injective.comp hb) (fun i => Int.cast_ne_zero.mpr (hp i)))))

theorem record_iff (hn : 0 < n) (k : ℕ) :
    inBox n k (Chamber.budget n) = true ↔ k ≤ maxCount n := by
  refine ⟨inBox_le,fun le => ?_⟩
  obtain ⟨p,b,hb,hp,_,_,sp,sb,hit⟩ := Effective.maximum hn
  exact (inBox_iff ..).mpr ⟨p,b,hb,hp,sp,sb,hit.symm ▸ ENat.coe_le_coe.mpr le⟩

end Max.Hypotheses.PolyMax.Challenge.Decision
