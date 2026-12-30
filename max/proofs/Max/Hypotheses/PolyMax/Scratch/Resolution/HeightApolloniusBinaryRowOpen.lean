import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryRowRank
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryRepeat

/-! # Full signed evaluation rank on a finite menu

All words of the reference code, all local sign choices and all
admissible subsets are tested together. Density uses an injective
reference array. Openness permits simultaneous changes of every
site and every observation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryRowOpen

open HeightApolloniusBinarySigned HeightApolloniusBinaryRepeat HeightApolloniusBinaryRowRank
open HeightApolloniusBinaryError HeightApolloniusRestriction Filter Topology Module
open HeightApolloniusBinary (Bits support)
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n m k r : ℕ}

theorem retain {x : Fin m → Space} {p : Fin n → Space} {w : Bits n} {σ : Fin m → Bool}
    {s : Finset (Fin m)} (inj : Function.Injective (rows r p w σ s x)) :
    ∀ᶠ t in 𝓝 (p,x), Function.Injective (rows r t.1 w σ s t.2) := by
  let B := finBasis ℝ (Pair r)
  let col (t : (Fin n → Space) × (Fin m → Space)) := (rows r t.1 w σ s t.2) ∘ B
  have base : LinearIndependent ℝ (col (p,x)) :=
    B.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr inj)
  have con : Continuous col := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    have ct (P : HeightApolloniusJet.Poly) :
        Continuous fun t : (Fin n → Space) × (Fin m → Space) => read (t.2 j.val) P :=
      (MvPolynomial.continuous_eval P).comp
        ((PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp
          ((continuous_apply j.val).comp continuous_snd))
    change Continuous fun t : (Fin n → Space) × (Fin m → Space) =>
      read (t.2 j.val) (B i).1.val -
        factor t.1 w (σ j.val) (t.2 j.val) * read (t.2 j.val) (B i).2.val
    refine (ct _).sub (Continuous.mul ?_ (ct _))
    cases σ j.val <;> simp [HeightApolloniusBinarySigned.factor,radius] <;> fun_prop
  filter_upwards [(con.tendsto (p,x)).eventually base.eventually] with t good
  have eq : B.constr ℝ (col t) = rows r t.1 w σ s t.2 := by
    apply B.ext
    intro i
    rw [Basis.constr_basis]
    rfl
  rw [← eq]
  exact B.injective_constr_of_linearIndependent good

abbrev Menu (k m : ℕ) := (code k 0 m) × (Fin (m+1) → Bool) × Finset (Fin (m+1))

def pass (k r m : ℕ) (p : Fin (count k 0 m) → Space) (x : Fin (m+1) → Space)
    (j : Menu k m) :=
  j.1.val ≠ 0 → width r ≤ j.2.2.card →
    Function.Injective (rows r p j.1.val j.2.1 j.2.2 x)

def All (k r m : ℕ) (p : Fin (count k 0 m) → Space) (x : Fin (m+1) → Space) :=
  ∀ j, pass k r m p x j

variable {p : Fin (count k 0 m) → Space} {x : Fin (m+1) → Space}

theorem stable {j : Menu k m} (ok : pass k r m p x j) :
    ∀ᶠ t in 𝓝 (p,x), pass k r m t.1 t.2 j := by
  by_cases live : j.1.val ≠ 0 ∧ width r ≤ j.2.2.card
  · exact (retain (ok live.1 live.2)).mono fun _ h _ _ => h
  exact Eventually.of_forall fun _ a b => (live ⟨a,b⟩).elim

theorem opened (ok : All k r m p x) : ∀ᶠ t in 𝓝 (p,x), All k r m t.1 t.2 :=
  eventually_all.mpr fun j => stable (ok j)

theorem choose (inj : Function.Injective p) (r : ℕ) (x : Fin (m+1) → Space) :
    ∃ᶠ y in 𝓝 x, All k r m p y := by
  have single (j : Menu k m) (z : Fin (m+1) → Space) : ∃ᶠ y in 𝓝 z, pass k r m p y j := by
    by_cases nz : j.1.val ≠ 0
    case neg => exact (Eventually.of_forall fun _ h => (nz h).elim).frequently
    have ne : (support j.1.val).Nonempty := Finset.card_pos.mp (lower j.1.property nz)
    refine (thin inj ne r j.2.1 j.2.2 z).mono fun y bound _ le => ?_
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero
      (bound.trans (Nat.sub_eq_zero_of_le le).le))
  have many (t : Finset (Menu k m)) : ∃ᶠ y in 𝓝 x, ∀ j ∈ t, pass k r m p y j := by
    induction t using Finset.induction_on with
    | empty => exact (Eventually.of_forall fun _ => by simp).frequently
    | @insert i t _ ih =>
      rw [← frequently_frequently_nhds]
      refine ih.mono fun y prev => ?_
      have near : ∀ᶠ z in 𝓝 y, ∀ j ∈ t, pass k r m p z j := by
        apply (eventually_all_finset t).mpr
        intro j hj
        exact (continuousAt_const.prodMk_nhds continuousAt_id).eventually (stable (prev j hj))
      refine ((single i y).and_eventually near).mono fun z both j hj => ?_
      rcases Finset.mem_insert.mp hj with rfl|h
      · exact both.1
      · exact both.2 j h
  exact (many Finset.univ).mono fun _ h j => h j (Finset.mem_univ _)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryRowOpen
