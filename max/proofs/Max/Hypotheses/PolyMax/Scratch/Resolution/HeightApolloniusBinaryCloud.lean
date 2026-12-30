import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryRankDrop

/-! # Full spatial evaluation rank on every sufficiently large subset

Each admissible finite set of labels gives an open dense condition.
Intersect them before imposing any physical constraints. At degree D
the exception count is exactly one below binomial(D+3,3).
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryCloud

open HeightApolloniusDimension HeightApolloniusBinaryRankDrop Module Topology Filter Finset
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {m D : ℕ} {x : Fin m → Space} {s : Finset (Fin m)}

def full (D : ℕ) (s : Finset (Fin m)) (x : Fin m → Space) :=
  finrank ℝ (Low D) ≤ s.card → Function.Injective (table x s D)

theorem dense (D : ℕ) (s : Finset (Fin m)) (x : Fin m → Space) :
    ∃ᶠ y in 𝓝 x, full D s y := by
  refine (thin D s x).mono fun y hy le => ?_
  rw [LinearMap.ker_eq_bot.symm]
  exact Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero
    (hy.trans (Nat.sub_eq_zero_of_le le).le))

theorem stable (ok : full D s x) : ∀ᶠ y in 𝓝 x, full D s y := by
  by_cases le : finrank ℝ (Low D) ≤ s.card
  case neg => exact Eventually.of_forall fun _ bad => (le bad).elim
  let B := finBasis ℝ (Low D)
  let col (y : Fin m → Space) := (table y s D) ∘ B
  have base : LinearIndependent ℝ (col x) :=
    B.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (ok le))
  have con : Continuous col := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (MvPolynomial.continuous_eval (B i).val).comp
      ((PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_apply j.val))
  filter_upwards [(con.tendsto x).eventually base.eventually] with y good _
  have eq : B.constr ℝ (col y) = table y s D := by
    apply B.ext
    intro i
    rw [Basis.constr_basis]
    rfl
  rw [← eq]
  exact B.injective_constr_of_linearIndependent good

def Ready (D : ℕ) (x : Fin m → Space) := ∀ s : Finset (Fin m), full D s x

theorem robust (ok : Ready D x) : ∀ᶠ y in 𝓝 x, Ready D y :=
  eventually_all.mpr fun s => stable (ok s)

theorem generic (D : ℕ) (x : Fin m → Space) : ∃ᶠ y in 𝓝 x, Ready D y := by
  have all (t : Finset (Finset (Fin m))) : ∃ᶠ y in 𝓝 x, ∀ s ∈ t, full D s y := by
    induction t using Finset.induction_on with
    | empty => exact (Eventually.of_forall fun _ => by simp).frequently
    | @insert i t _ ih =>
      rw [← frequently_frequently_nhds]
      refine ih.mono fun y prev => ?_
      have near : ∀ᶠ z in 𝓝 y, ∀ s ∈ t, full D s z :=
        eventually_all_finset t |>.mpr fun s hs => stable (prev s hs)
      refine ((dense D i y).and_eventually near).mono fun z both s hs => ?_
      rcases mem_insert.mp hs with rfl|h
      · exact both.1
      · exact both.2 s h
  exact (all univ).mono fun y ok s => ok s (mem_univ _)

def bill (D : ℕ) := finrank ℝ (Low D) - 1

theorem cubic (D : ℕ) : 6*(bill D + 1) = (D+1)*(D+2)*(D+3) := by
  have pos : 0 < (D+1)*(D+2)*(D+3) := by positivity
  have h := dimension D
  unfold bill
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryCloud
