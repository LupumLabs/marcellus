import Max.Hypotheses.PolyMax.Challenge.Feasibility.Blocks

/-! # Exact polynomial feasibility at fixed integer inputs

The single polynomial has a real zero precisely when the nondegenerate
equilibrium set contains k distinct points. There are no assumptions on
other equilibria, on the site positions or on the signs of the input.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Feasibility

open Electrostatics Set Height

set_option autoImplicit false
noncomputable section

variable {n k : ℕ}

theorem test_check (p : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ) (z : Slot n k → ℝ) :
    Checks z (test k p b) (∀ i : Fin k,
      Local (fun j => (p j : ℝ)) (latticeSite ∘ b) (point z i)
        (fun j => z (radius i j)) (fun j => z (aux i j)) (direction z i)
        (fun c j => z (slope i c j)) ∧
      ∀ l, i ≠ l → z (gap i l) * ‖point z i - point z l‖ ^ 2 = 1) := by
  apply Checks.sum
  intro i
  simp only [Local,and_assoc,residual]
  refine Checks.add (Checks.squares ?_) (Checks.add (Checks.squares ?_)
    (Checks.add (force_check _ _ _ _) (Checks.add (Checks.sum ?_)
      (Checks.squares (separate_eval z i)))))
  · intro j
    rw [radial,Term.eval_sub,sub_eq_zero,Term.eval_one,Term.eval_mul,Term.eval_pow,
      Term.eval_var,distance_eval,Function.comp_apply]
  · intro j
    rw [positive,Term.eval_sub,sub_eq_zero,Term.eval_var,Term.eval_pow,Term.eval_var]
  intro c
  refine Checks.add (Checks.squares ?_) (forceColumn_check _ _ _ _ _)
  intro j
  rw [radialColumn_eval,Function.comp_apply]

private def pack (x : Fin k → Space) (u s : Fin k → Fin n → ℝ)
    (v : Fin k → Fin 3 → Space) (w : Fin k → Fin 3 → Fin n → ℝ) : Slot n k → ℝ
  | (i,.inl (.inl c)) => x i c
  | (i,.inl (.inr j)) => u i j
  | (i,.inr (.inl j)) => s i j
  | (i,.inr (.inr (.inl (c,.inl a)))) => v i c a
  | (i,.inr (.inr (.inl (c,.inr j)))) => w i c j
  | (i,.inr (.inr (.inr l))) => (‖x i - x l‖ ^ 2)⁻¹

/-- The polynomial certificate and an injectively indexed physical family
give equivalent feasibility tests. -/
theorem test_iff_family (k : ℕ) (p : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ) :
    (∃ z : Slot n k → ℝ, (test k p b).eval z = 0) ↔
    ∃ x : Fin k → Space, Function.Injective x ∧ ∀ i,
      x i ∈ nondegenerateEquilibria (fun j => (p j : ℝ)) (latticeSite ∘ b) := by
  constructor
  · rintro ⟨z,hz⟩
    have ok := (test_check p b z).2.mp hz
    refine ⟨point z,?_,fun i => (ok i).1.regular⟩
    intro i l eq
    by_contra ne
    simpa [eq] using (ok i).2 l ne
  rintro ⟨x,inj,reg⟩
  choose u s v w good using fun i => local_iff.mpr (reg i)
  let z := pack x u s v w
  refine ⟨z,(test_check p b z).2.mpr fun i => ⟨good i,fun l ne => ?_⟩⟩
  exact inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (inj.ne ne))))

/-- Only the parameters are integral. The existential variables, including
the point coordinates, are real. The case k=0 is included. -/
theorem test_iff (k : ℕ) (p : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ) :
    (∃ z : Slot n k → ℝ, (test k p b).eval z = 0) ↔
    (k : ℕ∞) ≤ (nondegenerateEquilibria (fun j => (p j : ℝ)) (latticeSite ∘ b)).encard := by
  rw [test_iff_family]
  constructor
  · rintro ⟨x,hx,reg⟩
    simpa using hx.encard_range.trans (encard_mono (range_subset_iff.mpr reg))
  intro size
  obtain ⟨S,sub,card⟩ := exists_subset_encard_eq size
  have fin := finite_of_encard_eq_coe card
  rw [fin.encard_eq_coe_toFinset_card,Nat.cast_inj] at card
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans card)).symm
  exact ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,
    fun i => sub (fin.mem_toFinset.mp (e i).property)⟩

end
end Max.Hypotheses.PolyMax.Challenge.Feasibility
