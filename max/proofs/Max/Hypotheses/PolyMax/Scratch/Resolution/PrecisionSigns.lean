import Max.Hypotheses.PolyMax.Scratch.Resolution.Precision

/-! # One terminal scale for the full sign cube

The height representative preserves every signing in a regular chamber.
Every member of that one cube admits the same terminal depth. The reference
vertex attains the maximum for n sites. The total over all signings need not
be maximal. No choice of a representative depends on the signing tested.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.PrecisionSigns

open Challenge Chamber Electrostatics Conditioned Height Set

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {u : Fin n → ℤ} {a : Fin n → Fin 3 → ℤ}

def change (u : Fin n → ℤ) (s : Sheet.Signs n) (i : Fin n) := if s i then u i else -u i

theorem cast (u : Fin n → ℤ) (s : Sheet.Signs n) :
    (fun i => (change u s i : ℝ)) = Sheet.charges (fun i => (u i : ℝ)) s := by
  funext i
  cases hs : s i <;> simp [change, Sheet.charges, Sheet.polarity, hs]

theorem size (u : Fin n → ℤ) (s : Sheet.Signs n) (i : Fin n) :
    (change u s i).natAbs = (u i).natAbs := by
  cases hs : s i <;> simp [change, hs]

theorem simultaneous [NeZero n] (hn : 0 < n)
    (small : ∀ i, (u i).natAbs ≤ budget n)
    (box : ∀ i j, (a i j).natAbs ≤ budget n)
    (reg : AllGood (parameters (latticeSite ∘ a) (fun i => (u i : ℝ)))) (s : Sheet.Signs n) :
    InjOn (connectedComponentIn (smallField (latticeSite ∘ a)
      (Sheet.charges (fun i => (u i : ℝ)) s) ((2 : ℝ) ^ (2 ^ Precision.depth n : ℕ))⁻¹))
      {x | Equilibrium (latticeSite ∘ a) (Sheet.charges (fun i => (u i : ℝ)) s) x} := by
  have good : Good (parameters (latticeSite ∘ a) (Sheet.charges (fun i => (u i : ℝ)) s)) := reg s
  rw [← cast] at good ⊢
  have nz : (change u s ⟨0, hn⟩ : ℝ) ≠ 0 := good.active _
  exact Precision.integer hn ⟨_, Int.cast_ne_zero.mp nz⟩
    (fun i => (size u s i).trans_le (small i)) box good.regular

structure Witness [NeZero n] (u : Fin n → ℤ) (a : Fin n → Fin 3 → ℤ) : Prop where
  small : ∀ i, (u i).natAbs ≤ budget n
  box : ∀ i j, (a i j).natAbs ≤ budget n
  regular : AllGood (parameters (latticeSite ∘ a) (fun i => (u i : ℝ)))
  initial : {x | Equilibrium (latticeSite ∘ a) (fun i => (u i : ℝ)) x}.encard = maxCount n
  separated : ∀ s, InjOn (connectedComponentIn (smallField (latticeSite ∘ a)
    (Sheet.charges (fun i => (u i : ℝ)) s) ((2 : ℝ) ^ (2 ^ Precision.depth n : ℕ))⁻¹))
    {x | Equilibrium (latticeSite ∘ a) (Sheet.charges (fun i => (u i : ℝ)) s) x}

theorem maximum (n : ℕ) (hn : 0 < n) :
    letI : NeZero n := ⟨hn.ne'⟩
    ∃ u a, Witness (n := n) u a := by
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨p, bd, _, g, r⟩ := record_grid hn
  obtain ⟨u, a, small, box, reg, same, _⟩ := integer_all (budget_pos n) bd g
  refine ⟨u, a, small, box, reg, ?_, simultaneous hn small box reg⟩
  have eq := congrFun same (fun _ => true)
  rw [spectrum_id, spectrum_id, charges_parameters, positions_parameters] at eq
  have roots : {x | Equilibrium (latticeSite ∘ a) (fun i => (u i : ℝ)) x} =
      equilibria (fun i => (u i : ℝ)) (latticeSite ∘ a) :=
    Set.ext fun _ => Challenge.mem_iff.symm
  rw [roots]
  exact eq.trans r

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.PrecisionSigns
