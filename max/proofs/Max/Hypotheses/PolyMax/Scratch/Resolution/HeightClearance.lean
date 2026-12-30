import Max.Hypotheses.PolyMax.Scratch.Resolution.LiftCleared

/-! # A single relation for every sheet

The auxiliary dimension is exactly 2^n. All other interpolation indices
are spatial. The coefficient bit cost is linear in the integer bit height
up to a polynomial in n, multiplied by 2^n. This cost is shared across
signings, without an additional sign count.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightClearance

open Height LiftRadical LiftCleared Finset

set_option autoImplicit false
noncomputable section

def exponent (n : ℕ) := n + 3 * (Nat.clog 2 n + 8)

def allowance (n h b : ℕ) := FloorEigen.cost (bits n h b) (exponent n)

variable {n h b : ℕ} {a : Fin n → Fin 3 → ℤ} {q : Fin n → ℤ} {c : Axis n → ℕ}

theorem rows (hn : 0 < n) :
    Fintype.card (Finset (Fin n)) * (4 * (degree n+1)) ^ Fintype.card (Fin 3) ≤
      2 ^ exponent n := by
  rw [Fintype.card_finset, Fintype.card_fin, Fintype.card_fin, exponent, pow_add,
    mul_comm 3, pow_mul]
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
  rw [degree, pow_add]
  have := Nat.le_pow_clog (by decide : 1 < 2) n
  omega

theorem relation (H : HeightData.Data a q h) (hn : 0 < n) (small : ∀ j, c j ≤ 2^b) :
    ∃ Q : Poly (Option (Fin 3)), Q ≠ 0 ∧ weight Q ≤ 2 ^ allowance n h b ∧
      ∀ (x : Space) (r : Fin n → ℝ) (y : Option (Fin 3) → ℝ),
        Radial (LiftInteger.sites a) x r → (∀ i, value (bottom a q i) x ≠ 0) →
        (∀ i, top a q c i x r = value (bottom a q i) x * y i) → value Q y = 0 := by
  choose P cost eq using top_cost H small
  obtain ⟨Q, nz, bound, graph⟩ := FloorEigen.dependence (rows hn)
    (fun i s u => (cost i s u).degree) (fun i => (bottom_cost H b i).degree)
    (fun i s u => (cost i s u).bits) (fun i => (bottom_cost H b i).bits)
  refine ⟨Q, nz, bound, fun x r y hr den matchY => graph y
    ⟨x, basis r, ⟨∅, by simp [basis]⟩, den, fun i s => ?_⟩⟩
  rw [eq i x r hr s, matchY i]

theorem continuous {f : Features n} {p : Fin n → Space} {d : ℕ} (h : Model p f d b)
    {r : Space → Fin n → ℝ} (hr : ∀ x, Radial p x (r x)) (cont : Continuous r) :
    Continuous (fun x => f x (r x)) := by
  obtain ⟨A, _, eq⟩ := h
  have ev : (fun x => f x (r x)) =
      fun x : Space => ∑ u, value (A ∅ u) x * basis (r x) u := by
    funext x
    rw [eq x (r x) (hr x) ∅]
    simp [basis]
  rw [ev]
  apply continuous_finsetSum
  intro u _
  have spatial : Continuous (fun x : Space => value (A ∅ u) x) :=
    (differentiable_value _).continuous.comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous
  refine spatial.mul ?_
  unfold basis
  exact continuous_finsetProd _ fun i _ => (continuous_apply i).comp cont

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightClearance
