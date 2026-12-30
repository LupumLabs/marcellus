import Max.Hypotheses.PolyMax.Annulus.Control
import Max.Hypotheses.PolyMax.Annulus.Integer.Gram
import Max.Hypotheses.PolyMax.Discrete.Basic

/-! # Polynomial control for lattice sites and integral charges

The only geometric condition is qualitative independence of the
tested lists of lifted columns. On a partial path we only test lists
containing a selected label, and only these labels need be active. -/

namespace Max.Hypotheses.PolyMax.Annulus

open Matrix Finset Distance

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Fin 3 → ℤ} {q : Fin n → ℤ} {H : ℝ}

namespace Integer

private abbrev Row := Option (Option (Fin 3))

private def flatten : Ambient →ₗ[ℂ] (Row → ℂ) where
  toFun v := fun i => i.elim v.1 fun j => j.elim v.2.2 v.2.1
  map_add' _ _ := funext fun i => by rcases i with _ | (_ | _) <;> rfl
  map_smul' _ _ := funext fun i => by rcases i with _ | (_ | _) <;> rfl

private theorem inject : Function.Injective flatten := by
  intro v w h
  exact Prod.ext (congrFun h none) (Prod.ext
    (funext fun i => congrFun h (some (some i))) (congrFun h (some none)))

private theorem flatten_norm (v : Ambient) : ‖flatten v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  rw [Prod.norm_def, Prod.norm_def]
  rintro (_ | (_ | i))
  · exact le_max_left ..
  · exact le_max_of_le_right (le_max_right ..)
  exact le_max_of_le_right (le_max_of_le_left (norm_le_pi_norm _ i))

private theorem integral (p : Fin n → Fin 3 → ℤ) (i : Option (Fin n)) (j : Row) :
    ∃ z : ℤ, flatten (column (latticeSite ∘ p) i) j = z := by
  cases i with
  | none =>
    rcases j with _ | (_ | _)
    · exact ⟨0, (Int.cast_zero).symm⟩
    · exact ⟨1, (Int.cast_one).symm⟩
    exact ⟨0, (Int.cast_zero).symm⟩
  | some i =>
    rcases j with _ | (_ | j)
    · exact ⟨1, (Int.cast_one).symm⟩
    · refine ⟨∑ k, p i k ^ 2, ?_⟩
      change ∑ k, ((p i k : ℝ) : ℂ) ^ 2 = _
      simp
    exact ⟨p i j, Complex.ofReal_intCast _⟩

theorem site_norm (hH : 2 ≤ H) (hp : ∀ i j, |(p i j : ℝ)| ≤ H) (i : Fin n) :
    ‖latticeSite (p i)‖ ≤ H^2 := by
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _j : Fin 3, H^2 := by
      apply sum_le_sum
      intro j _
      exact pow_le_pow_left₀ (norm_nonneg _)
        (by simpa only [latticeSite, WithLp.ofLp_toLp, Real.norm_eq_abs] using hp i j) 2
    _ = 3 * H^2 := by simp
    _ ≤ H^2 * H^2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    _ = _ := by ring

/-- The quantitative gain bound on each selected list of at most
four columns follows from independence and the site height alone. -/
theorem margin_list (hH : 2 ≤ H) (hp : ∀ i j, |(p i j : ℝ)| ≤ H)
    {s : Finset (Option (Fin n))} (hs : s.card ≤ 4)
    (li : LinearIndependent ℂ (fun i : s => column (latticeSite ∘ p) i))
    (c : Option (Fin n) → ℂ) (i) (hi : i ∈ s) :
    ‖c i‖ ≤ H^50 * ‖∑ j ∈ s, c j • column (latticeSite ∘ p) j‖ := by
  let v (j : s) := column (latticeSite ∘ p) j
  let A : Matrix Row s ℂ := Matrix.of fun k j => flatten (v j) k
  have col : LinearIndependent ℂ A.col :=
    li.map' flatten (LinearMap.ker_eq_bot.mpr inject)
  have bound (k : Row) (j : s) : ‖A k j‖ ≤ H^4 := by
    refine (norm_le_pi_norm (flatten (v j)) k).trans ((flatten_norm _).trans ?_)
    change ‖column (latticeSite ∘ p) j.val‖ ≤ H^4
    cases j.val with
    | none =>
      have le : 1 ≤ H^4 := one_le_pow₀ (by linarith)
      simpa [column, Prod.norm_def] using le
    | some t =>
      exact (column_le (p := latticeSite ∘ p) (by nlinarith : 2 ≤ H^2)
        (site_norm hH hp) t).trans_eq (by ring)
  let d (j : s) := c j
  have e : A *ᵥ d = flatten (∑ j ∈ s, c j • column (latticeSite ∘ p) j) := by
    rw [sum_subtype s (p := fun i => i ∈ s) (F := inferInstanceAs (Fintype ↥s))
      (fun _ => Iff.rfl), map_sum]
    funext k
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun _ _ => mul_comm ..
  have eq := coefficient (by simpa using hs : Fintype.card s ≤ 4)
    (by simp [Row]) hH bound (fun k j => integral p j k) col d ⟨i,hi⟩
  rw [e] at eq
  exact eq.trans (mul_le_mul_of_nonneg_left (flatten_norm _) (by positivity))

end Integer

/-- Integral data on a chosen path admit a polynomial control parameter. -/
theorem controlled_integer_marked {u : Fin m ↪ Fin n}
    (hH : 2 ≤ H) (hn : (n:ℝ) ≤ H)
    (hp : ∀ i j, |(p i j : ℝ)| ≤ H) (hq : ∀ i, |(q i : ℝ)| ≤ H)
    (nz : ∀ j, q (u j) ≠ 0)
    (li : ∀ j (s : Finset (Option (Fin n))), s.card ≤ 4 → some (u j) ∈ s →
      LinearIndependent ℂ (fun i : s => column (latticeSite ∘ p) i)) :
    Controlled (latticeSite ∘ p) (fun i => (q i : ℝ)) u (H^50) := by
  have h : 1 ≤ H := by linarith
  have le : H ≤ H^50 := le_self_pow₀ h (by decide)
  refine ⟨hH.trans le, hn.trans le, fun i =>
    (Integer.site_norm hH hp i).trans (pow_le_pow_right₀ h (by decide)), ?_, ?_, ?_⟩
  · exact fun j s hs hj => Integer.margin_list hH hp hs (li j s hs hj)
  · exact fun j => Int.cast_ne_zero.mpr (nz j)
  intro i j
  have one : 1 ≤ |(q (u j) : ℝ)| := by exact_mod_cast Int.one_le_abs (nz j)
  exact ((hq i).trans le).trans (le_mul_of_one_le_right (by positivity) one)

/-- The full path specialization tests every independent column list. -/
theorem controlled_integer (hH : 2 ≤ H) (hn : (n:ℝ) ≤ H)
    (hp : ∀ i j, |(p i j : ℝ)| ≤ H) (hq : ∀ i, |(q i : ℝ)| ≤ H)
    (nz : ∀ i, q i ≠ 0)
    (li : ∀ s : Finset (Option (Fin n)), s.card ≤ 4 →
      LinearIndependent ℂ (fun i : s => column (latticeSite ∘ p) i)) :
    Controlled (latticeSite ∘ p) (fun i => (q i : ℝ)) (Function.Embedding.refl _) (H^50) :=
  controlled_integer_marked hH hn hp hq nz (fun _ s hs _ => li s hs)

end
end Max.Hypotheses.PolyMax.Annulus
