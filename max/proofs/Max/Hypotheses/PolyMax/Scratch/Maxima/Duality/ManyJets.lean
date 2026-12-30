import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ConverseSigned

/-! # Exact compression of jets at a finite list of observations

Keep a subset of the original labels, multiplying each retained charge by a
strictly positive scalar. At r points the gradients and plane Hessians can
be preserved exactly with at most 5r labels. For a maximal first jet both
negative labels are compulsory. No generic position assumption is needed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ManyJets

open Module Jet ConverseCone ConverseSparse ConverseSigned Finset

set_option autoImplicit false
noncomputable section

variable {n r : ℕ} {p : Fin n → V} {q : Fin n → ℝ} {x : Fin r → V}

/-- Dimension of the data required at r sites, without potential values. -/
theorem dim (r : ℕ) : finrank ℝ (Fin r → One) = 5 * r := by
  norm_num [finrank_pi_fintype, Jet.One, V, Jet.Sym, finrank_prod, Nat.mul_comm]

/-- Reweight a subset of the original labels, preserving every observed jet. -/
theorem compress (p : Fin n → V) (q : Fin n → ℝ) (x : Fin r → V) :
    ∃ (m : ℕ) (_ : m ≤ 5 * r) (f : Fin m ↪ Fin n) (a : Fin m → ℝ),
      (∀ i, 0 < a i) ∧ ∀ j, load (p ∘ f) (x j) (fun i => a i * q (f i)) =
        load p (x j) q := by
  let g (i : Fin n) (j : Fin r) : One := q i • atom (p i - x j)
  have h : (∑ i, g i) ∈ hull g :=
    ⟨univ, fun _ => 1, fun _ _ => zero_le_one, by simp⟩
  obtain ⟨s, w, card, _, hw, eq⟩ := sparse h
  let e := (Fintype.equivFin (↥s)).symm
  let f : Fin (Fintype.card (↥s)) ↪ Fin n :=
    ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective⟩
  refine ⟨_, by simpa only [Fintype.card_coe, dim] using card, f, fun i => w (f i),
    fun i => hw _ (e i).property, fun j => ?_⟩
  rw [← s.sum_attach] at eq
  have reindex := (e.sum_comp (fun i => w i.val • g i.val)).trans eq
  have hj := congrFun reindex j
  simp only [Finset.sum_apply, Pi.smul_apply, g] at hj
  change ∑ i, (w (e i).val * q (e i).val) • atom (p (e i).val - x j) =
    ∑ i, q i • atom (p i - x j)
  simp only [mul_smul]
  exact hj

/-- A negative S at a single observation forces retention of each negative label.
Only the other mark can contribute negatively if the specified label is dropped. -/
theorem retained {m : ℕ} {k l : Fin n} {f : Fin m ↪ Fin n} {a : Fin m → ℝ}
    {z : V} (lz : p l ≠ z) (pos : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (ha : ∀ i, 0 < a i) (hm : Neg (load (p ∘ f) z (fun i => a i * q (f i))).2) :
    ∃ i, f i = k := by
  by_contra! none
  apply needs_two lz _ hm
  intro i hi
  exact mul_nonneg (ha i).le (pos (f i) (none i) (fun h => hi (congrArg p h)))

/-- If at least one observation is maximal, compression preserves both marks. -/
theorem marked {k l : Fin n} (pos : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (j : Fin r) (away : ∀ i, p i ≠ x j) (h : MaxJet (load p (x j) q)) :
    ∃ (m : ℕ) (_ : m ≤ 5 * r) (f : Fin m ↪ Fin n) (a : Fin m → ℝ) (u v : Fin m),
      f u = k ∧ f v = l ∧ (∀ i, 0 < a i) ∧
        ∀ t, load (p ∘ f) (x t) (fun i => a i * q (f i)) = load p (x t) q := by
  obtain ⟨m, bound, f, a, ha, eq⟩ := compress p q x
  have hn : Neg (load (p ∘ f) (x j) (fun i => a i * q (f i))).2 := by
    rw [eq]
    exact (dominant_of_max h).2
  obtain ⟨u, hu⟩ := retained (away l) pos ha hn
  obtain ⟨v, hv⟩ := retained (away k) (fun i hl hk => pos i hk hl) ha hn
  exact ⟨m, bound, f, a, u, v, hu, hv, ha, eq⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ManyJets
