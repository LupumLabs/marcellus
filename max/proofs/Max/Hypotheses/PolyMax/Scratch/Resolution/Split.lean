import Max.Hypotheses.PolyMax.Scratch.Resolution.SplitTrap

/-! # A single well-conditioned observation precludes every downstream split

The condition is imposed at any point of the retained component, even
when that point is neither a root nor a core witness. At every finer
precision there is at most one descendant. Thus any positive rank, or
even a split at much greater depth, forces small gain on the entire
parent component. This applies to both occupied and approximate trees.

Controlling how often a branch can pass through such components remains
open for arbitrary signed arrays.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.Split

open Electrostatics Conditioned Component SplitScale Set

set_option autoImplicit false
noncomputable section

variable {n j k d L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {x y : Space}
variable {U A B D : Set Space} {active : ∃ i, q i ≠ 0} {fee : ℕ → ℕ}

theorem inside (a : A ∈ nodes p active U j) (hx : x ∈ A) : x ∈ smallField p q (tau j) := by
  have h := label p active U a hx
  rw [h] at hx
  exact connectedComponentIn_subset _ _ hx

theorem close (a : A ∈ nodes p active U j) (hx : x ∈ A) (hy : y ∈ A)
    (f : 2 * L + 24 ≤ 2^j) (g : Gain p q x L) : dist x y < reach p x L := by
  have fine : tau j ≤ ((2:ℝ)^(2*L+24))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) f)
  rw [label p active U a hx] at hy
  exact SplitTrap.trapped active g (inside a hx) fine hy

/-- Any two retained components at the same depth inside A coincide. -/
theorem single (a : A ∈ nodes p active U j) (hx : x ∈ A) (f : 2 * L + 24 ≤ 2^j)
    (g : Gain p q x L) (b : B ∈ nodes p active U k) (ba : B ⊆ A)
    (c : D ∈ nodes p active U k) (da : D ⊆ A) : B = D := by
  obtain ⟨y,⟨_,hy⟩,rfl⟩ := (member p active U).mp b
  obtain ⟨z,⟨_,hz⟩,rfl⟩ := (member p active U).mp c
  have ya := ba (mem_connectedComponentIn (core_small active hy))
  have za := da (mem_connectedComponentIn (core_small active hz))
  exact SplitChord.same active (inside a hx).1 g (close a hx ya f g).le
    (close a hx za f g).le (positive k) hy hz

/-- No descendant of the indicated component can have two children. -/
theorem arity (a : A ∈ nodes p active U j) (hx : x ∈ A) (f : 2 * L + 24 ≤ 2^j)
    (g : Gain p q x L) (ba : B ⊆ A) : (children p active U k B).card ≤ 1 := by
  apply Finset.card_le_one_iff.mpr
  intro D E hd he
  obtain ⟨d,db⟩ := (edge p active U).mp hd
  obtain ⟨e,eb⟩ := (edge p active U).mp he
  exact single a hx f g d (db.trans ba) e (eb.trans ba)

theorem zero (a : A ∈ nodes p active U j) (hx : x ∈ A) (f : 2 * L + 24 ≤ 2^j)
    (g : Gain p q x L) (ba : B ⊆ A) (free : fee 1 = 0) :
    Tree.rank fee (children p active U) d k B = 0 := by
  induction d generalizing k B with
  | zero => rfl
  | succ d ih =>
    rcases (children p active U k B).eq_empty_or_nonempty with empty | ⟨D,hD⟩
    · simp [Tree.rank,Tree.score,empty]
    have one := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hD,fun _ he => Finset.card_le_one_iff.mp (arity a hx f g ba) he hD⟩
    rw [Tree.unary free one]
    exact ih (((edge p active U).mp hD).2.trans ba)

/-- Positive downstream rank forces loss of derivative gain everywhere in the component. -/
theorem obstruction (a : A ∈ nodes p active U j) (free : fee 1 = 0)
    (high : 0 < Tree.rank fee (children p active U) d j A) (f : 2 * L + 24 ≤ 2^j) :
    ∀ x ∈ A, ¬ Gain p q x L := by
  intro x hx g
  exact high.ne' (zero a hx f g (Subset.refl A) free)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.Split
