import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ConverseSparse
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Exclusion

/-! # The exact signed-source alternative at two prescribed observations

Failure of separation implies exact synthesis of any pair of jets with at
most ten distinct sites. For the particular target with zero gradients and
both Hessians equal to minus the identity, both negative marks are compulsory.
This gives an obstruction in the opposite direction to the dual theorem.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ConverseSigned

open Module Jet Cone Exclusion ConverseCone ConverseSparse Finset

set_option autoImplicit false
noncomputable section

variable {x y a b : V} {n : ℕ} {p : Fin n → V} {q : Fin n → ℝ}

/-- Source locations avoiding both observations. -/
abbrev Position (x y : V) := {z : V // z ≠ x ∧ z ≠ y}

/-- The charge at either marked location has the reversed sign. -/
def polarity (a b z : V) : ℝ := by
  classical
  exact if z = a ∨ z = b then -1 else 1

def generator (a b x y : V) (z : Position x y) : Two :=
  polarity a b z • source x y z

/-- The sign test on all generators is precisely the certificate condition. -/
theorem certificate_iff (opp : Opposite a b x y) (L : Dual ℝ Two) :
    Certificate x y a b L ↔ L ≠ 0 ∧ ∀ z, 0 ≤ L (generator a b x y z) := by
  obtain ⟨_, ax, ay, bx, by'⟩ := distinct opp
  constructor
  · intro c
    refine ⟨c.ne, fun z => ?_⟩
    rw [generator, map_smul, smul_eq_mul]
    by_cases ha : z.val = a
    · simpa [polarity, ha] using c.left
    by_cases hb : z.val = b
    · simpa [polarity, hb] using c.right
    simpa [polarity, ha, hb] using c.other _ z.property.1 z.property.2 ha hb
  rintro ⟨nz, test⟩
  refine ⟨nz, ?_, ?_, fun z zx zy za zb => ?_⟩
  · simpa [generator, polarity] using test ⟨a, ax, ay⟩
  · simpa [generator, polarity] using test ⟨b, bx, by'⟩
  · simpa [generator, polarity, za, zb] using test ⟨z, zx, zy⟩

/-- A configuration with the prescribed signs, permitting either mark to be absent. -/
structure Signed (a b x y : V) (p : Fin n → V) (q : Fin n → ℝ) : Prop where
  inj : Function.Injective p
  avoid₁ : ∀ i, p i ≠ x
  avoid₂ : ∀ i, p i ≠ y
  negative : ∀ i, p i = a ∨ p i = b → q i < 0
  positive : ∀ i, p i ≠ a → p i ≠ b → 0 < q i

/-- Unrestricted synthesis, using the actual physical atom for every label. -/
theorem realize (opp : Opposite a b x y) (fail : ¬∃ L, Certificate x y a b L) (J : Two) :
    ∃ (n : ℕ) (_ : n ≤ 10) (p : Fin n → V) (q : Fin n → ℝ),
      Signed a b x y p q ∧ paired p x y q = J := by
  have none : ∀ L : Dual ℝ Two, (∀ z, 0 ≤ L (generator a b x y z)) → L = 0 := by
    intro L h
    by_contra nz
    exact fail ⟨L, (certificate_iff opp L).mpr ⟨nz, h⟩⟩
  obtain ⟨s, w, card, _, hw, eq⟩ := sparse (universal _ none J)
  let e := (Fintype.equivFin (↥s)).symm
  let P (i) := (e i).val.val
  let Q (i) := w (e i).val * polarity a b (P i)
  refine ⟨_, by simpa only [Fintype.card_coe, dim_two] using card, P, Q,
    ⟨?_, fun i => (e i).val.property.1, fun i => (e i).val.property.2, ?_, ?_⟩, ?_⟩
  · exact Subtype.val_injective.comp (Subtype.val_injective.comp e.injective)
  · intro i hi
    have h := hw _ (e i).property
    simpa [Q, polarity, hi] using h
  · intro i ha hb
    simpa [Q, polarity, ha, hb] using hw _ (e i).property
  rw [paired_eq]
  rw [← s.sum_attach] at eq
  change ∑ i, (w (e i).val * polarity a b (e i).val.val) •
    source x y (e i).val.val = J
  simp only [mul_smul]
  exact (e.sum_comp (fun j => w j.val • generator a b x y j.val)).trans eq

/-- With only one possible negative position, a transverse direction has
nonnegative S. This also excludes an empty list of negative labels. -/
theorem needs_two (ax : a ≠ x) (weak : ∀ i, p i ≠ a → 0 ≤ q i)
    (h : Neg (load p x q).2) : False := by
  let d := a - x
  let u : V := (-d.2, d.1)
  have un : u ≠ 0 := by
    intro eq
    have h₁ := congrArg Prod.fst eq
    have h₂ := congrArg Prod.snd eq
    simp [u] at h₁ h₂
    exact sub_ne_zero.mpr ax (show d = 0 from Prod.ext h₂ h₁)
  apply (h u un).not_ge
  change 0 ≤ quad u (∑ i, q i • atom (p i - x)).2
  rw [Prod.snd_sum, map_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [Prod.smul_snd, map_smul, smul_eq_mul, atom, map_smul, smul_eq_mul, quad_outer]
  by_cases hi : p i = a
  · have he : dot (p i - x) u = 0 := by rw [hi]; change dot d u = 0; unfold dot u; ring
    rw [he, zero_pow (by decide : 2 ≠ 0), mul_zero, mul_zero]
  have := weak i hi
  unfold radius
  positivity

/-- Both negative marks occur in every such realization of a dominant first jet. -/
theorem marks (opp : Opposite a b x y) (sites : Signed a b x y p q)
    (h : Neg (load p x q).2) : (∃ k, p k = a) ∧ ∃ l, p l = b := by
  obtain ⟨_, ax, _, bx, _⟩ := distinct opp
  constructor
  · by_contra! no
    exact needs_two bx (fun i hi => (sites.positive i (no i) hi).le) h
  · by_contra! no
    exact needs_two ax (fun i hi => (sites.positive i hi (no i)).le) h

/-- Prescribe vanishing gradient and the round Hessian −I. -/
def roundJet : One := (0, (-1, 0, -1))

theorem max_round : MaxJet roundJet := by
  refine ⟨rfl, ?_⟩
  rw [Cone.neg_iff]
  norm_num [roundJet, Jet.hess]

/-- Physical chart data at specified marks, with the bound including the two marks. -/
def RoundPair (a b x y : V) : Prop :=
  ∃ (n : ℕ) (_ : n ≤ 10) (p : Fin n → V) (q : Fin n → ℝ) (k l : Fin n),
    Signed a b x y p q ∧ p k = a ∧ p l = b ∧
      load p x q = roundJet ∧ load p y q = roundJet

/-- A fixed-observation alternative. Either there is a test against every source,
or at most ten sites give simultaneous prescribed round critical jets. -/
theorem alternative (opp : Opposite a b x y) :
    (¬∃ L, Certificate x y a b L) ↔ RoundPair a b x y := by
  constructor
  · intro fail
    obtain ⟨n, bound, P, Q, signs, eq⟩ := realize opp fail (roundJet, roundJet)
    have ex : load P x Q = roundJet := congrArg Prod.fst eq
    have ey : load P y Q = roundJet := congrArg Prod.snd eq
    have h : Dominant (load P x Q) := ex.symm ▸ dominant_of_max max_round
    obtain ⟨⟨k, ha⟩, l, hb⟩ := marks opp signs h.2
    exact ⟨n, bound, P, Q, k, l, signs, ha, hb, ex, ey⟩
  rintro ⟨n, _, P, Q, _, _, signs, _, _, ex, ey⟩ ⟨L, cert⟩
  obtain ⟨xy, ax, ay, bx, by'⟩ := distinct opp
  exact no_dominant cert xy ax ay bx by' signs.avoid₁ signs.avoid₂
    (fun i ha hb => (signs.positive i ha hb).le)
    (ex.symm ▸ dominant_of_max max_round) (ey.symm ▸ dominant_of_max max_round)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ConverseSigned
