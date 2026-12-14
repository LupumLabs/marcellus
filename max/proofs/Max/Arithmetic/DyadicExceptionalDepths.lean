import Max.Arithmetic.DyadicDepth
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!. Degree ties in the dyadic envelope of a finite polynomial family. -/

namespace Max.Arithmetic.DyadicExceptionalDepths

open Finset DyadicExchange

set_option autoImplicit false

variable {ι : Type*} {M V W : ℕ}

/-- The entries of each row are coefficients in ascending degree order. -/
abbrev Family (ι : Type*) (M : ℕ) := ι → Fin (M + 1) → ℤ

def value (c : Family ι M) (i : ι) (x : ℤ) : ℤ := ∑ j, c i j * x ^ j.val

def weight (c : Family ι M) (V : ℕ) (i : ι) (j : Fin (M + 1)) : ℕ∞ :=
  depth (c i j) + ↑(j.val * V)

variable [Fintype ι] {c : Family ι M}

noncomputable def envelope (c : Family ι M) (V : ℕ) : ℕ∞ :=
  univ.inf fun z : ι × Fin (M + 1) => weight c V z.1 z.2

noncomputable def actual (c : Family ι M) (V : ℕ) (a : ℤ) : ℕ∞ :=
  univ.inf fun i => depth (value c i (2 ^ V * a))

/-- Zero coefficients have infinite weight and are never active. -/
def Active (c : Family ι M) (V : ℕ) (j : Fin (M + 1)) : Prop :=
  envelope c V ≠ ⊤ ∧ ∃ i, envelope c V = weight c V i j

def Tie (c : Family ι M) (V : ℕ) : Prop :=
  ∃ j k, j < k ∧ Active c V j ∧ Active c V k

omit [Fintype ι] in
private lemma term (i : ι) (j : Fin (M + 1)) {a : ℤ} (ha : Odd a) :
    depth (c i j * (2 ^ V * a) ^ j.val) = weight c V i j := by
  have h₂ : emultiplicity (2 : ℤ) 2 = ((1 : ℕ) : ℕ∞) := emultiplicity_eq_coe.mpr (by decide)
  have h : emultiplicity (2 : ℤ) a = 0 := by
    rw [emultiplicity_eq_zero, ← even_iff_two_dvd, Int.not_even_iff_odd]
    exact ha
  simp only [weight, depth_eq, emultiplicity_mul Int.prime_two, emultiplicity_pow Int.prime_two,
    h₂, h, ENat.coe_one, mul_one, add_zero, ENat.coe_mul]

private lemma sum_lower {β : Type*} (s : Finset β) (f : β → ℤ) :
    s.inf (fun i => depth (f i)) ≤ depth (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [depth]
  | insert i s hi ih =>
    rw [sum_insert hi, inf_insert]
    refine (min_le_min le_rfl ih).trans ?_
    simp only [depth_eq]
    exact min_le_emultiplicity_add

theorem envelope_le (i : ι) (j : Fin (M + 1)) : envelope c V ≤ weight c V i j :=
  inf_le (mem_univ (i, j))

theorem lower {a : ℤ} (ha : Odd a) : envelope c V ≤ actual c V a := by
  refine Finset.le_inf fun i _ => le_trans ?_ (sum_lower univ (fun j => c i j * (2 ^ V * a) ^ j.val))
  refine Finset.le_inf fun j _ => ?_
  rw [term i j ha]
  exact envelope_le i j

/-- A single row works simultaneously for every odd part. Other rows
may have the same least coefficient degree. -/
theorem witness (hf : envelope c V ≠ ⊤)
    (hu : ∀ j k, Active c V j → Active c V k → j = k) :
    ∃ i, ∀ a : ℤ, Odd a → depth (value c i (2 ^ V * a)) = envelope c V := by
  have ne : (univ : Finset (ι × Fin (M + 1))).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hf (by rw [envelope, h, inf_empty])
  obtain ⟨⟨i, j⟩, _, eq⟩ := exists_mem_eq_inf _ ne (fun z => weight c V z.1 z.2)
  change envelope c V = weight c V i j at eq
  refine ⟨i, fun a ha => ?_⟩
  let f (k : Fin (M + 1)) := c i k * (2 ^ V * a) ^ k.val
  have first : depth (f j) = envelope c V := (term i j ha).trans eq.symm
  have rest : envelope c V < depth (∑ k ∈ univ.erase j, f k) := by
    refine lt_of_lt_of_le ((Finset.lt_inf_iff (lt_top_iff_ne_top.mpr hf)).mpr ?_) (sum_lower _ f)
    intro k hk
    rw [show depth (f k) = weight c V i k from term i k ha]
    exact (envelope_le i k).lt_of_ne fun he =>
      (mem_erase.mp hk).1 (hu k j ⟨hf, i, he⟩ ⟨hf, i, eq⟩)
  change depth (∑ k, f k) = _
  rw [← add_sum_erase _ _ (mem_univ j), ← first]
  have lt := first.trans_lt rest
  rw [depth_eq, depth_eq] at lt ⊢
  rw [emultiplicity_add_eq_min lt.ne, min_eq_left lt.le]

theorem unique (hu : ∀ j k, Active c V j → Active c V k → j = k)
    {a : ℤ} (ha : Odd a) : actual c V a = envelope c V := by
  refine le_antisymm ?_ (lower ha)
  by_cases hf : envelope c V = ⊤
  · rw [hf]; exact le_top
  obtain ⟨i, hi⟩ := witness hf hu
  exact (inf_le (mem_univ i)).trans_eq (hi a ha)

/-- Any degree active later is at most any degree active earlier. -/
theorem Active.descend {j k : Fin (M + 1)} (hj : Active c V j) (hk : Active c W k)
    (lt : V < W) : k ≤ j := by
  obtain ⟨fv, i, hi⟩ := hj
  obtain ⟨fw, r, hr⟩ := hk
  have left : weight c V i j ≤ weight c V r k := hi.ge.trans (envelope_le _ _)
  have right : weight c W r k ≤ weight c W i j := hr.ge.trans (envelope_le _ _)
  have fi : depth (c i j) ≠ ⊤ := fun h => fv (hi.trans (by simp [weight, h]))
  have fr : depth (c r k) ≠ ⊤ := fun h => fw (hr.trans (by simp [weight, h]))
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp fi
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp fr
  simp only [weight, ← hm, ← hn, ← ENat.coe_add, ENat.coe_le_coe] at left right
  change k.val ≤ j.val
  by_contra! h
  nlinarith

/-- Send each tie to its smaller active degree. The larger active
degree at the next tie is already at most this one. -/
theorem ties (c : Family ι M) :
    ∃ S : Finset ℕ, S.card ≤ M ∧ ∀ V, V ∈ S ↔ Tie c V := by
  classical
  let T := {V // Tie c V}
  choose j k h using fun v : T => v.property
  let f : T → Fin M := fun v => ⟨(j v).val, by
    have a : (j v).val < (k v).val := (h v).1
    have b := (k v).isLt
    omega⟩
  have desc : StrictAnti f := by
    intro v w lt
    exact (h w).1.trans_le ((h v).2.1.descend (h w).2.2 lt)
  letI : Fintype T := Fintype.ofInjective f desc.injective
  refine ⟨(univ : Finset T).image Subtype.val, ?_, ?_⟩
  · refine card_image_le.trans ?_
    rw [card_univ]
    simpa using Fintype.card_le_of_injective f desc.injective
  intro V
  constructor
  · intro hv
    obtain ⟨v, _, rfl⟩ := mem_image.mp hv
    exact v.property
  · intro hv
    exact mem_image.mpr ⟨⟨V, hv⟩, mem_univ _, rfl⟩

/-- A single exception list works for every odd part. For an empty
family or all zero coefficients both minima are infinite everywhere. -/
theorem exceptional_depths (c : Family ι M) :
    ∃ S : Finset ℕ, S.card ≤ M ∧ (∀ V, V ∈ S ↔ Tie c V) ∧
      ∀ V ∉ S, ∀ a : ℤ, Odd a → actual c V a = envelope c V := by
  obtain ⟨S, count, mem⟩ := ties c
  refine ⟨S, count, mem, ?_⟩
  intro V out a ha
  refine unique ?_ ha
  intro j k hj hk
  have no := mt (mem V).mpr out
  rcases lt_trichotomy j k with lt | eq | gt
  · exact (no ⟨j, k, lt, hj, hk⟩).elim
  · exact eq
  · exact (no ⟨k, j, gt, hk, hj⟩).elim

open Polynomial

noncomputable def coefficients (P : ι → ℤ[X]) (M : ℕ) : Family ι M :=
  fun i j => (P i).coeff j.val

omit [Fintype ι] in
theorem value_eq_eval (P : ι → ℤ[X]) (hd : ∀ i, (P i).natDegree ≤ M) (i : ι) (x : ℤ) :
    value (coefficients P M) i x = (P i).eval x := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hd i))]
  exact Fin.sum_univ_eq_sum_range (fun j => (P i).coeff j * x ^ j) (M + 1)

/-- No invariance of the actual minimum in the odd part is assumed.
At a tied depth the lower bound still applies. -/
theorem polynomials (P : ι → ℤ[X]) (hd : ∀ i, (P i).natDegree ≤ M) :
    ∃ S : Finset ℕ, S.card ≤ M ∧ ∀ V (a : ℤ), Odd a →
      let F := envelope (coefficients P M) V
      let D := univ.inf fun i => depth ((P i).eval (2 ^ V * a))
      F ≤ D ∧ (V ∉ S → D = F) := by
  obtain ⟨S, count, _, eq⟩ := exceptional_depths (coefficients P M)
  refine ⟨S, count, fun V a ha => ?_⟩
  have h := lower (c := coefficients P M) (V := V) ha
  simpa only [actual, value_eq_eval P hd] using And.intro h (fun hv => eq V hv a ha)

end Max.Arithmetic.DyadicExceptionalDepths
