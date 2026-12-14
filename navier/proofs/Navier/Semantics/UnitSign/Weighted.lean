import Navier.Semantics.UnitSign.Certificate

/-! Weighted-square identity certificates and their soundness.

A certificate for `p : ℚ[X]` of natural degree `d` records a scale `K > 0`, endpoint exponents
`α β : ℕ`, a square factor `S ≠ 0`, an offset `E ≥ 0` and two lists of pairs (weight `≥ 0`,
polynomial). Put `n = d - α - β - 2 deg S`, rejected if negative. The core is
`R = E + ∑ C F² + X (1 - X) ∑ D G²` for even `n = 2m`, with `deg F ≤ m`, `deg G ≤ m - 1` and the
second list empty when `m = 0`, and `R = E + X ∑ C F² + (1 - X) ∑ D G²` for odd `n = 2m + 1`,
with both degrees `≤ m`. The one checked identity is `K p = X^α (1 - X)^β S² R`. The claims add
scalar guards: `Positive` needs `E > 0`, `α = β = 0` and `S` constant; `FirstContact` needs
`E > 0`, `α = 0`, `β ≥ 1` and `S` constant.

Soundness uses only the scalar signs and the identity: `Weighted.nonneg_of_identity` and its
strict variants hold for every parity index and all lists, so neither the degree caps nor
`n ≥ 0` matter for soundness. They fix the natural degrees for completeness and size. Read
literally, the contract accepts nothing false: the three soundness theorems below cover every
certificate it accepts. The zero polynomial passes the general branch with its canonical
certificate and has none with `E > 0` (`WeightedCertificate.Valid.offset_of_zero`), so it is
accepted only as `Nonnegative`.

`IntWeightedCertificate` is the integer-scaled form an integer checker replays; it maps to a
valid rational certificate (`IntWeightedCertificate.Valid.toRat`), hence is sound. -/

namespace Navier.Semantics.UnitSign

open Polynomial

set_option autoImplicit false

noncomputable section

namespace Weighted

section Ring

variable {R S : Type*} [CommRing R] [CommRing S]

/-- `∑ c * f ^ 2` over a list of pairs (weight, polynomial). -/
def sumSq (l : List (R × R[X])) : R[X] := (l.map fun e => C e.1 * e.2 ^ 2).sum

@[simp] theorem sumSq_nil : sumSq ([] : List (R × R[X])) = 0 := rfl

@[simp] theorem sumSq_cons (e : R × R[X]) (l : List (R × R[X])) :
    sumSq (e :: l) = C e.1 * e.2 ^ 2 + sumSq l := by
  simp [sumSq]

@[simp] theorem sumSq_append (l₁ l₂ : List (R × R[X])) :
    sumSq (l₁ ++ l₂) = sumSq l₁ + sumSq l₂ := by
  simp [sumSq]

/-- The core at formal degree `n`: even and odd interval forms, plus the offset. -/
def core (n : ℕ) (E : R) (first second : List (R × R[X])) : R[X] :=
  if n % 2 = 0 then C E + sumSq first + X * (1 - X) * sumSq second
  else C E + X * sumSq first + (1 - X) * sumSq second

theorem core_even (m : ℕ) (E : R) (first second : List (R × R[X])) :
    core (2 * m) E first second = C E + sumSq first + X * (1 - X) * sumSq second := by
  simp [core]

theorem core_odd (m : ℕ) (E : R) (first second : List (R × R[X])) :
    core (2 * m + 1) E first second = C E + X * sumSq first + (1 - X) * sumSq second := by
  simp [core, Nat.add_mod]

theorem core_offset (n : ℕ) (E : R) (first second : List (R × R[X])) :
    core n E first second = C E + core n 0 first second := by
  unfold core
  split_ifs <;> simp only [C_0, zero_add] <;> ring

/-- Natural degree caps at formal degree `n = 2m` or `2m + 1`. In the even case
`deg G + 1 ≤ m` forces the second list to be empty when `m = 0`. -/
def Caps (n : ℕ) (first second : List (R × R[X])) : Prop :=
  if n % 2 = 0 then
    (∀ e ∈ first, e.2.natDegree ≤ n / 2) ∧ ∀ e ∈ second, e.2.natDegree + 1 ≤ n / 2
  else (∀ e ∈ first, e.2.natDegree ≤ n / 2) ∧ ∀ e ∈ second, e.2.natDegree ≤ n / 2

theorem caps_even {m : ℕ} {first second : List (R × R[X])} :
    Caps (2 * m) first second ↔
      (∀ e ∈ first, e.2.natDegree ≤ m) ∧ ∀ e ∈ second, e.2.natDegree + 1 ≤ m := by
  simp [Caps]

theorem caps_odd {m : ℕ} {first second : List (R × R[X])} :
    Caps (2 * m + 1) first second ↔
      (∀ e ∈ first, e.2.natDegree ≤ m) ∧ ∀ e ∈ second, e.2.natDegree ≤ m := by
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  simp [Caps, h1, h2]

/-- Entrywise image of a list under a ring map. -/
def mapList (f : R →+* S) (l : List (R × R[X])) : List (S × S[X]) :=
  l.map fun e => (f e.1, e.2.map f)

theorem sumSq_map (f : R →+* S) (l : List (R × R[X])) :
    (sumSq l).map f = sumSq (mapList f l) := by
  induction l with
  | nil => simp [mapList]
  | cons e l ih =>
    simp only [sumSq_cons, Polynomial.map_add, Polynomial.map_mul, map_C, Polynomial.map_pow,
      ih, mapList, List.map_cons]

theorem core_map (f : R →+* S) (n : ℕ) (E : R) (first second : List (R × R[X])) :
    (core n E first second).map f = core n (f E) (mapList f first) (mapList f second) := by
  unfold core
  split_ifs <;> simp [sumSq_map]

theorem caps_map (f : R →+* S) {n : ℕ} {first second : List (R × R[X])}
    (h : Caps n first second) : Caps n (mapList f first) (mapList f second) := by
  unfold Caps at h ⊢
  have hl {l : List (R × R[X])} {b : ℕ} (hb : ∀ e ∈ l, e.2.natDegree + b ≤ n / 2) :
      ∀ e ∈ mapList f l, e.2.natDegree + b ≤ n / 2 := by
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact le_trans (by simpa using natDegree_map_le) (hb e' he')
  split_ifs at h ⊢
  · exact ⟨hl (b := 0) h.1, hl h.2⟩
  · exact ⟨hl (b := 0) h.1, hl (b := 0) h.2⟩

end Ring

/-- Nonnegative weights. -/
def Weights {R : Type*} [CommRing R] [PartialOrder R] (l : List (R × R[X])) : Prop :=
  ∀ e ∈ l, 0 ≤ e.1

theorem aeval_sumSq_nonneg {l : List (ℚ × ℚ[X])} (hl : Weights l) (u : ℝ) :
    0 ≤ aeval u (sumSq l) := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have he : (0 : ℝ) ≤ e.1 := by exact_mod_cast hl e (List.mem_cons_self ..)
    rw [sumSq_cons, map_add]
    have := ih fun e' h => hl e' (List.mem_cons_of_mem _ h)
    simp only [map_mul, aeval_C, map_pow, eq_ratCast]
    positivity

/-- On `[0, 1]` the core is at least its offset, for every parity index and all lists. -/
theorem offset_le_core {n : ℕ} {E : ℚ} {first second : List (ℚ × ℚ[X])}
    (h₁ : Weights first) (h₂ : Weights second) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (E : ℝ) ≤ aeval u (core n E first second) := by
  have a := aeval_sumSq_nonneg h₁ u
  have b := aeval_sumSq_nonneg h₂ u
  have u0 := hu.1
  have u1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  unfold core
  split_ifs
  · simp only [map_add, map_mul, aeval_C, aeval_X, map_sub, map_one, eq_ratCast]
    have : 0 ≤ u * (1 - u) * aeval u (sumSq second) := by positivity
    linarith
  · simp only [map_add, map_mul, aeval_C, aeval_X, map_sub, map_one, eq_ratCast]
    have : 0 ≤ u * aeval u (sumSq first) := by positivity
    have : 0 ≤ (1 - u) * aeval u (sumSq second) := by positivity
    linarith

/-- Soundness of `Nonnegative` from the identity and the scalar signs alone: no degree caps,
any parity index `n`. -/
theorem nonneg_of_identity {p : ℚ[X]} {K E : ℚ} {α β n : ℕ} {S : ℚ[X]}
    {first second : List (ℚ × ℚ[X])} (hK : 0 < K) (hE : 0 ≤ E) (h₁ : Weights first)
    (h₂ : Weights second)
    (hid : C K * p = X ^ α * (1 - X) ^ β * S ^ 2 * core n E first second) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aeval u p := by
  intro u hu
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hR : (0 : ℝ) ≤ aeval u (core n E first second) :=
    le_trans (by exact_mod_cast hE) (offset_le_core h₁ h₂ hu)
  have h := congrArg (aeval u) hid
  simp only [map_mul, aeval_C, map_pow, aeval_X, map_sub, map_one, eq_ratCast] at h
  have u0 := hu.1
  have u1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  have : 0 ≤ u ^ α * (1 - u) ^ β * aeval u S ^ 2 * aeval u (core n E first second) := by
    positivity
  rw [← h] at this
  exact nonneg_of_mul_nonneg_right (by linarith) hK'

/-- Soundness of `Positive` from the identity: `E > 0`, `α = β = 0`, `S` a nonzero constant. -/
theorem pos_of_identity {p : ℚ[X]} {K E : ℚ} {n : ℕ} {S : ℚ[X]}
    {first second : List (ℚ × ℚ[X])} (hK : 0 < K) (hE : 0 < E) (h₁ : Weights first)
    (h₂ : Weights second) (hd : S.natDegree = 0) (hS : S ≠ 0)
    (hid : C K * p = S ^ 2 * core n E first second) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p := by
  intro u hu
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hR : (0 : ℝ) < aeval u (core n E first second) :=
    lt_of_lt_of_le (by exact_mod_cast hE) (offset_le_core h₁ h₂ hu)
  have h := congrArg (aeval u) hid
  simp only [map_mul, aeval_C, map_pow, eq_ratCast] at h
  have hs : 0 < aeval u S ^ 2 := by
    have := square_aeval_ne hd hS u
    positivity
  have := mul_pos hs hR
  rw [← h] at this
  exact pos_of_mul_pos_right this hK'.le

/-- Soundness of `FirstContact` from the identity: `E > 0`, `α = 0`, `β ≥ 1`, `S` a nonzero
constant. -/
theorem firstContact_of_identity {p : ℚ[X]} {K E : ℚ} {β n : ℕ} {S : ℚ[X]}
    {first second : List (ℚ × ℚ[X])} (hK : 0 < K) (hE : 0 < E) (h₁ : Weights first)
    (h₂ : Weights second) (hβ : 1 ≤ β) (hd : S.natDegree = 0) (hS : S ≠ 0)
    (hid : C K * p = (1 - X) ^ β * S ^ 2 * core n E first second) :
    (∀ u ∈ Set.Ico (0 : ℝ) 1, 0 < aeval u p) ∧ aeval (1 : ℝ) p = 0 := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  constructor
  · intro u hu
    have hR : (0 : ℝ) < aeval u (core n E first second) :=
      lt_of_lt_of_le (by exact_mod_cast hE) (offset_le_core h₁ h₂ ⟨hu.1, hu.2.le⟩)
    have h := congrArg (aeval u) hid
    simp only [map_mul, aeval_C, map_pow, map_sub, map_one, aeval_X, eq_ratCast] at h
    have hs : 0 < aeval u S ^ 2 := by
      have := square_aeval_ne hd hS u
      positivity
    have h1 : 0 < (1 - u) ^ β := pow_pos (sub_pos.mpr hu.2) _
    have := mul_pos (mul_pos h1 hs) hR
    rw [← h] at this
    exact pos_of_mul_pos_right this hK'.le
  · have h := congrArg (aeval (1 : ℝ)) hid
    simp only [map_mul, aeval_C, map_pow, map_sub, map_one, aeval_X, sub_self,
      zero_pow (by omega : β ≠ 0), zero_mul, eq_ratCast] at h
    exact (mul_eq_zero.mp h).resolve_left hK'.ne'

end Weighted

open Weighted

/-- Weighted-square certificate data; `Valid` specifies the replayed checks. -/
structure WeightedCertificate where
  scale : ℚ
  alpha : ℕ
  beta : ℕ
  square : ℚ[X]
  offset : ℚ
  first : List (ℚ × ℚ[X])
  second : List (ℚ × ℚ[X])

/-- The core degree `n = d - α - β - 2 deg S`; `Valid` rejects a negative value. -/
def WeightedCertificate.coreDegree (c : WeightedCertificate) (p : ℚ[X]) : ℕ :=
  p.natDegree - c.alpha - c.beta - 2 * c.square.natDegree

/-- The core `R` at the core degree. -/
def WeightedCertificate.core (c : WeightedCertificate) (p : ℚ[X]) : ℚ[X] :=
  Weighted.core (c.coreDegree p) c.offset c.first c.second

/-- What a replay must establish for the polynomial `p`. -/
structure WeightedCertificate.Valid (c : WeightedCertificate) (p : ℚ[X]) : Prop where
  scale_pos : 0 < c.scale
  square_ne : c.square ≠ 0
  offset_nonneg : 0 ≤ c.offset
  first_nonneg : Weights c.first
  second_nonneg : Weights c.second
  budget : c.alpha + c.beta + 2 * c.square.natDegree ≤ p.natDegree
  caps : Caps (c.coreDegree p) c.first c.second
  identity : C c.scale * p = X ^ c.alpha * (1 - X) ^ c.beta * c.square ^ 2 * c.core p

/-- Extra scalar guards for the claim `Positive`. -/
def WeightedCertificate.PositiveShape (c : WeightedCertificate) : Prop :=
  0 < c.offset ∧ c.alpha = 0 ∧ c.beta = 0 ∧ c.square.natDegree = 0

/-- Extra scalar guards for the claim `FirstContact`. -/
def WeightedCertificate.FirstContactShape (c : WeightedCertificate) : Prop :=
  0 < c.offset ∧ c.alpha = 0 ∧ 1 ≤ c.beta ∧ c.square.natDegree = 0

/-- Soundness of `Nonnegative`. -/
theorem WeightedCertificate.Valid.nonneg {c : WeightedCertificate} {p : ℚ[X]} (hc : c.Valid p) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aeval u p :=
  nonneg_of_identity hc.scale_pos hc.offset_nonneg hc.first_nonneg hc.second_nonneg hc.identity

/-- Soundness of `Positive`. -/
theorem WeightedCertificate.Valid.pos {c : WeightedCertificate} {p : ℚ[X]} (hc : c.Valid p)
    (hs : c.PositiveShape) : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p := by
  obtain ⟨hE, ha, hb, hd⟩ := hs
  have hid := hc.identity
  rw [ha, hb, pow_zero, pow_zero, one_mul, one_mul] at hid
  exact pos_of_identity hc.scale_pos hE hc.first_nonneg hc.second_nonneg hd hc.square_ne hid

/-- Soundness of `FirstContact`: positive on `[0, 1)` and zero at `1`. -/
theorem WeightedCertificate.Valid.firstContact {c : WeightedCertificate} {p : ℚ[X]}
    (hc : c.Valid p) (hs : c.FirstContactShape) :
    (∀ u ∈ Set.Ico (0 : ℝ) 1, 0 < aeval u p) ∧ aeval (1 : ℝ) p = 0 := by
  obtain ⟨hE, ha, hb, hd⟩ := hs
  have hid := hc.identity
  rw [ha, pow_zero, one_mul] at hid
  exact firstContact_of_identity hc.scale_pos hE hc.first_nonneg hc.second_nonneg hb hd
    hc.square_ne hid

/-- The zero polynomial has only offset `0`, hence no `Positive` or `FirstContact`
certificate. -/
theorem WeightedCertificate.Valid.offset_of_zero {c : WeightedCertificate} (hc : c.Valid 0) :
    c.offset = 0 := by
  have hR : c.core 0 = 0 := by
    have h := hc.identity
    rw [mul_zero] at h
    have hne : (X : ℚ[X]) ^ c.alpha * (1 - X) ^ c.beta * c.square ^ 2 ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ ?_))
        (pow_ne_zero _ hc.square_ne)
      intro h1
      have := congrArg (eval 0) h1
      simp at this
    exact (mul_eq_zero.mp h.symm).resolve_left hne
  have h := offset_le_core (n := c.coreDegree 0) (E := c.offset) hc.first_nonneg
    hc.second_nonneg (u := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [← WeightedCertificate.core, hR, map_zero] at h
  exact le_antisymm (by exact_mod_cast h) hc.offset_nonneg

/-- The integer-scaled form: every scalar and coefficient an integer. -/
structure IntWeightedCertificate where
  scale : ℤ
  alpha : ℕ
  beta : ℕ
  square : ℤ[X]
  offset : ℤ
  first : List (ℤ × ℤ[X])
  second : List (ℤ × ℤ[X])

/-- The core degree of the integer form. -/
def IntWeightedCertificate.coreDegree (c : IntWeightedCertificate) (p : ℤ[X]) : ℕ :=
  p.natDegree - c.alpha - c.beta - 2 * c.square.natDegree

/-- The integer replay: integer signs, degree caps and one identity in `ℤ[X]`. -/
structure IntWeightedCertificate.Valid (c : IntWeightedCertificate) (p : ℤ[X]) : Prop where
  scale_pos : 0 < c.scale
  square_ne : c.square ≠ 0
  offset_nonneg : 0 ≤ c.offset
  first_nonneg : Weights c.first
  second_nonneg : Weights c.second
  budget : c.alpha + c.beta + 2 * c.square.natDegree ≤ p.natDegree
  caps : Caps (c.coreDegree p) c.first c.second
  identity : C c.scale * p =
    X ^ c.alpha * (1 - X) ^ c.beta * c.square ^ 2 *
      Weighted.core (c.coreDegree p) c.offset c.first c.second

/-- The rational certificate read off the integer data. -/
def IntWeightedCertificate.toRat (c : IntWeightedCertificate) : WeightedCertificate where
  scale := c.scale
  alpha := c.alpha
  beta := c.beta
  square := c.square.map (Int.castRingHom ℚ)
  offset := c.offset
  first := mapList (Int.castRingHom ℚ) c.first
  second := mapList (Int.castRingHom ℚ) c.second

theorem Weighted.weights_mapInt {l : List (ℤ × ℤ[X])} (h : Weights l) :
    Weights (mapList (Int.castRingHom ℚ) l) := by
  intro e he
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  simpa using h e' he'

/-- An integer replay certifies the rational image of `p`. -/
theorem IntWeightedCertificate.Valid.toRat {c : IntWeightedCertificate} {p : ℤ[X]}
    (hc : c.Valid p) : c.toRat.Valid (p.map (Int.castRingHom ℚ)) := by
  have hinj : Function.Injective (Int.castRingHom ℚ) := (Int.castRingHom ℚ).injective_int
  have hdp : (p.map (Int.castRingHom ℚ)).natDegree = p.natDegree :=
    natDegree_map_eq_of_injective hinj p
  have hds : (c.square.map (Int.castRingHom ℚ)).natDegree = c.square.natDegree :=
    natDegree_map_eq_of_injective hinj c.square
  have hn : c.toRat.coreDegree (p.map (Int.castRingHom ℚ)) = c.coreDegree p := by
    simp only [WeightedCertificate.coreDegree, IntWeightedCertificate.coreDegree,
      IntWeightedCertificate.toRat, hdp, hds]
  refine ⟨by simpa [IntWeightedCertificate.toRat] using hc.scale_pos, ?_, ?_,
    weights_mapInt hc.first_nonneg, weights_mapInt hc.second_nonneg, ?_, ?_, ?_⟩
  · simpa [IntWeightedCertificate.toRat] using
      (Polynomial.map_ne_zero_iff hinj).mpr hc.square_ne
  · simpa [IntWeightedCertificate.toRat] using hc.offset_nonneg
  · simpa [IntWeightedCertificate.toRat, hdp, hds] using hc.budget
  · rw [hn]
    exact caps_map _ hc.caps
  · show C c.toRat.scale * _ = X ^ c.toRat.alpha * (1 - X) ^ c.toRat.beta * c.toRat.square ^ 2 *
      Weighted.core (c.toRat.coreDegree _) c.toRat.offset c.toRat.first c.toRat.second
    rw [hn]
    have h := congrArg (Polynomial.map (Int.castRingHom ℚ)) hc.identity
    simp only [Polynomial.map_mul, Polynomial.map_pow, map_C, Polynomial.map_sub,
      Polynomial.map_one, map_X, core_map] at h
    simpa [IntWeightedCertificate.toRat] using h

theorem Weighted.aeval_mapInt (p : ℤ[X]) (u : ℝ) :
    aeval u (p.map (Int.castRingHom ℚ)) = aeval u p := by
  rw [aeval_def, aeval_def, eval₂_map]
  congr 1

/-- Integer-scaled soundness of `Nonnegative`. -/
theorem IntWeightedCertificate.Valid.nonneg {c : IntWeightedCertificate} {p : ℤ[X]}
    (hc : c.Valid p) : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aeval u p := by
  intro u hu
  rw [← aeval_mapInt]
  exact hc.toRat.nonneg u hu

/-- Integer-scaled soundness of `Positive`. -/
theorem IntWeightedCertificate.Valid.pos {c : IntWeightedCertificate} {p : ℤ[X]}
    (hc : c.Valid p)
    (hs : 0 < c.offset ∧ c.alpha = 0 ∧ c.beta = 0 ∧ c.square.natDegree = 0) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p := by
  intro u hu
  rw [← aeval_mapInt]
  refine hc.toRat.pos ⟨by simpa [IntWeightedCertificate.toRat] using hs.1, hs.2.1, hs.2.2.1, ?_⟩
    u hu
  simpa [IntWeightedCertificate.toRat,
    natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int] using hs.2.2.2

/-- Integer-scaled soundness of `FirstContact`. -/
theorem IntWeightedCertificate.Valid.firstContact {c : IntWeightedCertificate} {p : ℤ[X]}
    (hc : c.Valid p)
    (hs : 0 < c.offset ∧ c.alpha = 0 ∧ 1 ≤ c.beta ∧ c.square.natDegree = 0) :
    (∀ u ∈ Set.Ico (0 : ℝ) 1, 0 < aeval u p) ∧ aeval (1 : ℝ) p = 0 := by
  have h := hc.toRat.firstContact ⟨by simpa [IntWeightedCertificate.toRat] using hs.1, hs.2.1,
    hs.2.2.1, by simpa [IntWeightedCertificate.toRat,
      natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int] using hs.2.2.2⟩
  simpa only [aeval_mapInt] using h

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.WeightedCertificate.Valid.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.WeightedCertificate.Valid.nonneg

/-- info: 'Navier.Semantics.UnitSign.WeightedCertificate.Valid.pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.WeightedCertificate.Valid.pos

/-- info: 'Navier.Semantics.UnitSign.WeightedCertificate.Valid.firstContact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.WeightedCertificate.Valid.firstContact

/-- info: 'Navier.Semantics.UnitSign.Weighted.nonneg_of_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Weighted.nonneg_of_identity

/-- info: 'Navier.Semantics.UnitSign.WeightedCertificate.Valid.offset_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.WeightedCertificate.Valid.offset_of_zero

/-- info: 'Navier.Semantics.UnitSign.IntWeightedCertificate.Valid.toRat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.IntWeightedCertificate.Valid.toRat
