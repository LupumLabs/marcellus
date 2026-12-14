import Navier.Semantics.UnitSign.Decision.Search.Stage
import Navier.Semantics.UnitSign.Decision.Ledger
import Navier.Semantics.UnitSign.Depth
import Navier.Semantics.UnitSign.DepthLower

/-! T5 and T6: what the accept side needs from a decomposition, and why no bound on the stage
depends on the degree alone.

T5. In every valid certificate of `p ≠ 0` the square carries exactly half the multiplicity of
each interior zero (the cofactor is positive there, the endpoint factors do not vanish). The
radical, which one gcd computes, has multiplicity one, so it cannot serve as the square of
`(2X - 1)^4`. Exterior roots keep any multiplicity in the cofactor and endpoint powers go to
`X^α (1 - X)^β`, so the full squarefree decomposition is sufficient, not necessary.

T6. Accept side: `4^k (3X - 1)^2 + 1` (degree `2`, `Positive`), `(1 - X)` times it
(`FirstContact`), the dip `X^3 + (A X - 1)^2` (`Nonnegative`, every valid native certificate,
landed). Refute side: the square of `s_q = (qX - 2)^2 - 2` (`Positive`, every refuting bracket
has an end of denominator `> q / 4`, landed), `s_q` itself (`Nonnegative`: positive at every
rational of denominator `≤ q / 4`), and `(1 - X) s_q^2` (`FirstContact`, reduced to
`Positive`). -/

namespace Navier.Semantics.UnitSign.Decision.Search

open Polynomial UniqueFactorizationMonoid DepthLower

set_option autoImplicit false

noncomputable section

/-! ### T5 -/

theorem rootMultiplicity_mul4 {A B S H : ℝ[X]} (hne : A * B * S ^ 2 * H ≠ 0) (z : ℝ) :
    (A * B * S ^ 2 * H).rootMultiplicity z =
      A.rootMultiplicity z + B.rootMultiplicity z + 2 * S.rootMultiplicity z +
        H.rootMultiplicity z := by
  have h3 : A * B * S ^ 2 ≠ 0 := left_ne_zero_of_mul hne
  have h2 : A * B ≠ 0 := left_ne_zero_of_mul h3
  have hS : S * S ≠ 0 := by rw [← sq]; exact right_ne_zero_of_mul h3
  rw [rootMultiplicity_mul hne, rootMultiplicity_mul h3, rootMultiplicity_mul h2, sq,
    rootMultiplicity_mul hS]
  ring

/-- T5: every valid certificate of `p ≠ 0` puts half the multiplicity of each interior zero
into its square. -/
theorem square_rootMultiplicity {p : ℚ[X]} (hp : p ≠ 0) {c : Certificate} (hc : c.Valid p)
    {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    (p.map (algebraMap ℚ ℝ)).rootMultiplicity z =
      2 * (c.square.map (algebraMap ℚ ℝ)).rootMultiplicity z := by
  have hk : c.scale ≠ 0 := hc.scale_pos.ne'
  have hm := congrArg (fun q : ℚ[X] => (q.map (algebraMap ℚ ℝ)).rootMultiplicity z) hc.factor
  rw [rootMultiplicity_C_mul' hk] at hm
  have hne : (X ^ c.alpha * (1 - X) ^ c.beta * c.square ^ 2 * c.cofactor).map
      (algebraMap ℚ ℝ) ≠ 0 := by
    rw [← hc.factor]
    exact map_ne_zero' (mul_ne_zero (C_ne_zero.mpr hk) hp) _
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X,
    Polynomial.map_one] at hm hne
  rw [hm, rootMultiplicity_mul4 hne]
  have h1 : (X ^ c.alpha : ℝ[X]).rootMultiplicity z = 0 :=
    rootMultiplicity_eq_zero (by simp [hz.1.ne'])
  have h2 : ((1 - X) ^ c.beta : ℝ[X]).rootMultiplicity z = 0 :=
    rootMultiplicity_eq_zero (by simp [sub_ne_zero.mpr hz.2.ne'])
  have h3 : (c.cofactor.map (algebraMap ℚ ℝ)).rootMultiplicity z = 0 := by
    refine rootMultiplicity_eq_zero fun h => ?_
    have := hc.cofactor_pos z ⟨hz.1.le, hz.2.le⟩
    rw [aeval_eq_map, h.eq_zero] at this
    exact lt_irrefl 0 this
  rw [h1, h2, h3]
  ring

theorem two_X_sub_one : (2 * X - 1 : ℚ[X]) = C 2 * (X - C (1 / 2)) := by
  rw [mul_sub, ← C_mul]
  norm_num
  rfl

/-- T5, instance: `(2X - 1)^4` is nonnegative; every valid certificate has multiplicity `2` at
`1/2` in its square, so the square is never associated to the radical. -/
theorem fourth_power_square :
    (∃ c : Certificate, c.Valid ((2 * X - 1) ^ 4)) ∧
      ∀ c : Certificate, c.Valid ((2 * X - 1) ^ 4) →
        (c.square.map (algebraMap ℚ ℝ)).rootMultiplicity (1 / 2) = 2 ∧
          ¬ Associated c.square (radical ((2 * X - 1 : ℚ[X]) ^ 4)) := by
  set p : ℚ[X] := (2 * X - 1) ^ 4
  have hp : p = C 16 * (X - C (1 / 2)) ^ 4 := by
    simp only [p, two_X_sub_one, mul_pow, ← C_pow]
    norm_num
  have hp0 : p ≠ 0 := by
    rw [hp]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (X_sub_C_ne_zero _))
  have hz : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hhalf : algebraMap ℚ ℝ (1 / 2) = 1 / 2 := by norm_num
  have hpm : (p.map (algebraMap ℚ ℝ)).rootMultiplicity (1 / 2) = 4 := by
    rw [hp, rootMultiplicity_C_mul' (by norm_num), Polynomial.map_pow, Polynomial.map_sub, map_X,
      map_C, hhalf, rootMultiplicity_X_sub_C_pow]
  refine ⟨(nonnegative_iff p).mpr fun u _ => ?_, fun c hc => ?_⟩
  · simp only [p, map_pow, map_sub, map_mul, map_ofNat, aeval_X, map_one]
    positivity
  have hs := square_rootMultiplicity hp0 hc hz
  rw [hpm] at hs
  have hs2 : (c.square.map (algebraMap ℚ ℝ)).rootMultiplicity (1 / 2) = 2 := by omega
  refine ⟨hs2, fun hassoc => ?_⟩
  obtain ⟨u, hu, hru⟩ := eq_C_mul_of_associated hassoc
  have hr := radical_rootMultiplicity hp0 (algebraMap ℚ ℝ) (1 / 2)
  have hroot : (p.map (algebraMap ℚ ℝ)).IsRoot (1 / 2) := by
    rw [← rootMultiplicity_pos (map_ne_zero' hp0 _), hpm]
    norm_num
  rw [if_pos hroot, hru, rootMultiplicity_C_mul' hu, hs2] at hr
  exact absurd hr (by norm_num)

/-- T5, the full decomposition is not necessary: `(X + 2)^2` has a valid certificate whose
square is `1` and whose cofactor `(X + 2)^2` is not squarefree; an exterior root keeps any
multiplicity. -/
theorem exterior_square_certificate :
    ∃ c : Certificate, c.Valid ((X + 2) ^ 2) ∧ c.square = 1 ∧ ¬ Squarefree c.cofactor := by
  obtain ⟨D, hD⟩ := Certificate.ofFactor_valid (p := (X + 2) ^ 2) (α := 0) (β := 0) (s := 1)
    (h := (X + 2) ^ 2) (by ring) (fun u hu => by
      simp only [map_pow, map_add, aeval_X, map_ofNat]
      have := hu.1
      positivity)
  refine ⟨_, hD, rfl, fun hsq => ?_⟩
  have hu := hsq (X + 2) (by simp [Certificate.ofFactor, sq])
  have h0 := natDegree_eq_zero_of_isUnit hu
  have h1 : (X + 2 : ℚ[X]).natDegree = 1 := by compute_degree!
  omega

/-! ### T6, accept side -/

/-- `4^k (3X - 1)^2 + 1` over `ℚ`, the rational form of `thirdFamily`. -/
def third (k : ℕ) : ℚ[X] := C ((4 : ℚ) ^ k) * (3 * X - 1) ^ 2 + 1

theorem third_map (k : ℕ) :
    (third k).map (algebraMap ℚ ℝ) = C ((4 : ℝ) ^ k) * (3 * X - 1) ^ 2 + 1 := by
  simp [third]

theorem third_natDegree (k : ℕ) : (third k).natDegree = 2 := by
  have e : third k = C ((4 : ℚ) ^ k * 9) * X ^ 2 + C ((4 : ℚ) ^ k * -6) * X +
      C ((4 : ℚ) ^ k + 1) := by
    simp only [third, map_mul, map_add, map_neg, map_pow, map_ofNat, map_one]
    ring
  rw [e, natDegree_quadratic (by positivity)]

theorem third_pos (k : ℕ) (u : ℝ) : 0 < aeval u (third k) := by
  simp only [third, map_add, map_mul, map_pow, map_sub, map_ofNat, aeval_X, map_one]
  positivity

theorem third_eval_one (k : ℕ) : (third k).eval 1 ≠ 0 := by
  simp only [third, eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_ofNat, eval_X, eval_one]
  positivity

theorem accepts_third {k N : ℕ} (h : Accepts N (third k)) : k + 1 ≤ N := by
  have h' : ∀ l ∈ uniform N, LeafPositive 2 (C ((4 : ℝ) ^ k) * (3 * X - 1) ^ 2 + 1) l := by
    intro l hl
    have := h l hl
    rwa [third_natDegree, third_map] at this
  exact (thirdFamily_uniform k N h').1

/-- T6, `Positive`, accept side: degree `2`, least accept depth at least `k + 1`. -/
theorem positive_accept_unbounded (k : ℕ) :
    (third k).natDegree = 2 ∧ Claim.positive.Holds (third k) ∧
      ∀ N, Accept N .positive (third k) → k + 1 ≤ N :=
  ⟨third_natDegree k, fun u _ => third_pos k u, fun _ h => accepts_third h⟩

theorem contact_third (k : ℕ) : contactCofactor ((1 - X) * third k) = third k :=
  contactCofactor_eq (b := 1) (by ring) (third_eval_one k)

/-- T6, `FirstContact`, accept side: degree `3`, least accept depth at least `k + 1`. -/
theorem firstContact_accept_unbounded (k : ℕ) :
    ((1 - X) * third k).natDegree ≤ 3 ∧ Claim.firstContact.Holds ((1 - X) * third k) ∧
      ∀ N, Accept N .firstContact ((1 - X) * third k) → k + 1 ≤ N := by
  refine ⟨?_, ?_, fun N h => ?_⟩
  · have := natDegree_mul_le (p := (1 - X : ℚ[X])) (q := third k)
    rw [third_natDegree] at this
    have h1 : (1 - X : ℚ[X]).natDegree ≤ 1 := by compute_degree
    omega
  · rw [firstContact_iff_cofactor, contact_third]
    exact ⟨by simp, fun u _ => third_pos k u⟩
  · have := h.2
    rw [contact_third] at this
    exact accepts_third this

/-- T6, `Nonnegative`, accept side: the dip of degree `3` with `A = 4^(D + 1) + 1` has no
accepting stage at depth `≤ D`. -/
theorem nonnegative_accept_unbounded (D : ℕ) :
    (dipQ 3 (4 ^ (D + 1) + 1)).natDegree = 3 ∧
      Claim.nonnegative.Holds (dipQ 3 (4 ^ (D + 1) + 1)) ∧
      ∀ N, Accept N .nonnegative (dipQ 3 (4 ^ (D + 1) + 1)) → D < N := by
  set A := 4 ^ (D + 1) + 1
  refine ⟨dipQ_natDegree le_rfl A, fun u hu => ?_, fun N h => ?_⟩
  · rw [aeval_eq_map, dipQ_map]
    exact (dipR_pos 3 A hu.1).le
  obtain ⟨cert, hv, -, hleaves, hdeg, -, -⟩ := h.certificate
  have hA : 3 ≤ A := by
    have : 1 ≤ 4 ^ (D + 1) := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hodd : Odd A := ⟨2 * 4 ^ D, by
    show 4 ^ (D + 1) + 1 = 2 * (2 * 4 ^ D) + 1
    rw [pow_succ]
    ring⟩
  obtain ⟨-, l, hl, -, hbound, -⟩ := dip_certificate_native le_rfl hA hodd hv hdeg
  rw [hleaves] at hl
  have hdepth := (mem_uniform.mp hl).1
  rw [hdepth] at hbound
  by_contra hND
  push Not at hND
  set x := 4 ^ D
  have hx : 1 ≤ x := Nat.one_le_pow _ _ (by norm_num)
  have h4 : 4 ^ N ≤ x := Nat.pow_le_pow_right (by norm_num) hND
  have hxx : x ≤ x ^ 3 := le_self_pow hx (by norm_num)
  have hA3 : (4 * x) ^ 3 ≤ A ^ 3 :=
    Nat.pow_le_pow_left (by rw [show 4 * x = 4 ^ (D + 1) by rw [pow_succ]; ring]; omega) 3
  have hle : 64 * x ^ 3 ≤ 27 * x := by
    calc 64 * x ^ 3 = (4 * x) ^ 3 := by ring
      _ ≤ A ^ 3 := hA3
      _ ≤ 3 * 3 ^ 2 * 4 ^ N := hbound
      _ ≤ 27 * x := by omega
  linarith

/-! ### T6, refute side -/

/-- Dyadic points of denominator `2 ^ N` have reduced denominator at most `2 ^ N`. -/
theorem dyadic_den_le (N n : ℕ) : ((n : ℚ) / 2 ^ N).den ≤ 2 ^ N := by
  have e : (n : ℚ) / 2 ^ N = Rat.divInt n ((2 ^ N : ℕ) : ℤ) := by
    rw [Rat.divInt_eq_div]
    push_cast
    rfl
  rw [e]
  have h := Rat.den_dvd n ((2 ^ N : ℕ) : ℤ)
  have hpos : (0 : ℤ) < ((2 ^ N : ℕ) : ℤ) := by positivity
  exact_mod_cast Int.le_of_dvd hpos h

theorem cluster_den {q N n : ℕ} (hq : 4 * 2 ^ N ≤ q) : 4 * ((n : ℚ) / 2 ^ N).den ≤ q :=
  (Nat.mul_le_mul_left 4 (dyadic_den_le N n)).trans hq

/-- T6, `Positive`, refute side: for `q = 4 * 2^D` the square of `(qX - 2)^2 - 2` (degree `4`)
fails `Positive` with no refuting evidence at denominator `2^N ≤ 2^D`. -/
theorem positive_refute_unbounded (D : ℕ) :
    ¬ Claim.positive.Holds (Decision.cluster (4 * 2 ^ D) ^ 2) ∧
      ∀ N, Refute N .positive (Decision.cluster (4 * 2 ^ D) ^ 2) → D < N := by
  set q := 4 * 2 ^ D
  have hq : 1 ≤ q := by
    have : 0 < 2 ^ D := by positivity
    omega
  obtain ⟨hfail, hpos, -⟩ := positive_bracket_denominator q hq
  refine ⟨hfail, fun N ⟨w, hw⟩ => ?_⟩
  by_contra hND
  push Not at hND
  have hqN : 4 * 2 ^ N ≤ q := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by norm_num) hND)
  cases w with
  | point n =>
    obtain ⟨-, hv⟩ := hw
    have := hpos ((n : ℚ) / 2 ^ N)
    simp only [Decision.cluster] at hv
    exact (not_lt.mpr hv) this
  | bracket a b =>
    obtain ⟨hab, -, hs⟩ := hw
    have hfg := (radical_mul_quotient (Decision.cluster q ^ 2)).symm
    rcases Decision.cluster_bracket_denominator hq (dyadic_nonneg N a) (dyadic_lt.mpr hab) hfg hs
      with h | h
    · exact absurd h (not_lt.mpr (cluster_den hqN))
    · exact absurd h (not_lt.mpr (cluster_den hqN))

/-- T6, `Nonnegative`, refute side: for `q = 4 * 2^D`, `(qX - 2)^2 - 2` (degree `2`) is negative
at `1/q` with no refuting dyadic point at denominator `2^N ≤ 2^D`. -/
theorem nonnegative_refute_unbounded (D : ℕ) :
    ¬ Claim.nonnegative.Holds (Decision.cluster (4 * 2 ^ D)) ∧
      ∀ N, Refute N .nonnegative (Decision.cluster (4 * 2 ^ D)) → D < N := by
  set q := 4 * 2 ^ D
  have hq0 : (0 : ℝ) < q := by positivity
  refine ⟨fun h => ?_, fun N ⟨w, hw⟩ => ?_⟩
  · have hu : (1 / q : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hq0]
      have : 0 < 2 ^ D := by positivity
      exact_mod_cast (show 1 ≤ q by omega)
    have := h _ hu
    simp only [Decision.cluster, map_sub, map_pow, map_mul, aeval_C, aeval_X, map_ofNat,
      eq_ratCast, Rat.cast_natCast] at this
    rw [mul_one_div_cancel hq0.ne'] at this
    norm_num at this
  by_contra hND
  push Not at hND
  have hqN : 4 * 2 ^ N ≤ q := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by norm_num) hND)
  cases w with
  | point n =>
    obtain ⟨-, hv⟩ := hw
    exact (not_lt.mpr (Decision.cluster_pos_of_den (dyadic_nonneg N n) (cluster_den hqN)).le) hv
  | bracket => exact hw

/-- `FirstContact` refute evidence for `(1 - X) Q`, `Q 1 ≠ 0`, is `Positive` refute evidence for
`Q` at the same denominator: the radical of `(1 - X) Q` is a unit times `(1 - X)` times the
radical of `Q`, and it vanishes at `1`. -/
theorem refute_positive_of_contact {Q : ℚ[X]} (hQ : Q.eval 1 ≠ 0) {N : ℕ}
    (h : Refute N .firstContact ((1 - X) * Q)) : Refute N .positive Q := by
  obtain ⟨w, hw⟩ := h
  cases w with
  | point n =>
    obtain ⟨hn, ⟨hlt, hv⟩ | ⟨heq, hv⟩⟩ := hw
    · refine ⟨.point n, hn, ?_⟩
      rw [eval_mul] at hv
      have h1 : 0 < (1 - X : ℚ[X]).eval ((n : ℚ) / 2 ^ N) := by
        simp only [eval_sub, eval_one, eval_X, sub_pos]
        exact dyadic_lt_one.mpr hlt
      exact nonpos_of_mul_nonpos_right hv h1
    · exfalso
      apply hv
      have h1 : (n : ℚ) / 2 ^ N = 1 := by
        rw [heq]
        push_cast
        exact div_self (by positivity)
      rw [h1]
      simp
  | bracket a b =>
    obtain ⟨hab, hb, hs⟩ := hw
    have hprime : Prime (1 - X : ℚ[X]) :=
      (Polynomial.irreducible_of_degree_eq_one (by compute_degree!)).prime
    have hcop : IsRelPrime (1 - X : ℚ[X]) Q := by
      have := (DepthLower.coprime_linear (a := -1) (r := 1) (by norm_num) hQ).symm
      rw [show C (-1 : ℚ) * (X - C 1) = 1 - X by rw [map_neg, map_one, neg_one_mul, neg_sub]]
        at this
      exact this.isRelPrime
    obtain ⟨u, hu, hru⟩ := eq_C_mul_of_associated (normalize_associated (1 - X : ℚ[X])).symm
    have hrad : radical ((1 - X) * Q) = C u * (1 - X) * radical Q := by
      rw [radical_mul hcop, radical_of_prime hprime, hru]
    rw [hrad] at hs
    have hbN : b < 2 ^ N := by
      rcases lt_or_eq_of_le hb with h | h
      · exact h
      · exfalso
        subst h
        have : ((2 ^ N : ℕ) : ℚ) / 2 ^ N = 1 := by push_cast; exact div_self (by positivity)
        rw [this] at hs
        simp at hs
    refine ⟨.bracket a b, hab, hb, ?_⟩
    simp only [eval_mul, eval_C, eval_sub, eval_one, eval_X] at hs
    have ha1 : 0 < 1 - (a : ℚ) / 2 ^ N := sub_pos.mpr (dyadic_lt_one.mpr (hab.trans hbN))
    have hb1 : 0 < 1 - (b : ℚ) / 2 ^ N := sub_pos.mpr (dyadic_lt_one.mpr hbN)
    have hc : 0 < u * (1 - (a : ℚ) / 2 ^ N) * (u * (1 - (b : ℚ) / 2 ^ N)) := by
      have : 0 < u * u := mul_self_pos.mpr hu
      have e : u * (1 - (a : ℚ) / 2 ^ N) * (u * (1 - (b : ℚ) / 2 ^ N)) =
          (u * u) * ((1 - (a : ℚ) / 2 ^ N) * (1 - (b : ℚ) / 2 ^ N)) := by ring
      rw [e]
      positivity
    have e : u * (1 - (a : ℚ) / 2 ^ N) * (radical Q).eval ((a : ℚ) / 2 ^ N) *
        (u * (1 - (b : ℚ) / 2 ^ N) * (radical Q).eval ((b : ℚ) / 2 ^ N)) =
        (u * (1 - (a : ℚ) / 2 ^ N) * (u * (1 - (b : ℚ) / 2 ^ N))) *
          ((radical Q).eval ((a : ℚ) / 2 ^ N) * (radical Q).eval ((b : ℚ) / 2 ^ N)) := by ring
    rw [e] at hs
    exact (pos_mul_iff hc).1.mp hs

/-- T6, `FirstContact`, refute side: `(1 - X)` times the square of `(qX - 2)^2 - 2`, degree `5`,
`q = 4 * 2^D`, fails `FirstContact` with no refuting evidence at denominator `2^N ≤ 2^D`. -/
theorem firstContact_refute_unbounded (D : ℕ) :
    ¬ Claim.firstContact.Holds ((1 - X) * Decision.cluster (4 * 2 ^ D) ^ 2) ∧
      ∀ N, Refute N .firstContact ((1 - X) * Decision.cluster (4 * 2 ^ D) ^ 2) → D < N := by
  set q := 4 * 2 ^ D
  have hQ : (Decision.cluster q ^ 2).eval 1 ≠ 0 := by
    rw [eval_pow]
    exact pow_ne_zero _ (Decision.cluster_ne q 1)
  obtain ⟨hfail, hrefute⟩ := positive_refute_unbounded D
  refine ⟨fun h => hfail ?_, fun N hN => hrefute N (refute_positive_of_contact hQ hN)⟩
  have h' := (firstContact_iff_cofactor _).mp h
  rw [contactCofactor_eq (b := 1) (by ring) hQ] at h'
  exact h'.2

end

end Navier.Semantics.UnitSign.Decision.Search

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.square_rootMultiplicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.square_rootMultiplicity

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.fourth_power_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.fourth_power_square

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.nonnegative_accept_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.nonnegative_accept_unbounded

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.firstContact_refute_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.firstContact_refute_unbounded

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.exterior_square_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.exterior_square_certificate
