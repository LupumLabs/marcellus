import Max.Arithmetic.DyadicJetFrontier

/-!
# Two marked inputs suffice for every quadratic input

Write U = X - 8. First clear the value at eight. After dividing the
remainder by U, its class in the marked quotient is killed by U.
A single scalar reading separates those classes.
-/

namespace Max.Arithmetic.DyadicJetFrontier

open Polynomial DyadicJetIntegral DyadicJetMarked

set_option autoImplicit false

noncomputable section

variable {n V : ℕ}

private theorem minimum (P : R[X] → Prop) (h₀ : P 0) (L : R[X] → R) :
    ∃ f, P f ∧ ∀ g, P g → L f ∣ L g := by
  classical
  by_cases h : ∃ i : ℕ, ∃ f, P f ∧ (L f : ℚ) ≠ 0 ∧ padicValRat 2 (L f : ℚ) = i
  · obtain ⟨f,hf,nf,vf⟩ := Nat.find_spec h
    refine ⟨f,hf,fun g hg => ?_⟩
    by_cases ng : (L g : ℚ) = 0
    · rw [show L g = 0 from Subtype.ext ng]
      exact dvd_zero _
    have ge : 0 ≤ padicValRat 2 (L g : ℚ) := (L g).property
    have le := Nat.find_min' h ⟨g,hg,ng,(Int.toNat_of_nonneg ge).symm⟩
    have mem : (L g : ℚ) / (L f : ℚ) ∈ localRing := by
      change 0 ≤ padicValRat 2 ((L g : ℚ) / (L f : ℚ))
      rw [padicValRat.div ng nf, vf]
      omega
    exact ⟨⟨_,mem⟩, Subtype.ext (mul_div_cancel₀ _ nf).symm⟩
  refine ⟨0,h₀,fun g hg => ?_⟩
  have eq : L g = 0 := by
    by_contra ne
    exact h ⟨_,g,hg,fun e => ne (Subtype.ext e),(Int.toNat_of_nonneg (L g).property).symm⟩
  rw [eq]
  exact dvd_zero _

/-- One step of reduction. The remainder stays in the same kernel. -/
def Pair (n V : ℕ) (u v : R[X]) : Prop :=
  u ∈ kernel n V ∧ v ∈ kernel n V ∧ ∀ f ∈ kernel n V,
    ∃ (a b : R) (g : R[X]), g ∈ kernel n V ∧
      f = C a*u + C b*v + (X-8)*g

private theorem split (f : R[X]) : X - 8 ∣ f - C (f.eval 8) := by
  rw [← map_ofNat C 8, dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, sub_self]

variable {s : ℕ} {L : R[X] →ₗ[R] R}

/-- Divisibility of L(r) suffices on classes killed by X - 8. -/
private theorem at_middle
    (hL : ∀ f, f ∈ kernel n V ↔ ∀ t, (2 : R)^s ∣ L (f*t))
    {r : R[X]} (hr : (X-8)*r ∈ kernel n V) (t : R[X]) :
    (2 : R)^s ∣ L (r*t) ↔ (2 : R)^s ∣ t.eval 8 * L r := by
  obtain ⟨q,hq⟩ := split t
  have ht : r*t = (X-8)*r*q + C (t.eval 8)*r := by
    linear_combination r*hq
  rw [ht, map_add, C_mul', map_smul, smul_eq_mul]
  exact dvd_iff_dvd_of_dvd_sub (by rw [add_sub_cancel_right]; exact (hL _).mp hr q)

/-- Scalar certificate for the two test inputs u and (X - 8)r. -/
def Certificate (n V s : ℕ) (L : R[X] →ₗ[R] R) (u r : R[X]) (d : R) : Prop :=
  u ∈ kernel n V ∧ (X-8)*r ∈ kernel n V ∧
    u.eval 8 * d = 2^s ∧ (2 : R)^s ∣ L r - d

theorem certificate_exists (hn : 2 ≤ n)
    (hL : ∀ f, f ∈ kernel n V ↔ ∀ t, (2 : R)^s ∣ L (f*t)) :
    ∃ u r d, Certificate n V s L u r d := by
  haveI : Finite (R[X] ⧸ kernel n V) :=
    Nat.finite_of_card_ne_zero (by rw [cardinality hn]; positivity)
  obtain ⟨u,hu,du⟩ := minimum (fun f => f ∈ kernel n V)
    (kernel n V).zero_mem (fun f => f.eval 8)
  have base : C ((2 : R)^s) ∈ kernel n V := by
    rw [hL]
    intro t
    rw [C_mul',map_smul,smul_eq_mul]
    exact dvd_mul_right _ _
  have dvd : u.eval 8 ∣ (2 : R)^s := by simpa using du _ base
  obtain ⟨d,hd⟩ := dvd
  let B := d • (aeval (R := R) (8 : R)).toLinearMap
  have val (t : R[X]) : B t = d * t.eval 8 := by simp [B, aeval_def]
  have van (t : R[X]) (ht : t ∈ kernel n V) : (2 : R)^s ∣ B t := by
    rw [val, hd, mul_comm d]
    exact mul_dvd_mul_right (du t ht) _
  obtain ⟨r,hr⟩ := represent_reading B hL van
  refine ⟨u,r,d,hu,?_,hd.symm,?_⟩
  · rw [hL]
    intro t
    specialize hr ((X-8)*t)
    rw [val, eval_mul, eval_sub, eval_X, eval_ofNat, sub_self, zero_mul, mul_zero,
      sub_zero, mul_left_comm, ← mul_assoc] at hr
    exact hr
  simpa only [val, mul_one, eval_one] using hr 1

/-- No universal test on K is required to verify the chosen pair. -/
theorem Certificate.pair
    (hL : ∀ f, f ∈ kernel n V ↔ ∀ t, (2 : R)^s ∣ L (f*t))
    {u r : R[X]} {d : R} (h : Certificate n V s L u r d) : Pair n V u ((X-8)*r) := by
  let K := kernel n V
  obtain ⟨hu,hr,hd,he⟩ := h
  have hn : u.eval 8 * d ≠ 0 := by rw [hd]; exact pow_ne_zero _ (by norm_num)
  have cross (q f : R[X]) (hq : (X-8)*q ∈ K) (hf : f ∈ K) :
      (2 : R)^s ∣ f.eval 8 * L q := by
    rw [← at_middle hL hq, mul_comm q]
    exact (hL _).mp hf q
  refine ⟨hu,hr,fun f hf => ?_⟩
  have du : u.eval 8 ∣ f.eval 8 := by
    apply (mul_dvd_mul_iff_right (right_ne_zero_of_mul hn)).mp
    rw [hd]
    apply (dvd_iff_dvd_of_dvd_sub (show (2 : R)^s ∣ f.eval 8 * L r - f.eval 8 * d by
      rw [← mul_sub]; exact dvd_mul_of_dvd_right he _)).mp
    exact cross r f hr hf
  obtain ⟨a,ha⟩ := du
  have dvd : X-8 ∣ f - C a*u := by
    rw [← map_ofNat C 8, dvd_iff_isRoot, IsRoot.def, eval_sub, eval_mul, eval_C,
      sub_eq_zero, mul_comm a]
    exact ha
  obtain ⟨q,hq⟩ := dvd
  have lift (c : R) (p : R[X]) (hp : p ∈ K) : C c*p ∈ K := by
    rw [C_mul']
    exact K.smul_mem c hp
  have hq' : (X-8)*q ∈ K := hq ▸ K.sub_mem hf (lift a u hu)
  have dr : d ∣ L q := by
    apply (mul_dvd_mul_iff_left (left_ne_zero_of_mul hn)).mp
    rw [hd]
    exact cross q u hq' hu
  obtain ⟨b,hb⟩ := dr
  have rem : (X-8)*(q-C b*r) ∈ K := by
    rw [mul_sub, mul_left_comm (X-8) (C b)]
    exact K.sub_mem hq' (lift b _ hr)
  refine ⟨a,b,q-C b*r,(hL _).mpr fun t => (at_middle hL rem t).mpr ?_, ?_⟩
  · apply dvd_mul_of_dvd_right
    rw [map_sub, C_mul', map_smul, smul_eq_mul, hb, mul_comm d, ← mul_sub]
    exact dvd_mul_of_dvd_right (by rw [← neg_sub, dvd_neg]; exact he) _
  linear_combination hq

/-- The second input may be chosen to vanish at the middle node. -/
theorem pair_exists (hn : 2 ≤ n) (V : ℕ) :
    ∃ u r, Pair n V u ((X-8)*r) := by
  obtain ⟨s,L,hL⟩ := marked_reading hn V
  obtain ⟨u,r,d,h⟩ := certificate_exists hn hL
  exact ⟨u,r,h.pair hL⟩

variable {u v : R[X]}

/-- Iterate the two-input reduction to any order in the middle variable. -/
theorem Pair.reduce (h : Pair n V u v) (m : ℕ) (f : R[X]) (hf : f ∈ kernel n V) :
    ∃ a b g : R[X], f = a*u + b*v + (X-8)^m*g := by
  induction m generalizing f with
  | zero => exact ⟨0,0,f,by ring⟩
  | succ m ih =>
    obtain ⟨a,b,g,hg,eq⟩ := h.2.2 f hf
    obtain ⟨c,d,t,ht⟩ := ih g hg
    exact ⟨C a+(X-8)*c,C b+(X-8)*d,t, by rw [eq,ht,pow_succ]; ring⟩

/-- The same two tests decide the whole obstruction ideal. -/
theorem Pair.absorbed (hn : 2 ≤ n) (h : Pair n V u v) (p : R[X]) :
    Absorbed n V p ↔
      2^(2*V)*p*u ∈ middle n ∧ 2^(2*V)*p*v ∈ middle n := by
  rw [absorbed_iff hn]
  refine ⟨fun test => ⟨test u h.1, test v h.2.1⟩, ?_⟩
  rintro ⟨hu,hv⟩ f hf
  obtain ⟨a,b,g,hg⟩ := h.reduce n f hf
  have m : (X-8)^n ∈ middle n := Ideal.subset_span (by simp)
  rw [hg, mul_add, mul_add, mul_left_comm _ a u, mul_left_comm _ b v]
  exact (middle n).add_mem ((middle n).add_mem
    ((middle n).mul_mem_left a hu) ((middle n).mul_mem_left b hv))
      ((middle n).mul_mem_left _ ((middle n).mul_mem_right _ m))

/-- A cleared linear interpolant and a scalar certificate give a complete
test at every input. Each fixed interpolant admits such a certificate. -/
theorem two_tests (hn : 2 ≤ n) {P : R[X]}
    (hp : Jets n P (-(2^V)*C ((2 : R)^s)) (2^V*C ((2 : R)^s))) :
    (∃ u r d, Certificate n V s (coefficient (modulus n) P) u r d) ∧
    ∀ u r d, Certificate n V s (coefficient (modulus n) P) u r d →
      ∀ p, Absorbed n V p ↔
        2^(2*V)*p*u ∈ middle n ∧ 2^(2*V)*p*((X-8)*r) ∈ middle n :=
  ⟨certificate_exists hn (reading_of_jets hn hp),
    fun _ _ _ h => (h.pair (reading_of_jets hn hp)).absorbed hn⟩

end
end Max.Arithmetic.DyadicJetFrontier
