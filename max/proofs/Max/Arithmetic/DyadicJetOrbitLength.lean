import Max.Arithmetic.DyadicJetOrbit

/-!
# Counting the full quadratic orbit by a second marked ideal

In the marked quotient S, let I consist of the integral lifts of
marked-kernel inputs modulo the kernel. The orbit is S / Ann(I).
A perfect pairing gives it the same cardinality as I, and I² = 0.
-/

namespace Max.Arithmetic.DyadicJetOrbit

open Polynomial DyadicJetIntegral DyadicJetMarked DyadicJetFrontier DyadicJetSpectrum

set_option autoImplicit false

noncomputable section

variable {n V : ℕ} {p x y : R[X]}

/-- Relations among polynomial multiples of the new class. -/
def relations (n V : ℕ) : Ideal R[X] :=
  Submodule.comap (LinearMap.mul R[X] R[X] (modulus n)) (marked n V ^ 2)

theorem mem_relations (hn : 2 ≤ n) :
    p ∈ relations n V ↔ Absorbed n V p := by
  rw [absorbed_iff_square hn, mul_comm]
  rfl

/-- Both coordinates of the integral graph, as one ideal. -/
def entries (n V : ℕ) : Ideal R[X] where
  carrier := {z | ∃ x y, Lift n V x y ∧ z-y ∈ marked n V}
  zero_mem' := ⟨0,0,by simp [Lift,Jets],by simp⟩
  add_mem' := by
    rintro z w ⟨x,y,h,hz⟩ ⟨a,b,k,hw⟩
    refine ⟨x+a,y+b,h.add k,?_⟩
    rw [add_sub_add_comm]
    exact (marked n V).add_mem hz hw
  smul_mem' := by
    rintro c z ⟨x,y,h,hz⟩
    refine ⟨x*c,y*c,h.mul c,?_⟩
    rw [smul_eq_mul,mul_comm c,← sub_mul]
    exact (marked n V).mul_mem_right c hz

theorem marked_le_entries (n V : ℕ) : marked n V ≤ entries n V :=
  fun _ h => ⟨0,0,by simp [Lift,Jets], by rwa [sub_zero]⟩

theorem Lift.entry (h : Lift n V x y) : y ∈ entries n V :=
  ⟨x,y,h,by simp⟩

theorem marked_le_relations (n V : ℕ) : marked n V ≤ relations n V := by
  intro x hx
  change modulus n * x ∈ marked n V ^ 2
  rw [sq]
  exact Ideal.mul_mem_mul (modulus_mem n V) hx

theorem Lift.absorbed (h : Lift n V x y) : Absorbed n V y := by
  refine ⟨2^(2*V)*x,0,?_,dvd_zero _,?_⟩
  · convert dvd_mul_of_dvd_left h.1 (-(2^(2*V))) using 1
    ring
  convert dvd_mul_of_dvd_left h.2.2 (-(2^(2*V))) using 1
  ring

theorem entries_le_relations (hn : 2 ≤ n) (V : ℕ) : entries n V ≤ relations n V := by
  rintro z ⟨x,y,h,hz⟩
  simpa only [sub_add_cancel] using (relations n V).add_mem (marked_le_relations _ _ hz)
    ((mem_relations hn).mpr h.absorbed)

theorem annihilator (hn : 2 ≤ n) :
    p ∈ relations n V ↔ ∀ y ∈ entries n V, p*y ∈ marked n V := by
  rw [mem_relations hn,absorbed_iff_lifts hn]
  refine ⟨?_,fun h x y hy => h y hy.entry⟩
  rintro h z ⟨x,y,hy,hz⟩
  have k := (marked n V).add_mem ((marked n V).mul_mem_left p hz) (h x y hy)
  rwa [mul_sub,sub_add_cancel] at k

private theorem card_bound {G T : Type*} [AddCommGroup G] [Finite G]
    (φ : T → AddChar G ℂ) (inj : Function.Injective φ) : Nat.card T ≤ Nat.card G := by
  letI := Fintype.ofFinite G
  apply (Nat.card_le_card_of_injective φ inj).trans
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact AddChar.card_addChar_le _ _

/-- The marked pairing restricts to a nondegenerate pairing of the
orbit with the graph entries modulo K. -/
private theorem dual_card (hn : 2 ≤ n)
    {J H : Ideal R[X]} (hJ : marked n V ≤ J) (hH : marked n V ≤ H)
    (ann : ∀ p, p ∈ H ↔ ∀ y ∈ J, p*y ∈ marked n V) :
    Nat.card (R[X] ⧸ H) = Nat.card ↥(RingHom.ker (Ideal.Quotient.factor hJ)) := by
  let K := marked n V
  let I := RingHom.ker (Ideal.Quotient.factor hJ)
  haveI : Finite (R[X] ⧸ K) := Nat.finite_of_card_ne_zero (by
    change Nat.card (R[X] ⧸ kernel n V) ≠ 0
    rw [cardinality hn]
    positivity)
  haveI : Finite (R[X] ⧸ H) :=
    Finite.of_surjective _ (Ideal.Quotient.factor_surjective hH)
  obtain ⟨s,L,hL⟩ := marked_reading hn V
  let π := (Ideal.Quotient.mkₐ R (Ideal.span {(2 : R)^s})).toLinearMap
  let χ := (ZMod.stdAddChar (N := 2^s)).compAddMonoidHom
    (DyadicJetCard.residues s).symm.toRingHom.toAddMonoidHom
  have one : Function.Injective χ :=
    ZMod.injective_stdAddChar.comp (DyadicJetCard.residues s).symm.injective
  let B := π.comp L
  have test (x : R[X]) : x ∈ K ↔ ∀ t, B (x*t) = 0 := by
    refine (hL x).trans (forall_congr' fun t => ?_)
    exact (Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton).symm
  have van (x : R[X]) (hx : x ∈ K) : B x = 0 := by
    simpa only [mul_one] using (test x).mp hx 1
  let dual (A : Ideal R[X]) (x : R[X]) (hx : ∀ t ∈ A, x*t ∈ K) :
      AddChar (R[X] ⧸ A) ℂ :=
    χ.compAddMonoidHom ((A.restrictScalars R).liftQ
      (B.comp (LinearMap.mul R _ x)) (fun t ht => van _ (hx t ht))).toAddMonoidHom
  have rep (x : R[X]) : Ideal.Quotient.mk K x ∈ I ↔ x ∈ J :=
    RingHom.mem_ker.trans (by rw [Ideal.Quotient.factor_mk,Ideal.Quotient.eq_zero_iff_mem])
  apply le_antisymm
  · let φ (x : R[X] ⧸ H) : AddChar I ℂ :=
      (dual K x.out (fun t ht => K.mul_mem_left _ ht)).compAddMonoidHom I.subtype.toAddMonoidHom
    apply card_bound φ
    intro x y eq
    have h : x.out-y.out ∈ H := by
      apply (ann _).mpr
      intro z hz
      apply (test _).mpr
      intro t
      rw [mul_assoc,sub_mul,map_sub,sub_eq_zero]
      let v : I := ⟨Ideal.Quotient.mk K (z*t),(rep _).mpr (J.mul_mem_right t hz)⟩
      exact one (congrArg (fun ψ : AddChar I ℂ => ψ v) eq)
    simpa only [Ideal.Quotient.mk_out] using (Ideal.Quotient.eq.mpr h)
  have inside (x : I) : x.val.out ∈ J := (rep _).mp (by rw [Ideal.Quotient.mk_out]; exact x.property)
  let ψ (x : I) := dual H x.val.out (fun t ht => by
    rw [mul_comm]
    exact (ann _).mp ht _ (inside x))
  apply card_bound ψ
  intro x y eq
  have h : x.val.out-y.val.out ∈ K := by
    rw [test]
    intro t
    rw [sub_mul,map_sub,sub_eq_zero]
    exact one (congrArg (fun χ' : AddChar (R[X] ⧸ H) ℂ => χ' (Ideal.Quotient.mk H t)) eq)
  apply Subtype.ext
  simpa only [Ideal.Quotient.mk_out] using (Ideal.Quotient.eq.mpr h)

/-- A polynomial rescales every input to the orbit. -/
def scaled (n V : ℕ) (c : R[X]) : Ideal R[X] :=
  Submodule.comap (LinearMap.mul R[X] R[X] c) (relations n V)

/-- Only the lift coordinate of the graph needs to be rescaled. -/
def scaledEntries (n V : ℕ) (c : R[X]) : Ideal R[X] :=
  marked n V ⊔ Ideal.span {c} * entries n V

private theorem scaled_iff (c p : R[X]) :
    p ∈ scaled n V c ↔ c*p ∈ relations n V := by
  rw [scaled,Submodule.mem_comap,LinearMap.mul_apply']

theorem mem_scaled (hn : 2 ≤ n) (c : R[X]) :
    p ∈ scaled n V c ↔ Absorbed n V (c*p) :=
  (scaled_iff c p).trans (mem_relations hn)

/-- For c = 2^t the first factor counts the orbit after multiplication
by 2^t. Taking differences of binary logarithms at adjacent t therefore
recovers every cyclic multiplicity. -/
theorem scaled_identity (hn : 2 ≤ n) (V : ℕ) (c : R[X]) :
    Nat.card (R[X] ⧸ scaled n V c) * Nat.card (R[X] ⧸ scaledEntries n V c) =
      2^(loss n V).toNat := by
  have hJ : marked n V ≤ scaledEntries n V c := le_sup_left
  have hH : marked n V ≤ scaled n V c :=
    fun p hx => (scaled_iff c p).mpr (marked_le_relations n V ((marked n V).mul_mem_left c hx))
  have ann (p : R[X]) : p ∈ scaled n V c ↔ ∀ y ∈ scaledEntries n V c, p*y ∈ marked n V := by
    rw [scaled_iff,annihilator hn]
    constructor
    · intro h y hy
      obtain ⟨z,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
      rw [mul_add]
      refine (marked n V).add_mem ((marked n V).mul_mem_left p hz) ?_
      refine Submodule.mul_induction_on hw ?_ ?_
      · intro r hr t ht
        obtain ⟨d,rfl⟩ := Ideal.mem_span_singleton.mp hr
        convert (marked n V).mul_mem_left d (h t ht) using 1
        ring
      intro a b ha hb
      rw [mul_add]
      exact (marked n V).add_mem ha hb
    intro h z hz
    rw [mul_comm c,mul_assoc]
    have le : Ideal.span {c} * entries n V ≤ scaledEntries n V c := le_sup_right
    exact h _ (le (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton c)) hz))
  have e := RingHom.quotientKerEquivOfSurjective (Ideal.Quotient.factor_surjective hJ)
  rw [dual_card hn hJ hH ann,← Nat.card_congr e.toEquiv,← Submodule.card_eq_card_quotient_mul_card]
  exact cardinality hn V

/-- Exact full-orbit formula. The first factor on the left counts all
polynomial multiples in the quadratic correction. The second factor
uses the entries of the *linear* lift graph. -/
theorem length_identity (hn : 2 ≤ n) (V : ℕ) :
    Nat.card (R[X] ⧸ relations n V) * Nat.card (R[X] ⧸ entries n V) = 2^(loss n V).toNat := by
  let h := marked_le_entries n V
  have e := RingHom.quotientKerEquivOfSurjective (Ideal.Quotient.factor_surjective h)
  rw [dual_card hn h (marked_le_relations n V) (fun _ => annihilator hn),
    ← Nat.card_congr e.toEquiv,← Submodule.card_eq_card_quotient_mul_card]
  exact cardinality hn V

/-- The orbit costs at most half the marked length, even below the
usual floor of four. This does not bound it by a single cyclic order. -/
theorem square_bound (hn : 2 ≤ n) (V : ℕ) :
    Nat.card (R[X] ⧸ relations n V) ^ 2 ≤ 2^(loss n V).toNat := by
  haveI : Finite (R[X] ⧸ marked n V) := Nat.finite_of_card_ne_zero (by
    change Nat.card (R[X] ⧸ kernel n V) ≠ 0
    rw [cardinality hn]
    positivity)
  haveI : Finite (R[X] ⧸ entries n V) :=
    Finite.of_surjective _ (Ideal.Quotient.factor_surjective (marked_le_entries n V))
  rw [sq,← length_identity hn V]
  exact Nat.mul_le_mul_left _ (Nat.card_le_card_of_surjective _
    (Ideal.Quotient.factor_surjective (entries_le_relations hn V)))

/-- A determinant certificate gives a four-entry presentation. No
universal quantifier over the lift graph remains in the length formula. -/
theorem four_entries {u v a b e : R[X]} (ha : Lift n V u a)
    (hb : Lift n V v b) (he : e.eval 8 = 1) (det : v*a-u*b = modulus n*e) :
    entries n V = Ideal.span {modulus n} ⊔ Ideal.span {u,v} ⊔ Ideal.span {a,b} := by
  rw [← presentation ha hb he det]
  apply le_antisymm
  · rintro z ⟨x,y,h,hz⟩
    obtain ⟨c,d,_,hy⟩ := resolve ha hb det h
    obtain ⟨r,s,hs⟩ := coprime n he
    refine Submodule.mem_sup.mpr ⟨z-y+modulus n*(s*y),
      (marked n V).add_mem hz ((marked n V).mul_mem_right _ (modulus_mem n V)),r*(e*y),?_,
      by linear_combination y*hs⟩
    exact Ideal.mul_mem_left _ r (Ideal.mem_span_pair.mpr ⟨c,d,hy.symm⟩)
  refine sup_le (marked_le_entries _ _) (Ideal.span_le.mpr ?_)
  rintro x (rfl | h)
  · exact ha.entry
  obtain rfl : x = b := h
  exact hb.entry

end
end Max.Arithmetic.DyadicJetOrbit
