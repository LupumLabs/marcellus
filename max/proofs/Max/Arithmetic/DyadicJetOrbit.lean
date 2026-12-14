import Max.Arithmetic.DyadicJetFrontierPair

/-!
# The quadratic orbit in the conormal module of the marked ideal

Write f for the three-jet modulus, h for 2^V and K for the inputs x
admitting an integral lift y of h D x. The obstruction on input p is
the class of p f in K / K². This uses the polynomial ideal K before
reduction modulo f. In the quotient order f itself would be zero.
-/

namespace Max.Arithmetic.DyadicJetOrbit

open Polynomial DyadicJetIntegral DyadicJetMarked DyadicJetFrontier

set_option autoImplicit false

noncomputable section

variable {n V : ℕ} {p x y a b : R[X]}

/-- An integral representative of the marked image. -/
def Lift (n V : ℕ) (x y : R[X]) : Prop := Jets n y (-(2^V*x)) (2^V*x)

theorem Lift.mul (h : Lift n V x y) (b : R[X]) : Lift n V (x*b) (y*b) := by
  unfold Lift Jets
  rw [← mul_assoc, ← neg_mul, ← sub_mul, ← sub_mul]
  exact ⟨dvd_mul_of_dvd_left h.1 _, dvd_mul_of_dvd_left h.2.1 _, dvd_mul_of_dvd_left h.2.2 _⟩

theorem Lift.add (h : Lift n V x y) (k : Lift n V a b) : Lift n V (x+a) (y+b) := by
  unfold Lift Jets
  rw [mul_add, neg_add, add_sub_add_comm, add_sub_add_comm]
  exact ⟨dvd_add h.1 k.1, dvd_add h.2.1 k.2.1, dvd_add h.2.2 k.2.2⟩

/-- The marked kernel with its full polynomial ideal structure. -/
def marked (n V : ℕ) : Ideal R[X] where
  toAddSubmonoid := (kernel n V).toAddSubmonoid
  smul_mem' c x hx := by
    change c*x ∈ kernel n V
    obtain ⟨y,hy⟩ := (linear n V x).mp hx
    rw [mul_comm, linear]
    exact ⟨y*c, Lift.mul hy c⟩

theorem mem_marked : x ∈ marked n V ↔ ∃ y, Lift n V x y :=
  linear n V x

theorem modulus_mem (n V : ℕ) : modulus n ∈ marked n V := by
  rw [mem_marked]
  refine ⟨0, ?_⟩
  simp only [Lift, Jets, modulus, zero_sub, neg_neg, dvd_zero, true_and]
  exact ⟨dvd_mul_of_dvd_right ((dvd_mul_right _ _).trans (dvd_mul_right _ _)) _,
    dvd_neg.mpr (dvd_mul_of_dvd_right ((dvd_mul_left _ _).trans (dvd_mul_right _ _)) _)⟩

private theorem monic (n : ℕ) : (modulus n).Monic := by
  simpa only [modulus, map_ofNat] using
    ((monic_X.pow n).mul ((monic_X_sub_C (80 : R)).pow n)).mul ((monic_X_sub_C (8 : R)).pow n)

private theorem combine {z : R[X]} (h₀ : X^n ∣ z) (h₁ : (X-8)^n ∣ z)
    (h₂ : (X-80)^n ∣ z) : modulus n ∣ z := by
  have out : X^n * (X-80)^n ∣ z := by
    obtain ⟨t,ht⟩ := h₀
    rw [ht] at h₂ ⊢
    have ne : ¬ X - C (80 : R) ∣ X^n := by
      rw [dvd_iff_isRoot, IsRoot.def]
      simp
    have pr := prime_X_sub_C (80 : R)
    rw [map_ofNat] at pr ne
    exact mul_dvd_mul_left _ (pr.pow_dvd_of_dvd_mul_left n ne h₂)
  obtain ⟨t,ht⟩ := out
  rw [ht] at h₁ ⊢
  have ne : ¬ X - C (8 : R) ∣ X^n * (X-80)^n := by
    rw [dvd_iff_isRoot, IsRoot.def]
    norm_num
  have pr := prime_X_sub_C (8 : R)
  rw [map_ofNat] at pr ne
  exact mul_dvd_mul_left _ (pr.pow_dvd_of_dvd_mul_left n ne h₁)

/-- The alternating product of any two lifts is zero on all three jets.
The factors are relatively prime as elements, even though their ideals
are not comaximal. -/
theorem Lift.det (h : Lift n V x y) (k : Lift n V a b) : modulus n ∣ x*b - a*y := by
  have h₀ : X^n ∣ x*b - a*y := by
    convert dvd_sub (dvd_mul_of_dvd_left k.1 x) (dvd_mul_of_dvd_left h.1 a) using 1
    ring
  have h₁ := dvd_sub (dvd_mul_of_dvd_right k.2.1 x) (dvd_mul_of_dvd_right h.2.1 a)
  have h₂ : (X-80)^n ∣ x*b - a*y := by
    convert dvd_sub (dvd_mul_of_dvd_left k.2.2 x) (dvd_mul_of_dvd_left h.2.2 a) using 1
    ring
  exact combine h₀ h₁ h₂

/-- Applying the mark again turns the middle test on x into an
ordinary marked-kernel membership test on its lift y. -/
theorem Lift.test (h : Lift n V x y) :
    p*y ∈ marked n V ↔ 2^(2*V)*p*x ∈ middle n := by
  rw [mem_marked, mem_middle]
  have h₀ : X^n ∣ -(2^V*(p*y)) - 2^(2*V)*p*x := by
    rw [two_mul, pow_add]
    convert dvd_mul_of_dvd_left h.1 (-(2^V*p)) using 1
    ring
  have h₂ : (X-80)^n ∣ 2^V*(p*y) - 2^(2*V)*p*x := by
    rw [two_mul, pow_add]
    convert dvd_mul_of_dvd_left h.2.2 (2^V*p) using 1
    ring
  refine exists_congr fun w => and_congr (dvd_iff_dvd_of_dvd_sub ?_)
    (and_congr_right fun _ => dvd_iff_dvd_of_dvd_sub ?_)
  · rw [sub_sub_sub_cancel_left]
    exact dvd_neg.mp (by rw [neg_sub]; assumption)
  rw [sub_sub_sub_cancel_left]
  exact dvd_neg.mp (by rw [neg_sub]; assumption)

theorem absorbed_iff_lifts (hn : 2 ≤ n) :
    Absorbed n V p ↔ ∀ x y, Lift n V x y → p*y ∈ marked n V := by
  rw [absorbed_iff hn]
  refine ⟨fun test x y h => h.test.mpr (test x (mem_marked.mpr ⟨y,h⟩)), ?_⟩
  intro test x hx
  obtain ⟨y,h⟩ := mem_marked.mp (show x ∈ marked n V from hx)
  exact h.test.mp (test x y h)

/-- Lift products termwise in K², keeping one factor in K. -/
private theorem det_square (h : Lift n V x y) (ha : a ∈ marked n V ^ 2) :
    ∃ b c, Lift n V a b ∧ c ∈ marked n V ∧ a*y - x*b = modulus n * c := by
  rw [sq] at ha
  refine Submodule.mul_induction_on ha ?_ ?_
  · intro r hr t ht
    obtain ⟨s,hs⟩ := mem_marked.mp hr
    obtain ⟨d,hd⟩ := hs.det h
    exact ⟨s*t,d*t,hs.mul t,(marked n V).mul_mem_left d ht,by linear_combination t * hd⟩
  · intro a b ha hb
    obtain ⟨u,c,hu,hc,eu⟩ := ha
    obtain ⟨v,d,hv,hd,ev⟩ := hb
    exact ⟨u+v,c+d,hu.add hv,(marked n V).add_mem hc hd,by linear_combination eu + ev⟩

theorem absorbed_of_square (hn : 2 ≤ n) (hp : p * modulus n ∈ marked n V ^ 2) :
    Absorbed n V p := by
  rw [absorbed_iff_lifts hn]
  intro x y h
  obtain ⟨b,c,hb,hc,eq⟩ := det_square h hp
  have dvd : modulus n ∣ b := by
    have hf : X^n ∣ modulus n := (dvd_mul_right _ _).trans (dvd_mul_right _ _)
    have hg : (X-80)^n ∣ modulus n := (dvd_mul_left _ _).trans (dvd_mul_right _ _)
    refine combine ?_ hb.2.1 ?_
    · exact (dvd_iff_dvd_of_dvd_sub hb.1).mpr
        (dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hf _) _))
    exact (dvd_iff_dvd_of_dvd_sub hb.2.2).mpr (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hg _) _)
  obtain ⟨t,ht⟩ := dvd
  have e : p*y = c + t*x := by
    apply mul_left_cancel₀ (monic n).ne_zero
    linear_combination eq + x * ht
  rw [e]
  exact (marked n V).add_mem hc ((marked n V).mul_mem_left t (mem_marked.mpr ⟨y,h⟩))

/-- Division of the modulus by the middle linear factor turns its
top-coefficient functional into evaluation at eight. -/
private theorem read_middle {B : R[X]} (hB : modulus n = B*(X-8)) (z : R[X]) :
    coefficient (modulus n) B z = z.eval 8 := by
  have hu : (X-8 : R[X]).Monic := by simpa only [map_ofNat] using monic_X_sub_C (8 : R)
  have m := monic n
  have mb := hu.of_mul_monic_right (hB ▸ m : (B * (X-8)).Monic)
  have deg : (modulus n).natDegree = B.natDegree + 1 := by
    rw [hB,natDegree_mul mb.ne_zero hu.ne_zero,← map_ofNat C 8,natDegree_X_sub_C]
  have div : X-8 ∣ z - C (z.eval 8) := by
    rw [← map_ofNat C 8,dvd_iff_isRoot,IsRoot.def,eval_sub,eval_C,sub_self]
  change ((B*z) %ₘ modulus n).coeff ((modulus n).natDegree-1) = _
  have red : (B*z) %ₘ modulus n = C (z.eval 8) * B := by
    refine (modByMonic_eq_of_dvd_sub m ?_).trans ((modByMonic_eq_self_iff m).mpr ?_)
    · rw [mul_comm (C _),← mul_sub,hB]
      exact mul_dvd_mul_left B div
    apply degree_lt_degree
    rw [deg]
    exact Nat.lt_succ_of_le (natDegree_C_mul_le _ _)
  rw [red,deg,Nat.add_sub_cancel,coeff_C_mul,mb.coeff_natDegree,mul_one]

private theorem residue {q : R} {P r b z : R[X]} (hn : 2 ≤ n)
    (hb : (X-8)^n ∣ b) (hz : (X-8)*r*P - C q*b = modulus n*z) :
    q ∣ coefficient (modulus n) P r - z.eval 8 := by
  obtain ⟨t,ht⟩ := (dvd_pow_self (X-8) (by omega : n ≠ 0)).trans hb
  have dv : X-8 ∣ modulus n :=
    (dvd_pow_self (X-8) (by omega : n ≠ 0)).trans (dvd_mul_left _ _)
  obtain ⟨B,hB⟩ := dv
  rw [mul_comm] at hB
  have ne : (X-8 : R[X]) ≠ 0 := by simpa only [map_ofNat] using X_sub_C_ne_zero (8 : R)
  have e : P*r - B*z = C q*t := by
    apply mul_left_cancel₀ ne
    rw [ht,hB] at hz
    linear_combination hz
  rw [← read_middle hB z]
  let L := (lcoeff R ((modulus n).natDegree-1)).comp (modByMonicHom (modulus n))
  change q ∣ L (P*r) - L (B*z)
  rw [← map_sub,e,C_mul',map_smul,smul_eq_mul]
  exact dvd_mul_right _ _

/-- The two existing test inputs have a stronger property. Integral
lifts can be chosen so their determinant is f times a polynomial
which is one at the middle node. -/
theorem determinant (hn : 2 ≤ n) {s : ℕ} {P u r : R[X]} {d : R}
    (hp : Lift n V (C ((2 : R)^s)) P)
    (cert : Certificate n V s (coefficient (modulus n) P) u r d) :
    ∃ a b e, Lift n V u a ∧ Lift n V ((X-8)*r) b ∧ e.eval 8 = 1 ∧
      (X-8)*r*a - u*b = modulus n*e := by
  obtain ⟨a,ha⟩ := mem_marked.mp (show u ∈ marked n V from cert.1)
  obtain ⟨b,hb⟩ := mem_marked.mp (show (X-8)*r ∈ marked n V from cert.2.1)
  obtain ⟨w,hw⟩ := ha.det hp
  obtain ⟨z,hz⟩ := hb.det hp
  obtain ⟨e,he⟩ := hb.det ha
  obtain ⟨k,hk⟩ : (2 : R)^s ∣ z.eval 8 - d := by
    simpa only [sub_sub_sub_cancel_left] using
      dvd_sub cert.2.2.2 (residue hn hb.2.1 hz)
  have rel : C ((2 : R)^s)*e = u*z - (X-8)*r*w := by
    apply mul_left_cancel₀ (monic n).ne_zero
    linear_combination u*hz - (X-8)*r*hw - C ((2 : R)^s)*he
  refine ⟨a,b+modulus n*C k,e-u*C k,ha,?_,?_,?_⟩
  · have zero : Lift n V 0 (modulus n) := by
      simp only [Lift, Jets, mul_zero, neg_zero, sub_zero, modulus]
      exact ⟨(dvd_mul_right _ _).trans (dvd_mul_right _ _),dvd_mul_left _ _,
        (dvd_mul_left _ _).trans (dvd_mul_right _ _)⟩
    simpa only [zero_mul,add_zero] using hb.add (zero.mul (C k))
  · have ev := congrArg (Polynomial.eval 8) rel
    simp only [eval_sub,eval_mul,eval_C,eval_X,eval_ofNat,sub_self,zero_mul,sub_zero] at ev
    rw [eval_sub,eval_mul,eval_C]
    apply mul_left_cancel₀ (pow_ne_zero s (by norm_num : (2 : R) ≠ 0))
    linear_combination ev + u.eval 8 * hk + cert.2.2.1
  linear_combination he

/-- The marked quotient is finite, so a power of two clears every input. -/
theorem clearing (hn : 2 ≤ n) (V : ℕ) :
    ∃ s : ℕ, (2 : R[X])^s ∈ marked n V := by
  haveI : Finite (R[X] ⧸ kernel n V) :=
    Nat.finite_of_card_ne_zero (by rw [cardinality hn]; positivity)
  letI := Fintype.ofFinite (R[X] ⧸ kernel n V)
  refine ⟨(DyadicJetSpectrum.loss n V).toNat, ?_⟩
  have h := card_nsmul_eq_zero (x := (Submodule.Quotient.mk (1 : R[X]) : R[X] ⧸ kernel n V))
  rw [← Nat.card_eq_fintype_card, cardinality hn V, ← Nat.cast_smul_eq_nsmul R,
    Nat.cast_pow, Nat.cast_ofNat, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_eq_zero,smul_eq_C_mul,mul_one,C_pow,map_ofNat] at h
  exact h

/-- Normalization at eight suffices at all three nodes. In particular
the determinant factor is a unit in the original polynomial order. -/
theorem coprime (n : ℕ) {e : R[X]} (he : e.eval 8 = 1) : IsCoprime e (modulus n) := by
  obtain ⟨q,hq⟩ := X_sub_C_dvd_sub_C_eval (a := 8) (p := e)
  rw [he,map_one,map_ofNat] at hq
  have node (x k : R) (hx : x-8 = 2*k) : IsCoprime e (X-C x) := by
    have unit : IsUnit (e.eval x) := by
      have ev := congrArg (Polynomial.eval x) hq
      rw [eval_sub,eval_one,eval_mul,eval_sub,eval_X,eval_ofNat,hx] at ev
      rw [show e.eval x = 1+2*(k*q.eval x) by linear_combination ev]
      exact units _
    obtain ⟨t,ht⟩ := X_sub_C_dvd_sub_C_eval (a := x) (p := e)
    obtain ⟨u,hu⟩ := (unit.map C).exists_right_inv
    exact ⟨u,-u*t,by linear_combination u*ht + hu⟩
  have first := node 0 (-4) (by norm_num)
  have mid := node 8 0 (by norm_num)
  have last := node 80 36 (by norm_num)
  rw [map_zero,sub_zero] at first
  rw [map_ofNat] at mid last
  exact (first.pow_right.mul_right last.pow_right).mul_right mid.pow_right

/-- The two graph columns span the entire graph after multiplication
by the normalized factor. Both coefficients are given by determinants. -/
theorem resolve {u v a b e : R[X]} (ha : Lift n V u a) (hb : Lift n V v b)
    (det : v*a-u*b = modulus n*e) (h : Lift n V x y) :
    ∃ c d, e*x = c*u+d*v ∧ e*y = c*a+d*b := by
  obtain ⟨c,hc⟩ := hb.det h
  obtain ⟨d,hd⟩ := ha.det h
  refine ⟨c,-d,?_,?_⟩ <;> apply mul_left_cancel₀ (monic n).ne_zero
  · linear_combination u*hc - v*hd - x*det
  linear_combination a*hc - b*hd - y*det

/-- The same two inputs generate the marked ideal in the original order. -/
theorem presentation {u v a b e : R[X]} (ha : Lift n V u a) (hb : Lift n V v b)
    (he : e.eval 8 = 1) (det : v*a-u*b = modulus n*e) :
    marked n V = Ideal.span {modulus n} ⊔ Ideal.span {u,v} := by
  apply le_antisymm
  · intro z hz
    obtain ⟨y,h⟩ := mem_marked.mp hz
    obtain ⟨c,d,hx,_⟩ := resolve ha hb det h
    obtain ⟨r,s,hs⟩ := coprime n he
    refine Submodule.mem_sup.mpr ⟨modulus n*(s*z),Ideal.mem_span_singleton.mpr
      (dvd_mul_right _ _),r*(e*z),?_,by linear_combination z*hs⟩
    exact Ideal.mul_mem_left _ r (Ideal.mem_span_pair.mpr ⟨c,d,hx.symm⟩)
  refine sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (modulus_mem n V))) (Ideal.span_le.mpr ?_)
  rintro x (rfl | h)
  · exact mem_marked.mpr ⟨a,ha⟩
  obtain rfl : x = v := h
  exact mem_marked.mpr ⟨b,hb⟩

/-- The normalized determinant certificate exists at every depth. -/
theorem determinant_exists (hn : 2 ≤ n) (V : ℕ) :
    ∃ u v a b e, Lift n V u a ∧ Lift n V v b ∧ e.eval 8 = 1 ∧
      v*a-u*b = modulus n*e := by
  obtain ⟨s,hs⟩ := clearing hn V
  rw [← map_ofNat C 2,← C_pow] at hs
  obtain ⟨P,hP⟩ := mem_marked.mp hs
  have hp : Jets n P (-(2^V)*C ((2 : R)^s)) (2^V*C ((2 : R)^s)) := by
    rw [show -(2^V : R[X])*C ((2 : R)^s) = -(2^V*C ((2 : R)^s)) by ring]
    exact hP
  obtain ⟨u,r,d,cert⟩ := certificate_exists hn (reading_of_jets hn hp)
  obtain ⟨a,b,e,ha,hb,he,det⟩ := determinant hn hP cert
  exact ⟨u,(X-8)*r,a,b,e,ha,hb,he,det⟩

private theorem cancel_factor {e : R[X]} (he : e.eval 8 = 1)
    (prod : p * modulus n * e ∈ marked n V^2) : p * modulus n ∈ marked n V^2 := by
  let K := marked n V
  obtain ⟨r',s',hs'⟩ := coprime n he
  have rem : p * modulus n * (s'*modulus n) ∈ K^2 := by
    rw [sq]
    exact Ideal.mul_mem_mul (K.mul_mem_left p (modulus_mem n V)) (K.mul_mem_left s' (modulus_mem n V))
  convert (K^2).add_mem ((K^2).mul_mem_right r' prod) rem using 1
  linear_combination -(p*modulus n)*hs'

/-- The full orbit test on the original order. In particular at input
one, the switch is exactly the first depth where the modulus belongs
to the square of the marked ideal. -/
theorem absorbed_iff_square (hn : 2 ≤ n) :
    Absorbed n V p ↔ p * modulus n ∈ marked n V ^ 2 := by
  refine ⟨fun h => ?_, absorbed_of_square hn⟩
  obtain ⟨u,v,a,b,e,ha,hb,he,det⟩ := determinant_exists hn V
  have test := (absorbed_iff_lifts hn).mp h
  let K := marked n V
  have prod : p * modulus n * e ∈ K^2 := by
    rw [mul_assoc,← det,mul_sub,mul_left_comm p,mul_left_comm p u,sq]
    exact (K*K).sub_mem (Ideal.mul_mem_mul (mem_marked.mpr ⟨b,hb⟩) (test _ _ ha))
      (Ideal.mul_mem_mul (mem_marked.mpr ⟨a,ha⟩) (test _ _ hb))
  exact cancel_factor he prod

theorem switch (hn : 2 ≤ n) :
    Absorbed n V 1 ↔ modulus n ∈ marked n V ^ 2 := by
  rw [absorbed_iff_square hn,one_mul]

/-- Once the two lifts are known, absorption is a binary quadratic
representation of the defining polynomial times the input. -/
theorem quadratic (hn : 2 ≤ n) {u v a b e : R[X]} (ha : Lift n V u a)
    (hb : Lift n V v b) (he : e.eval 8 = 1) (det : v*a-u*b = modulus n*e) :
    Absorbed n V p ↔ ∃ A B C : R[X], p * modulus n * e^2 = A*u^2 + B*u*v + C*v^2 := by
  constructor
  · intro h
    have test := (absorbed_iff_lifts hn).mp h
    obtain ⟨s,hs⟩ := mem_marked.mp (test _ _ ha)
    obtain ⟨t,ht⟩ := mem_marked.mp (test _ _ hb)
    obtain ⟨c,d,hx,_⟩ := resolve ha hb det hs
    obtain ⟨i,j,hy,_⟩ := resolve ha hb det ht
    exact ⟨-i,c-j,d,by linear_combination v*hx - u*hy - p*e*det⟩
  rintro ⟨A,B,C,h⟩
  let K := marked n V
  have hu : u ∈ K := mem_marked.mpr ⟨a,ha⟩
  have hv : v ∈ K := mem_marked.mpr ⟨b,hb⟩
  apply absorbed_of_square hn
  apply cancel_factor (e := e^2) (by rw [eval_pow,he,one_pow])
  rw [h,sq,sq,sq,mul_assoc B]
  exact (K*K).add_mem ((K*K).add_mem ((K*K).mul_mem_left A (Ideal.mul_mem_mul hu hu))
    ((K*K).mul_mem_left B (Ideal.mul_mem_mul hu hv))) ((K*K).mul_mem_left C (Ideal.mul_mem_mul hv hv))


end
end Max.Arithmetic.DyadicJetOrbit
