import Max.Heat.BatchedProbes
import Max.Heat.HarmonicLiftSeparation

/-! Exact worst-case batch budgets for identifying a harmonic ladder by lift tests. -/

namespace Max.HarmonicLiftBatches

open HarmonicLiftSeparation BatchedProbes

set_option autoImplicit false

abbrev Word := List Bool

def extensions (p : Word) (n : ℕ) : Set Word :=
  {w | ∃ u : Word, u.length = n ∧ w = p ++ u}

theorem extensions_nil (n : ℕ) : extensions [] n = {w | w.length = n} := by
  ext w
  simp [extensions]

def mixed (q : ℤ × ℤ × ℤ) (w : Word) : Prop :=
  DyadicLift w q.1 q.2.1 q.2.2

private theorem code_append (p u : Word) :
    code (p ++ u) = code p + 5^p.length * code u := by
  induction p with
  | nil => simp [code]
  | cons t p ih =>
    simp only [List.cons_append, code, ih, List.length_cons, pow_succ]
    ring

private theorem complement (w : Word) : code (w.map Bool.not) = 5^w.length - 1 - code w := by
  induction w with
  | nil => simp [code]
  | cons t w ih =>
    cases t <;> simp [code, ih, digit, pow_succ] <;> ring

private theorem difference (p u v : Word) (eq : u.length = v.length) (a b c : ℤ) :
    numerator (p ++ u) a b c - numerator (p ++ v) a b c =
      5^p.length * ((code u - code v) * (b - c)) := by
  simp only [numerator, complement, List.length_append, eq, code_append]
  ring

/-- Accepting two different next digits forces the rail contrast to vanish
modulo the entire remaining power of five. -/
theorem contrast {p u v : Word} (eq : u.length = v.length) {a b c : ℤ}
    (l : DyadicLift (p ++ false :: u) a b c) (r : DyadicLift (p ++ true :: v) a b c) :
    5^(u.length + 1) ∣ b - c := by
  rw [dyadic_iff, modulus, List.length_append, List.length_cons, pow_add] at l r
  rw [← eq] at r
  have h := dvd_sub l r
  rw [difference _ _ _ (by simp [eq]), mul_dvd_mul_iff_left (by positivity)] at h
  apply (Int.prime_iff_natAbs_prime.mpr (by decide) : Prime (5 : ℤ)).pow_dvd_of_dvd_mul_left _ _ h
  simp only [code, digit, Bool.false_eq_true, ↓reduceIte]
  omega

private theorem constant {p u v : Word} (eq : u.length = v.length) {a b c : ℤ}
    (l : DyadicLift (p ++ u) a b c) (div : 5^u.length ∣ b - c) :
    DyadicLift (p ++ v) a b c := by
  rw [dyadic_iff, modulus, List.length_append, pow_add] at l ⊢
  rw [← eq]
  have h : 5^p.length * 5^u.length ∣ numerator (p ++ u) a b c - numerator (p ++ v) a b c := by
    rw [difference _ _ _ eq]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right div _)
  simpa using dvd_sub l h

variable {Q : Type*} {ask : Q → Word → Prop}

/-- Empty tests are allowed. Each other test must be a mixed drive at this length. -/
def Represented (ask : Q → Word → Prop) (n : ℕ) : Prop :=
  ∀ q, (∃ a b c : ℤ, ∀ w : Word, w.length = n → (ask q w ↔ DyadicLift w a b c)) ∨
    ∀ w : Word, w.length = n → ¬ask q w

theorem tree (p : Word) (n : ℕ) (model : Represented ask (p.length + n)) :
    Tree ask n (extensions p n) := by
  induction n generalizing p with
  | zero => exact ⟨p ++ [], [], rfl, rfl⟩
  | succ n ih =>
    have child (t : Bool) : extensions (p ++ [t]) n ⊆ extensions p (n+1) := by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨t :: u, by simp [hu], by simp⟩
    have sub (t : Bool) := ih (p ++ [t]) (by
      rw [List.length_append, List.length_singleton, show p.length + 1 + n = p.length + (n+1) by omega]
      exact model)
    refine ⟨_, _, child false, child true, ?_, sub false, sub true, ?_⟩
    · apply Set.disjoint_left.mpr
      rintro _ ⟨u, _, rfl⟩ ⟨v, _, eq⟩
      simp at eq
    rintro q ⟨_, ⟨u, hu, rfl⟩, l⟩ ⟨_, ⟨v, hv, rfl⟩, r⟩ w hw
    obtain ⟨s, hs, rfl⟩ := Set.union_subset (child false) (child true) hw
    simp only [List.append_assoc, List.singleton_append] at l r
    rcases model q with ⟨a, b, c, test⟩ | empty
    · have left := (test _ (by simp [hu])).mp l
      have right := (test _ (by simp [hv])).mp r
      exact (test _ (by simp [hs])).mpr
        (constant (by simp [hu, hs]) left (contrast (hu.trans hv.symm) left right))
    · exact (empty _ (by simp [hu]) l).elim

def Selects (ask : Q → Word → Prop) (n : ℕ) : Prop :=
  ∀ p : Word, p.length ≤ n → ∃ q, ∀ w : Word, w.length = n →
    (ask q w ↔ w.take p.length = p)

/-- Scaling both nonzero drive components discards the suffix. -/
theorem mixed_selects (n : ℕ) : Selects mixed n := by
  intro p hp
  let m : ℤ := 5^(n - p.length)
  refine ⟨(-code p * m, m, 0), fun w hw => ?_⟩
  have split : code w = code (w.take p.length) + 5^p.length * code (w.drop p.length) := by
    simpa only [List.take_append_drop, List.length_take_of_le (hp.trans_eq hw.symm)] using
      code_append (w.take p.length) (w.drop p.length)
  have hlen := List.length_take_of_le (hp.trans_eq hw.symm)
  have he : (5 : ℤ)^n = m * 5^p.length := by
    rw [show m = 5^(n - p.length) by rfl, ← pow_add, Nat.sub_add_cancel hp]
  rw [mixed, dyadic_iff, modulus, hw, he, numerator, split]
  change _ ∣ -code p * m + _ * m + _ * 0 ↔ _
  rw [show -code p * m + (code (w.take p.length) + 5^p.length * code (w.drop p.length)) * m +
        code (w.map Bool.not) * 0 =
        m * (code (w.take p.length) - code p + 5^p.length * code (w.drop p.length)) by ring,
    mul_dvd_mul_iff_left (show m ≠ 0 by unfold m; positivity),
    dvd_add_left (dvd_mul_right _ _)]
  simpa only [modulus, hlen] using code_separates hlen

private theorem as_word {d : ℕ} (u : Word) (h : u.length = d) :
    ∃ f : Fin d → Bool, List.ofFn f = u := by
  subst d
  exact ⟨u.get, List.ofFn_get u⟩

private theorem refine_prefix [DecidableEq Q] {p : Word} {n d : ℕ} (le : d ≤ n)
    (q : (Fin d → Bool) → Q)
    (test : ∀ f, ∀ w : Word, w.length = p.length + n →
      (ask (q f) w ↔ w.take (p ++ List.ofFn f).length = p ++ List.ofFn f))
    {t : Set Word} (sub : t ⊆ extensions p n)
    (same : Agree ask ((Finset.univ.erase (fun _ => false)).image q) t) :
    ∃ f : Fin d → Bool, t ⊆ extensions (p ++ List.ofFn f) (n - d) := by
  classical
  have part (w : Word) (hw : w ∈ t) :
      ∃ f : Fin d → Bool, w ∈ extensions (p ++ List.ofFn f) (n - d) := by
    obtain ⟨u, hu, rfl⟩ := sub hw
    obtain ⟨f, hf⟩ := as_word (u.take d) (List.length_take_of_le (le.trans_eq hu.symm))
    exact ⟨f, u.drop d, by simp [hu], by simp [hf]⟩
  have unique {f g : Fin d → Bool} {x y : Word}
      (hx : x ∈ t) (hy : y ∈ t)
      (xf : x ∈ extensions (p ++ List.ofFn f) (n-d))
      (yg : y ∈ extensions (p ++ List.ofFn g) (n-d))
      (ne : f ≠ fun _ => false) : f = g := by
    obtain ⟨u, hu, rfl⟩ := xf
    obtain ⟨v, hv, rfl⟩ := yg
    have len (a : Fin d → Bool) (b : Word) (hb : b.length = n-d) :
        (p ++ List.ofFn a ++ b).length = p.length + n := by
      simp only [List.length_append, List.length_ofFn, hb]
      omega
    have ans := same (q f) (Finset.mem_image.mpr
      ⟨f, Finset.mem_erase.mpr ⟨ne, Finset.mem_univ _⟩, rfl⟩) _ hx _ hy
      ((test f _ (len f u hu)).mpr List.take_left)
    have eq := (test f _ (len g v hv)).mp ans
    rw [show (p ++ List.ofFn f).length = (p ++ List.ofFn g).length by simp, List.take_left] at eq
    exact List.ofFn_injective (List.append_cancel_left eq.symm)
  obtain ht | ht := t.eq_empty_or_nonempty
  · exact ⟨fun _ => false, by simp [ht]⟩
  obtain ⟨x, hx⟩ := ht
  obtain ⟨f, hf⟩ := part _ hx
  refine ⟨f, fun y hy => ?_⟩
  obtain ⟨g, hg⟩ := part _ hy
  have eq : f = g := by
    by_cases a : f = fun _ => false
    · by_cases b : g = fun _ => false
      · exact a.trans b.symm
      exact (unique hy hx hg hf b).symm
    exact unique hx hy hf hg a
  exact eq.symm ▸ hg

/-- Ask for every next prefix except one. The omitted prefix is inferred
when all answers are negative. -/
theorem sufficient {p : Word} {ks : List ℕ} {n : ℕ} {s : Set Word}
    (selects : Selects ask (p.length + n)) (sub : s ⊆ extensions p n) (budget : n ≤ bits ks) :
    Solves ask ks s := by
  classical
  induction ks generalizing p n s with
  | nil =>
    rw [bits, Nat.le_zero] at budget
    subst n
    rw [Solves]
    intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := sub hx
    obtain ⟨v, hv, rfl⟩ := sub hy
    simp_all only [List.length_eq_zero_iff]
  | cons k ks ih =>
    let d := min n (k+1).log2
    have le : d ≤ n := min_le_left ..
    have probes (f : Fin d → Bool) := selects (p ++ List.ofFn f) (by simpa)
    choose q test using probes
    refine ⟨(Finset.univ.erase (fun _ => false)).image q, ?_, fun t ts same => ?_⟩
    · apply Finset.card_image_le.trans
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_pi_const, Fintype.card_bool]
      have : 2^d ≤ k+1 := (Nat.pow_le_pow_right (by decide : 2 > 0)
        (min_le_right ..)).trans (Nat.log2_self_le (by omega))
      omega
    obtain ⟨f, more⟩ := refine_prefix le q test (ts.trans sub) same
    apply ih _ more
    · rw [bits] at budget
      unfold d
      omega
    · rw [List.length_append, List.length_ofFn, Nat.add_assoc, Nat.add_sub_of_le le]
      exact selects

theorem exact_budget {n : ℕ} (model : Represented ask n) (selects : Selects ask n)
    (ks : List ℕ) : Solves ask ks {w | w.length = n} ↔ n ≤ bits ks := by
  rw [← extensions_nil]
  have eq : ([] : Word).length + n = n := by simp
  exact ⟨fun sol => necessary sol (tree [] n (eq.symm ▸ model)),
    sufficient (p := []) (eq.symm ▸ selects) Set.Subset.rfl⟩

theorem mixed_budget (n : ℕ) (ks : List ℕ) :
    Solves mixed ks {w | w.length = n} ↔ n ≤ bits ks :=
  exact_budget (fun ⟨a, b, c⟩ => .inl ⟨a, b, c, fun _ _ => Iff.rfl⟩) (mixed_selects n) ks

theorem one_batch (n k : ℕ) :
    Solves mixed [k] {w | w.length = n} ↔ 2^n ≤ k + 1 := by
  rw [mixed_budget, bits, bits, Nat.add_zero, ← not_lt, Nat.log2_lt (by omega), not_lt]

theorem sequential (n k : ℕ) :
    Solves mixed (List.replicate k 1) {w | w.length = n} ↔ n ≤ k := by
  have h : bits (List.replicate k 1) = k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, bits, ih, Nat.add_comm]; rfl
  rw [mixed_budget, h]

/-- Nine putative transcripts cannot distinguish these eight ladders. -/
theorem two_by_two : ¬Solves mixed [2, 2] {w | w.length = 3} := by
  rw [mixed_budget]
  decide

end Max.HarmonicLiftBatches
