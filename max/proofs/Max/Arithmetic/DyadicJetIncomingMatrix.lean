import Max.Arithmetic.DyadicJetIncoming
import Max.Arithmetic.MinorResidues

/-!
# From scalar changes to every exchange minor

Each channel is specified by the valuations of its coordinates in an
old basis, after multiplying the incoming columns by 2^s. No choice of
odd units is needed. Identifying the coordinates of a particular basis
with these changes is a separate step.
-/

namespace Max.Arithmetic.DyadicJetExchange

open DyadicJetSpectrum DyadicJetScenarios MinorDenominators MinorResidues Matrix

set_option autoImplicit false

abbrev Rows (n : ℕ) (V b : ℤ) :=
  Fin (n - active n V b) ⊕ Fin (active n V b)

/-- The column numbered a has incoming index -(a+1). -/
def ExchangeValues {n k : ℕ} {V b : ℤ} (s : ℕ) (tax : Bool) (fee : ℕ → ℤ)
    (A : Matrix (Rows n V b) (Fin k) ℚ) : Prop :=
  let r := active n V b
  let m := n-r
  ∀ a : Fin k,
    (∀ x : Fin m, padicValRat 2 (A (.inl x) a) = s + ordinaryChange a m x V (fee a)) ∧
    ∀ j : Fin r, padicValRat 2 (A (.inr j) a) =
      s + halfChange a m r j (n/2) V b (fee a) tax

theorem exchangeValues_exists (n k : ℕ) (V b : ℤ) (s : ℕ) (tax : Bool) (fee : ℕ → ℤ) :
    ∃ A : Matrix (Rows n V b) (Fin k) ℚ, ExchangeValues s tax fee A := by
  let r := active n V b
  let m := n-r
  refine ⟨Matrix.of fun i a => (2 : ℚ) ^ (s + Sum.elim
    (fun x : Fin m => ordinaryChange a m x V (fee a))
    (fun j : Fin r => halfChange a m r j (n/2) V b (fee a) tax) i : ℤ), ?_⟩
  simp [ExchangeValues, padicValRat.zpow, DyadicJetIntegral.two, r, m]

variable {n k s : ℕ} {V b : ℤ} {tax : Bool} {fee : ℕ → ℤ}
  {A : Matrix (Rows n V b) (Fin k) ℚ}

theorem ExchangeValues.entries (h : ExchangeValues s tax fee A) (d : ℕ) :
    (∀ a < k, Permitted n V b a (fee a) (d+s : ℤ) tax) ↔
    ∀ i j, -(d : ℤ) ≤ padicValRat 2 (A i j) := by
  simp only [permitted_iff]
  constructor
  · rintro ok (x|j) a
    · rw [(h a).1]
      have := (ok a a.isLt).1 x x.isLt
      omega
    rw [(h a).2]
    have := (ok a a.isLt).2 j j.isLt
    omega
  intro ok a ha
  constructor
  · intro x hx
    have := ok (.inl ⟨x,hx⟩) ⟨a,ha⟩
    rw [(h _).1] at this
    simp only at this
    omega
  intro j hj
  have := ok (.inr ⟨j,hj⟩) ⟨a,ha⟩
  rw [(h _).2] at this
  simp only at this
  omega

theorem ExchangeValues.zero (h : ExchangeValues s tax fee A) :
    Bounded 2 0 A ↔ ∀ a < k, Permitted n V b a (fee a) s tax := by
  simpa only [Nat.cast_zero, zero_add, neg_zero, zero_budget] using (h.entries 0).symm

private lemma one_of_confined (h : ExchangeValues s false 0 A)
    (ok : ∀ a < k, Permitted n V b a 0 (1+s) false)
    {row : ℕ ⊕ ℕ} (only : ∀ a < k, Confined n V b a s row) : Bounded 2 1 A := by
  let tag : Rows n V b → ℕ ⊕ ℕ := Sum.map Fin.val Fin.val
  have inj : Function.Injective tag := by
    rintro (x|x) (y|y) <;> simp [tag, Fin.val_inj]
  have pole (a : Fin k) (i : Rows n V b) (hi : i ∈ support A a) : tag i = row := by
    change padicValRat 2 (A i a) = -1 at hi
    cases i with
    | inl x =>
      rw [(h a).1] at hi
      apply (only a a.isLt).1 _ x.isLt
      simp only [Pi.zero_apply] at hi
      omega
    | inr j =>
      rw [(h a).2] at hi
      apply (only a a.isLt).2 _ j.isLt
      simp only [Pi.zero_apply] at hi
      omega
  apply (MinorResidues.one _).mpr
  refine ⟨{i | tag i = row}, ?_, fun a => ?_⟩
  · simpa using (h.entries 1).mp (by simpa using ok)
  by_cases z : support A a = ∅
  · exact .inl z
  obtain ⟨i,hi⟩ := Set.nonempty_iff_ne_empty.mpr z
  right
  ext j
  exact ⟨pole a j, fun hj => (inj ((pole a i hi).trans (Eq.symm hj))) ▸ hi⟩

private lemma bound_of_confined (h : ExchangeValues s false 0 A)
    {d : ℤ} (hd : d = 0 ∨ d = 1)
    (ok : ∀ a < k, Permitted n V b a 0 (d+s) false)
    {row : ℕ ⊕ ℕ} (only : ∀ a < k, Confined n V b a s row) :
    Bounded 2 d.toNat A := by
  rcases hd with rfl | rfl
  · exact h.zero.mpr (by simpa using ok)
  exact one_of_confined h ok only

private lemma block_bounds {ι κ μ ν : Type*} {P : Matrix ι κ ℚ} {Q : Matrix μ ν ℚ}
    {d : ℤ} (hd : d = 0 ∨ d = 1) (hp : Bounded 2 0 P) (hq : Bounded 2 d.toNat Q) :
    Bounded 2 d.toNat (fromBlocks P 0 0 Q) ∧ Bounded 2 d.toNat (fromBlocks Q 0 0 P) := by
  rcases hd with rfl | rfl
  · exact ⟨(blocks_zero P Q).mpr ⟨hp,hq⟩, (blocks_zero Q P).mpr ⟨hq,hp⟩⟩
  exact ⟨(blocks_one P Q).mpr (.inl ⟨hp,hq⟩), (blocks_one Q P).mpr (.inr ⟨hq,hp⟩)⟩

private lemma block_entries {c : ℤ} {tax' : Bool} {B : Matrix (Rows n V c) (Fin k) ℚ}
    (hA : ExchangeValues s tax 0 A) (hB : ExchangeValues s tax' 0 B)
    {d : ℤ} (hd : 0 ≤ d) (h : Bounded 2 d.toNat (fromBlocks A 0 0 B)) :
    (∀ a < k, Permitted n V b a 0 (d+s) tax) ∧
    ∀ a < k, Permitted n V c a 0 (d+s) tax' := by
  have x := (hA.entries d.toNat).mpr (fun i j => by
    simpa [det_fin_one] using h 1 (fun _ => .inl i) (fun _ => .inl j))
  have y := (hB.entries d.toNat).mpr (fun i j => by
    simpa [det_fin_one] using h 1 (fun _ => .inr i) (fun _ => .inr j))
  simpa [Int.toNat_of_nonneg hd] using And.intro x y

/-- Both assignments use a single budget for all minors of both channels. -/
theorem required_even_matrix (hn : 2 ≤ n) (even : n % 2 = 0)
    {L : Matrix (Rows n V 6) (Fin (n/2)) ℚ} {M : Matrix (Rows n V 2) (Fin (n/2)) ℚ}
    {P : Matrix (Rows n V 8) (Fin (n/2)) ℚ} {Q : Matrix (Rows n V 0) (Fin (n/2)) ℚ}
    (hL : ExchangeValues s false 0 L) (hM : ExchangeValues s false 0 M)
    (hP : ExchangeValues s false 0 P) (hQ : ExchangeValues s true 0 Q) :
    required n V ≤ s ↔
      Bounded 2 (loss n V - left n V).toNat (fromBlocks L 0 0 M) ∧
      Bounded 2 (loss n V - right n V).toNat (fromBlocks P 0 0 Q) := by
  obtain ⟨l,r⟩ := deficits even V
  have dl : loss n V - left n V = 0 ∨ loss n V - left n V = 1 := by rw [l]; split <;> omega
  have dr : loss n V - right n V = 0 ∨ loss n V - right n V = 1 := by rw [r]; split <;> omega
  constructor
  · intro h
    have rows := required_single_row hn even h
    rw [required_le_all hn] at h
    simp only [if_pos even] at h
    have a := hL.zero.mpr (fun i hi => (rows i hi).1)
    have b := bound_of_confined hM dl (fun i hi => (h i hi).2.1)
      (fun i hi => (rows i hi).2.2.1)
    have c := bound_of_confined hP dr (fun i hi => (h i hi).2.2.1)
      (fun i hi => (rows i hi).2.2.2)
    have d := hQ.zero.mpr (fun i hi => (rows i hi).2.1)
    exact ⟨(block_bounds dl a b).1, (block_bounds dr d c).2⟩
  rintro ⟨h₁,h₂⟩
  obtain ⟨a,b⟩ := block_entries hL hM (by omega) h₁
  obtain ⟨c,d⟩ := block_entries hP hQ (by omega) h₂
  rw [required_le_all hn]
  simp only [if_pos even]
  exact fun i hi => ⟨a i hi, b i hi, c i hi, d i hi⟩

/-- Odd assignments have zero budget, so both optional projections
can be included simultaneously. Only the shift-two projection pays. -/
theorem required_odd_matrix (hn : 2 ≤ n) (odd : n % 2 ≠ 0)
    {P : Matrix (Rows n V 0) (Fin (n/2+1)) ℚ} {Q : Matrix (Rows n V 2) (Fin (n/2+1)) ℚ}
    (hP : ExchangeValues s false 0 P)
    (hQ : ExchangeValues s false (fun a => if a = n/2 then 1 else 0) Q) :
    required n V ≤ s ↔ Bounded 2 0 (fromBlocks P 0 0 Q) := by
  rw [required_le_all hn, blocks_zero, hP.zero, hQ.zero]
  simp only [if_neg odd, Pi.zero_apply]
  constructor
  · rintro ⟨base, p, q⟩
    constructor
    · intro a ha
      by_cases eq : a = n/2
      · exact eq.symm ▸ p
      exact (base a (by omega)).1
    intro a ha
    split
    · subst a; exact q
    exact (base a (by omega)).2
  rintro ⟨p,q⟩
  refine ⟨fun a ha => ⟨p a (by omega), ?_⟩, p _ (by omega), ?_⟩
  · simpa [ha.ne] using q a (by omega)
  simpa using q (n/2) (by omega)

end Max.Arithmetic.DyadicJetExchange
