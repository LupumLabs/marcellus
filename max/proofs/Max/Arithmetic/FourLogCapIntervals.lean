import Max.Arithmetic.FourLogCapSwitch

/-!
. Contiguous winner intervals for finite collections of Farey runs.

A run here is one contiguous feasible range of a primary or sibling family,
reindexed from zero. Feasibility other than the cap has already been applied.
The comparison counts which run wins, not changes of the optimizing index
within a run. Ties use a fixed priority by decreasing denominator step.
-/

namespace Max.Arithmetic.FourLogCapIntervals

open FourLogProjection FourLogDescent FourLogCapSwitch

set_option autoImplicit false

/-- A contiguous segment in a fixed direction. The base moving denominator
is positive. In a sibling segment its predecessor must also be positive. -/
structure Run where
  p : ℤ
  a : ℤ
  r : ℤ
  e : ℤ
  sibling : Bool
  last : ℕ
  step : 0 < a
  base : 0 < e
  prev : sibling → a < e
  unit : (a * r - e * p).natAbs = 1

variable {c m : Vector4} {h : Fin 4 → ℕ} {f g : Run} {R S : ℤ} {i j k l : ℕ}

def Run.num (f : Run) (i : ℕ) := f.r + (i : ℤ) * f.p
def Run.den (f : Run) (i : ℕ) := f.e + (i : ℤ) * f.a

def Run.price (f : Run) (c m : Vector4) (h : Fin 4 → ℕ) (i : ℕ) :=
  let u := combine c m f.p f.a
  let y := combine c m (f.num i) (f.den i)
  cost h (if f.sibling then y - u else u) * cost h y

def Run.Falling (f : Run) (c m : Vector4) (h : Fin 4 → ℕ) : Prop :=
  ∀ i, i < f.last → f.price c m h (i + 1) < f.price c m h i

/-- The last available index at a common cap, clipped at the segment end. -/
def Run.At (f : Run) (R : ℤ) (i : ℕ) : Prop :=
  i ≤ f.last ∧ f.a ≤ R ∧ f.den i ≤ R ∧ (i = f.last ∨ R < f.den i + f.a)

theorem Run.den_add (f : Run) (i : ℕ) : f.den (i + 1) = f.den i + f.a := by
  simp [den, add_mul, add_assoc]

theorem Run.det (f : Run) (i : ℕ) : (f.a * f.num i - f.den i * f.p).natAbs = 1 := by
  convert f.unit using 2
  unfold num den
  ring

theorem Run.At.mono (hi : f.At R i) (hk : f.At S k) (hrs : R ≤ S) : i ≤ k := by
  obtain ⟨hi, _, hi', _⟩ := hi
  obtain ⟨_, _, _, hk⟩ := hk
  by_contra! hki
  have hmul := mul_le_mul_of_nonneg_right (show (k : ℤ) + 1 ≤ i by omega) f.step.le
  rw [add_mul, one_mul] at hmul
  unfold den at hi' hk
  omega

theorem Run.Falling.anti (hf : f.Falling c m h) (hik : i ≤ k) (hk : k ≤ f.last) :
    f.price c m h k ≤ f.price c m h i := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (hf k hk).le.trans (ih (by omega))

private lemma pred_col (f : Run) (i : ℕ) (c m : Vector4) :
    combine c m (f.num (i + 1)) (f.den (i + 1)) - combine c m f.p f.a =
    combine c m (f.num i) (f.den i) := by
  funext j
  simp only [combine, Run.num, Run.den, Nat.cast_add, Nat.cast_one, Pi.sub_apply]
  ring

theorem Run.Falling.drop (hf : f.Falling c m h) (hi : 0 < i) (hil : i ≤ f.last) :
    Drop h (combine c m f.p f.a) (combine c m (f.num i) (f.den i)) := by
  cases i with
  | zero => omega
  | succ i =>
    have hh := hf i hil
    have he := pred_col f i c m
    rw [Drop, he]
    cases hs : f.sibling
    · left
      simpa [price, hs] using hh
    · right
      simpa [price, hs, he, mul_comm] using hh

private lemma midpoint (h : Fin 4 → ℕ) (u y : Vector4) :
    2 * cost h (y - u) ≤ cost h y + cost h (y - u - u) := by
  have each (i) : 2 * (((y - u) i).natAbs * h i) ≤
      (y i).natAbs * h i + ((y - u - u) i).natAbs * h i := by
    have ht := Int.natAbs_add_le (y i) ((y - u - u) i)
    rw [show y i + (y - u - u) i = 2 * (y - u) i by simp only [Pi.sub_apply]; ring,
      Int.natAbs_mul] at ht
    rw [← mul_assoc, ← add_mul]
    exact Nat.mul_le_mul_right _ ht
  unfold cost
  linarith only [each 0, each 1, each 2, each 3]

private def product (sibling : Bool) (h : Fin 4 → ℕ) (u y : Vector4) :=
  cost h (if sibling then y - u else u) * cost h y

private lemma previous {sib : Bool} {u y : Vector4}
    (hd : product sib h u y < product sib h u (y - u)) :
    product sib h u (y - u) < product sib h u (y - u - u) := by
  have hm := midpoint h u y
  cases sib
  · simp only [product, Bool.false_eq_true, if_false] at hd ⊢
    have hx : cost h y < cost h (y - u) :=
      lt_of_not_ge fun hle => hd.not_ge (Nat.mul_le_mul_left _ hle)
    have hu : 0 < cost h u := by
      by_contra! hz
      simp [show cost h u = 0 by omega] at hd
    exact Nat.mul_lt_mul_of_pos_left (by omega) hu
  · simp only [product, if_true] at hd ⊢
    rw [mul_comm _ (cost h (y - u))] at hd
    have hx : cost h y < cost h (y - u - u) :=
      lt_of_not_ge fun hle => hd.not_ge (Nat.mul_le_mul_left _ hle)
    have := midpoint h u (y - u)
    rw [mul_comm _ (cost h (y - u - u))]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

/-- A strict drop in either product forces the same product to drop at the
preceding index. Thus an uninterrupted feasible range needs only one clip. -/
theorem Run.back (hd : f.price c m h (i + 2) < f.price c m h (i + 1)) :
    f.price c m h (i + 1) < f.price c m h i := by
  let u := combine c m f.p f.a
  let y := combine c m (f.num (i + 2)) (f.den (i + 2))
  have hd' : product f.sibling h u y < product f.sibling h u (y - u) := by
    unfold u y
    rw [pred_col]
    exact hd
  have hp := previous hd'
  unfold u y at hp
  rw [pred_col, pred_col] at hp
  exact hp

theorem Run.at_exists (f : Run) (ha : f.a ≤ R) (he : f.e ≤ R) : ∃ i, f.At R i := by
  by_contra! hn
  have bound (i) (hi : i ≤ f.last) : f.den i ≤ R := by
    induction i with
    | zero => simpa [Run.den] using he
    | succ i ih =>
      rw [Run.den_add]
      exact le_of_not_gt fun hgt => hn i ⟨by omega, ha, ih (by omega), .inr hgt⟩
  exact hn f.last ⟨le_rfl, ha, bound _ le_rfl, .inl rfl⟩

private lemma earlier (hd : f.price c m h (k + 1) < f.price c m h k)
    (hi : i ≤ k) : f.price c m h (i + 1) < f.price c m h i := by
  induction k with
  | zero => rwa [show i = 0 by omega]
  | succ k ih =>
    rcases hi.eq_or_lt with rfl | hlt
    · exact hd
    exact ih (Run.back hd) (by omega)

/-- Clip at the first minimum, with no sign or positivity assumption on costs. -/
theorem Run.clip (f : Run) (c m : Vector4) (h : Fin 4 → ℕ) :
    ∃ t ≤ f.last, ({f with last := t} : Run).Falling c m h ∧
      ∀ i ≤ f.last, f.price c m h t ≤ f.price c m h i := by
  let P := f.price c m h
  obtain ⟨z, hz, hm⟩ := (measure P).wf.has_min {i | i ≤ f.last} ⟨0, by simp⟩
  obtain ⟨t, ⟨ht, eq⟩, first⟩ := (measure id).wf.has_min
    {i | i ≤ f.last ∧ P i = P z} ⟨z, hz, rfl⟩
  have low (i) (hi : i ≤ f.last) : P t ≤ P i := eq.le.trans (le_of_not_gt (hm i hi))
  refine ⟨t, ht, ?_, low⟩
  intro i hi
  change i < t at hi
  change P (i + 1) < P i
  cases t with
  | zero => omega
  | succ t =>
    have ht' : t ≤ f.last := Nat.le_of_succ_le ht
    have lt : P (t + 1) < P t := (low t ht').lt_of_ne fun he =>
      first t ⟨ht', he.symm.trans eq⟩ (Nat.lt_succ_self _)
    exact earlier lt (by omega)

def Run.Minimum (f : Run) (c m : Vector4) (h : Fin 4 → ℕ) (R : ℤ) (A : ℕ) : Prop :=
  f.a ≤ R ∧ (∃ i ≤ f.last, f.den i ≤ R ∧ f.price c m h i = A) ∧
    ∀ i ≤ f.last, f.den i ≤ R → A ≤ f.price c m h i

theorem Run.den_mono (f : Run) (hij : i ≤ j) : f.den i ≤ f.den j :=
  add_le_add_right (mul_le_mul_of_nonneg_right (by omega : (i : ℤ) ≤ j) f.step.le) _

/-- A single clipped decreasing segment gives every prefix minimum of a
contiguous feasible run, including its constant tail after the optimum. -/
theorem Run.compile (f : Run) (c m : Vector4) (h : Fin 4 → ℕ) :
    ∃ t ≤ f.last, let g := {f with last := t}
    g.Falling c m h ∧ ∀ R A, f.Minimum c m h R A ↔ ∃ i, g.At R i ∧ g.price c m h i = A := by
  obtain ⟨t, ht, hf, low⟩ := f.clip c m h
  let g := {f with last := t}
  have repr {R i} (hi : g.At R i) : f.Minimum c m h R (g.price c m h i) := by
    change i ≤ t ∧ f.a ≤ R ∧ f.den i ≤ R ∧ (i = t ∨ R < f.den i + f.a) at hi
    refine ⟨hi.2.1, ⟨i, hi.1.trans ht, hi.2.2.1, rfl⟩, ?_⟩
    intro j hj hb
    rcases le_or_gt j i with hji | hij
    · exact hf.anti hji hi.1
    have hc := (f.den_mono (show i + 1 ≤ j by omega)).trans hb
    rw [Run.den_add] at hc
    rw [hi.2.2.2.resolve_right hc.not_gt]
    exact low j hj
  refine ⟨t, ht, hf, ?_⟩
  intro R A
  constructor
  · rintro ⟨ha, ⟨j, hj, hb, eq⟩, hm⟩
    have he := (f.den_mono (Nat.zero_le j)).trans hb
    obtain ⟨i, hi⟩ := g.at_exists ha (by simpa [Run.den] using he)
    refine ⟨i, hi, ?_⟩
    exact (((repr hi).2.2 j hj hb).trans_eq eq).antisymm (hm i (hi.1.trans ht) hi.2.2.1)
  · rintro ⟨i, hi, rfl⟩
    exact repr hi

private lemma late (hf : f.Falling c m h) (hg : g.Falling c m h)
    (hi : f.At R i) (hj : g.At R j) (hif : i < f.last) (hjg : j < g.last)
    (hip : 0 < i) (hjp : 0 < j) (hab : g.a ≤ f.a) (hr : 3 * f.a ≤ R) :
    f.price c m h i ≤ g.price c m h j ↔ (f.sibling = false ∨ g.sibling = true) := by
  have hri := hi.2.2.2.resolve_left hif.ne
  have hrj := hj.2.2.2.resolve_left hjg.ne
  have hd := hf.drop hip hi.1
  have he := hg.drop hjp hj.1
  obtain ⟨ha, hp, hd', hn⟩ := same_last f.step g.step (by omega) (by omega)
    ⟨hi.2.2.1, hri⟩ ⟨hj.2.2.1, hrj⟩ (f.det i) (g.det j) hd he
  have hpos := f.step
  have hx := primary_before f.step (show f.a < f.den i by omega)
    (show f.den i < f.den (i + 1) by rw [Run.den_add]; exact lt_add_of_pos_right _ f.step)
    (f.det i) (f.det (i + 1)) (hf.drop (by omega) hif)
  simp only [Run.price, ← ha, ← hp, ← hd', ← hn]
  cases hsf : f.sibling <;> cases hsg : g.sibling <;> simp [hx.le, hx.not_ge]

/-- The two initial plateaux come first. Before three coarse steps the
coarser index is one or two. Then both runs move together, and finally
either or both may be clipped at the last index. -/
private def phase (f g : Run) (R : ℤ) (i j : ℕ) : ℕ :=
  if i = 0 then 0 else if j = 0 then 1
  else if i = f.last then 6 else if j = g.last then 5
  else if R < 3 * f.a then i + 1 else 4

private lemma small (hi : f.At R i) (hr : R < 3 * f.a) : i ≤ 2 := by
  by_contra! h
  have hm := mul_le_mul_of_nonneg_right (show (3 : ℤ) ≤ i by omega) f.step.le
  have he := f.base
  have hh := hi.2.2.1
  unfold Run.den at hh
  omega

private lemma phase_spec (hi : f.At R i) (hj : g.At R j) :
    let v := phase f g R i j
    (v = 0 ∧ i = 0) ∨ (0 < i ∧ v = 1 ∧ j = 0) ∨
    (0 < i ∧ 0 < j ∧ ((v = 6 ∧ i = f.last) ∨ (i < f.last ∧
      ((v = 5 ∧ j = g.last) ∨ (j < g.last ∧
        ((2 ≤ v ∧ v ≤ 3 ∧ v = i + 1 ∧ R < 3 * f.a) ∨ (v = 4 ∧ 3 * f.a ≤ R))))))) := by
  have hi' := hi.1
  have hj' := hj.1
  by_cases hr : R < 3 * f.a
  · have := small hi hr
    simp only [phase, hr, if_true, and_true]
    split_ifs <;> omega
  · simp only [phase, hr, if_false]
    split_ifs <;> omega

private def bit (v A B : ℕ) : ℕ :=
  if v = 1 ∨ v = 5 then (if A ≤ B then 1 else 0) else (if A ≤ B then 0 else 1)

/-- Nondecreasing integer label. Its fibers give a contiguous partition of
the common active caps with a constant comparison on each part. -/
def label (c m : Vector4) (h : Fin 4 → ℕ) (f g : Run) (R : ℤ) (i j : ℕ) :=
  let v := phase f g R i j
  2 * v + bit v (f.price c m h i) (g.price c m h j)

theorem label_bound (hi : f.At R i) (hj : g.At R j) :
    label c m h f g R i j ≤ 13 := by
  have := phase_spec hi hj
  have hz : phase f g R i j ≤ 6 := by omega
  unfold label bit
  dsimp only
  split_ifs <;> omega

private lemma phase_mono (hrs : R ≤ S) (hi : f.At R i) (hj : g.At R j)
    (hk : f.At S k) (hl : g.At S l) :
    phase f g R i j ≤ phase f g S k l := by
  have h₁ := phase_spec hi hj
  have h₂ := phase_spec hk hl
  have h₃ := hi.mono hk hrs
  have h₄ := hj.mono hl hrs
  omega

private lemma bit_le (v A B : ℕ) : bit v A B ≤ 1 := by
  unfold bit
  split_ifs <;> omega

private lemma bit_mono (hf : f.Falling c m h) (hg : g.Falling c m h) (hab : g.a ≤ f.a)
    (hrs : R ≤ S) (hi : f.At R i) (hj : g.At R j) (hk : f.At S k) (hl : g.At S l)
    (eq : phase f g R i j = phase f g S k l) :
    bit (phase f g R i j) (f.price c m h i) (g.price c m h j) ≤
    bit (phase f g S k l) (f.price c m h k) (g.price c m h l) := by
  have h₁ := phase_spec hi hj
  have h₂ := phase_spec hk hl
  rw [← eq]
  by_cases late' : phase f g R i j = 4
  · have hr := late hf hg hi hj (by omega) (by omega) (by omega) (by omega) hab (by omega)
    have hs := late hf hg hk hl (by omega) (by omega) (by omega) (by omega) hab (by omega)
    simp only [bit, hr.trans hs.symm, le_refl]
  by_cases hv : phase f g R i j = 1 ∨ phase f g R i j = 5
  · have eqj : j = l := by omega
    have ht := hf.anti (hi.mono hk hrs) hk.1
    simp only [bit, if_pos hv]
    rw [eqj]
    split_ifs <;> omega
  · have eqi : i = k := by omega
    have ht := hg.anti (hj.mono hl hrs) hl.1
    simp only [bit, if_neg hv]
    rw [eqi]
    split_ifs <;> omega

theorem label_mono (hf : f.Falling c m h) (hg : g.Falling c m h) (hab : g.a ≤ f.a)
    (hrs : R ≤ S) (hi : f.At R i) (hj : g.At R j) (hk : f.At S k) (hl : g.At S l) :
    label c m h f g R i j ≤ label c m h f g S k l := by
  have hm := phase_mono hrs hi hj hk hl
  have hb := bit_le (phase f g R i j) (f.price c m h i) (g.price c m h j)
  simp only [label]
  rcases hm.eq_or_lt with eq | lt
  · exact Nat.add_le_add (by omega) (bit_mono hf hg hab hrs hi hj hk hl eq)
  omega

private lemma bit_eq {v w A B C D : ℕ} (he : 2 * v + bit v A B = 2 * w + bit w C D) :
    A ≤ B ↔ C ≤ D := by
  have h₁ := bit_le v A B
  have h₂ := bit_le w C D
  have hw : v = w := by omega
  subst w
  unfold bit at he
  split_ifs at he <;> omega

theorem same_label (he : label c m h f g R i j = label c m h f g S k l) :
    f.price c m h i ≤ g.price c m h j ↔ f.price c m h k ≤ g.price c m h l :=
  bit_eq he

/-- On any sequence of increasing common caps with alternating comparisons,
there are at most thirteen switches. Equal products go to the coarser run. -/
theorem switches (hf : f.Falling c m h) (hg : g.Falling c m h) (hab : g.a ≤ f.a)
    (n : ℕ) (cap : ℕ → ℤ) (u v : ℕ → ℕ)
    (ok : ∀ t ≤ n, f.At (cap t) (u t) ∧ g.At (cap t) (v t))
    (inc : ∀ t < n, cap t ≤ cap (t + 1))
    (flip : ∀ t < n, ¬ (f.price c m h (u t) ≤ g.price c m h (v t) ↔
      f.price c m h (u (t + 1)) ≤ g.price c m h (v (t + 1)))) : n ≤ 13 := by
  have count (t : ℕ) (ht : t ≤ n) : t ≤ label c m h f g (cap t) (u t) (v t) := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      obtain ⟨hi, hj⟩ := ok t (by omega)
      obtain ⟨hk, hl⟩ := ok (t + 1) ht
      have hm := label_mono hf hg hab (inc t ht) hi hj hk hl
      have hne := fun eq => flip t ht (same_label (R := cap t) (S := cap (t + 1)) eq)
      exact (ih (by omega)).trans_lt (lt_of_le_of_ne hm hne)
  exact (count n le_rfl).trans (label_bound (ok n le_rfl).1 (ok n le_rfl).2)

/-- The pairwise bound for true prefix minima, with no monotonicity
hypothesis on the products. Both runs must be active at the caps compared.
The coarser denominator step wins ties, with f first for equal steps. -/
theorem minimum_switches (hab : g.a ≤ f.a) (n : ℕ) (cap : ℕ → ℤ) (A B : ℕ → ℕ)
    (ok : ∀ t ≤ n, f.Minimum c m h (cap t) (A t) ∧ g.Minimum c m h (cap t) (B t))
    (inc : ∀ t < n, cap t ≤ cap (t + 1))
    (flip : ∀ t < n, ¬ (A t ≤ B t ↔ A (t + 1) ≤ B (t + 1))) : n ≤ 13 := by
  obtain ⟨a, _, hf, eqf⟩ := f.compile c m h
  obtain ⟨b, _, hg, eqg⟩ := g.compile c m h
  let x := {f with last := a}
  let y := {g with last := b}
  have rows (t : ℕ) : ∃ p : ℕ × ℕ, t ≤ n →
      (x.At (cap t) p.1 ∧ x.price c m h p.1 = A t) ∧
      (y.At (cap t) p.2 ∧ y.price c m h p.2 = B t) := by
    by_cases ht : t ≤ n
    · obtain ⟨i, hi⟩ := (eqf _ _).mp (ok t ht).1
      obtain ⟨j, hj⟩ := (eqg _ _).mp (ok t ht).2
      exact ⟨(i, j), fun _ => ⟨hi, hj⟩⟩
    exact ⟨(0, 0), fun h => absurd h ht⟩
  obtain ⟨p, hp⟩ := Classical.axiomOfChoice rows
  apply switches (f := x) (g := y) hf hg hab n cap (fun t => (p t).1) (fun t => (p t).2)
    (fun t ht => ⟨(hp t ht).1.1, (hp t ht).2.1⟩) inc
  intro t ht
  have h₁ := hp t ht.le
  have h₂ := hp (t + 1) ht
  rw [h₁.1.2, h₁.2.2, h₂.1.2, h₂.2.2]
  exact flip t ht

def Run.gate (f : Run) := max f.a f.e

theorem Run.Minimum.active {A : ℕ} (hm : f.Minimum c m h R A) : f.gate ≤ R := by
  obtain ⟨ha, ⟨i, _, he, _⟩, _⟩ := hm
  have he' := (f.den_mono (Nat.zero_le i)).trans he
  exact max_le ha (by simpa [Run.den] using he')

theorem Run.Minimum.le {A B : ℕ} (ha : f.Minimum c m h R A) (hb : f.Minimum c m h R B) :
    A ≤ B := by
  obtain ⟨i, hi, he, eq⟩ := hb.2.1
  exact (ha.2.2 i hi he).trans_eq eq

/-- Inactive runs have infinite cost. Equal costs favor the first argument. -/
def Ahead (f g : Run) (c m : Vector4) (h : Fin 4 → ℕ) (R : ℤ) :=
  ∀ B, g.Minimum c m h R B → ∃ A, f.Minimum c m h R A ∧ A ≤ B

private lemma ahead_iff {A B : ℕ} (ha : f.Minimum c m h R A) (hb : g.Minimum c m h R B) :
    Ahead f g c m h R ↔ A ≤ B := by
  constructor
  · intro he
    obtain ⟨_, hm, ht⟩ := he B hb
    exact (ha.le hm).trans ht
  · exact fun he _ hm => ⟨A, ha, he.trans (hb.le hm)⟩

private lemma pick (f : Run) : ∃ u : ℤ → ℕ, ∀ R, f.gate ≤ R → f.At R (u R) := by
  apply Classical.axiomOfChoice (r := fun (R : ℤ) (i : ℕ) => f.gate ≤ R → f.At R i)
  intro R
  by_cases ht : f.gate ≤ R
  · obtain ⟨ha, he⟩ := max_le_iff.mp ht
    obtain ⟨i, hi⟩ := f.at_exists ha he
    exact ⟨i, fun _ => hi⟩
  exact ⟨0, fun h => absurd h ht⟩

/-- Include activation gates. At most sixteen contiguous comparison classes
suffice even if either or both runs begin inactive. -/
theorem partition (c m : Vector4) (h : Fin 4 → ℕ) (hab : g.a ≤ f.a) :
    ∃ q : ℤ → ℕ, Monotone q ∧ (∀ R, q R ≤ 15) ∧
      ∀ R S, q R = q S → (Ahead f g c m h R ↔ Ahead f g c m h S) := by
  obtain ⟨a, _, hf, eqf⟩ := f.compile c m h
  obtain ⟨b, _, hg, eqg⟩ := g.compile c m h
  let x := {f with last := a}
  let y := {g with last := b}
  obtain ⟨u, hu⟩ := pick x
  obtain ⟨v, hv⟩ := pick y
  change ∀ R, f.gate ≤ R → x.At R (u R) at hu
  change ∀ R, g.gate ≤ R → y.At R (v R) at hv
  let L := fun R => label c m h x y R (u R) (v R)
  let q := fun R => if g.gate ≤ R then (if f.gate ≤ R then 2 + L R else 1) else 0
  have full (R) (ha : f.gate ≤ R) (hb : g.gate ≤ R) :
      Ahead f g c m h R ↔ x.price c m h (u R) ≤ y.price c m h (v R) :=
    ahead_iff ((eqf _ _).mpr ⟨u R, hu R ha, rfl⟩) ((eqg _ _).mpr ⟨v R, hv R hb, rfl⟩)
  have absent (R) (hb : ¬g.gate ≤ R) : Ahead f g c m h R :=
    fun _ h => absurd h.active hb
  have behind (R) (ha : ¬f.gate ≤ R) (hb : g.gate ≤ R) : ¬ Ahead f g c m h R := by
    intro hw
    obtain ⟨_, hm, _⟩ := hw _ ((eqg _ _).mpr ⟨v R, hv R hb, rfl⟩)
    exact ha hm.active
  refine ⟨q, ?_, ?_, ?_⟩
  · intro R S hrs
    unfold q
    split_ifs <;> try omega
    exact Nat.add_le_add_left (label_mono hf hg hab hrs (hu _ (by omega))
      (hv _ (by omega)) (hu _ (by omega)) (hv _ (by omega))) _
  · intro R
    unfold q
    split_ifs <;> try omega
    have ht : L R ≤ 13 := label_bound (hu _ (by omega)) (hv _ (by omega))
    omega
  · intro R S eq
    unfold q at eq
    split_ifs at eq <;> try omega
    · rw [full R (by omega) (by omega), full S (by omega) (by omega)]
      exact same_label (R := R) (S := S) (Nat.add_left_cancel eq)
    · exact iff_of_false (behind R (by omega) (by omega)) (behind S (by omega) (by omega))
    · exact iff_of_true (absent R (by omega)) (absent S (by omega))

variable {n : ℕ} {runs : Fin n → Run} {x y : Fin n}

/-- Minimum product with ties decided by the first run in the list. -/
def Winner (runs : Fin n → Run) (c m : Vector4) (h : Fin 4 → ℕ) (R : ℤ) (x : Fin n) :=
  ∃ A, (runs x).Minimum c m h R A ∧
    ∀ y B, (runs y).Minimum c m h R B → A ≤ B ∧ (A = B → x ≤ y)

theorem winner_exists_iff :
    (∃ x, Winner runs c m h R x) ↔ ∃ x, (runs x).gate ≤ R := by
  constructor
  · rintro ⟨x, _, ha, _⟩
    exact ⟨x, ha.active⟩
  · rintro ⟨x, hx⟩
    obtain ⟨t, _, _, eq⟩ := (runs x).compile c m h
    obtain ⟨ha, he⟩ := max_le_iff.mp hx
    let r := {runs x with last := t}
    obtain ⟨i, hi⟩ := r.at_exists ha he
    have exists_price : ∃ p y, (runs y).Minimum c m h R p :=
      ⟨_, x, (eq _ _).mpr ⟨i, hi, rfl⟩⟩
    obtain ⟨P, hP, low⟩ := (measure id).wf.has_min
      {p : ℕ | ∃ y, (runs y).Minimum c m h R p} exists_price
    obtain ⟨y, hy, first⟩ := (measure Fin.val).wf.has_min
      {y | (runs y).Minimum c m h R P} hP
    refine ⟨y, P, hy, ?_⟩
    intro z B hb
    refine ⟨le_of_not_gt (low B ⟨z, hb⟩), ?_⟩
    rintro rfl
    exact le_of_not_gt (first z hb)

private lemma Winner.ahead (hx : Winner runs c m h R x) (y : Fin n) :
    Ahead (runs x) (runs y) c m h R := by
  obtain ⟨A, ha, best⟩ := hx
  exact fun B hb => ⟨A, ha, (best y B hb).1⟩

private lemma Winner.behind (hy : Winner runs c m h R y) (lt : x < y) :
    ¬ Ahead (runs x) (runs y) c m h R := by
  obtain ⟨B, hb, best⟩ := hy
  intro hed
  obtain ⟨A, ha, le⟩ := hed B hb
  obtain ⟨ge, eq⟩ := best x A ha
  exact lt.not_ge (eq (ge.antisymm le))

/-- For runs sorted by nonincreasing denominator step, one monotone label
of size at most 15 n² partitions all caps with attained winners. A family
with holes must first be split into contiguous feasible segments. -/
theorem winner_partition (c m : Vector4) (h : Fin 4 → ℕ)
    (ordered : Antitone fun i => (runs i).a) :
    ∃ Q : ℤ → ℕ, Monotone Q ∧ (∀ R, Q R ≤ 15 * n ^ 2) ∧
      ∀ R S x y, Q R = Q S → Winner runs c m h R x → Winner runs c m h S y → x = y := by
  have pair (p : Fin n × Fin n) : ∃ q : ℤ → ℕ, Monotone q ∧ (∀ R, q R ≤ 15) ∧
      (p.1 < p.2 → ∀ R S, q R = q S →
        (Ahead (runs p.1) (runs p.2) c m h R ↔ Ahead (runs p.1) (runs p.2) c m h S)) := by
    by_cases lt : p.1 < p.2
    · obtain ⟨q, hm, hb, he⟩ := partition c m h (ordered lt.le)
      exact ⟨q, hm, hb, fun _ => he⟩
    exact ⟨fun _ => 0, monotone_const, by simp, fun ht => absurd ht lt⟩
  obtain ⟨q, hq⟩ := Classical.axiomOfChoice pair
  let Q := fun R => ∑ p, q p R
  have hm {R S} (hrs : R ≤ S) (p) : q p R ≤ q p S := (hq p).1 hrs
  have heq {R S} (eq : Q R = Q S) (p) : q p R = q p S := by
    rcases le_total R S with hrs | hsr
    · exact (hm hrs p).eq_or_lt.resolve_right fun ht => eq.not_lt
        (Finset.sum_lt_sum (fun k _ => hm hrs k) ⟨p, Finset.mem_univ _, ht⟩)
    · exact ((hm hsr p).eq_or_lt.resolve_right fun ht => eq.symm.not_lt
        (Finset.sum_lt_sum (fun k _ => hm hsr k) ⟨p, Finset.mem_univ _, ht⟩)).symm
  refine ⟨Q, fun _ _ hrs => Finset.sum_le_sum fun p _ => hm hrs p, ?_, ?_⟩
  · intro R
    calc
      Q R ≤ ∑ _ : Fin n × Fin n, (15 : ℕ) := Finset.sum_le_sum fun p _ => (hq p).2.1 R
      _ = 15 * n ^ 2 := by simp [pow_two, mul_comm]
  · intro R S x y eq hx hy
    rcases lt_trichotomy x y with lt | he | gt
    · have he := (hq (x, y)).2.2 lt R S (heq eq _)
      exact absurd (he.mp (hx.ahead y)) (hy.behind lt)
    · exact he
    · have he := (hq (y, x)).2.2 gt R S (heq eq _)
      exact absurd (he.mpr (hy.ahead x)) (hx.behind gt)

/-- The number of actual winner changes is quadratic in the run count
even when the number of distinct optimum values is much larger. -/
theorem winner_switches (ordered : Antitone fun i => (runs i).a)
    (length : ℕ) (cap : ℕ → ℤ) (winner : ℕ → Fin n)
    (ok : ∀ t ≤ length, Winner runs c m h (cap t) (winner t))
    (inc : ∀ t < length, cap t ≤ cap (t + 1))
    (flip : ∀ t < length, winner t ≠ winner (t + 1)) : length ≤ 15 * n ^ 2 := by
  obtain ⟨Q, hm, hb, same⟩ := winner_partition c m h ordered
  have count (t) (ht : t ≤ length) : t ≤ Q (cap t) := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have hne : Q (cap t) ≠ Q (cap (t + 1)) :=
        fun eq => flip t ht (same _ _ _ _ eq (ok t (Nat.le_of_succ_le ht)) (ok _ ht))
      exact (ih (Nat.le_of_succ_le ht)).trans_lt (lt_of_le_of_ne (hm (inc t ht)) hne)
  exact (count length le_rfl).trans (hb _)

end Max.Arithmetic.FourLogCapIntervals
