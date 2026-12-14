import Max.Heat.HarmonicLiftAdaptive

/-!
# Three survivors in adaptive search

On at most three candidates every binary probe is a singleton probe
after a possible exchange of its answer labels. The resulting weight
bound applies even when the strategy also has to handle other candidates.
-/

namespace Max.HarmonicLiftThreeSurvivors

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftRobust
open scoped Classical

set_option autoImplicit false

variable {A Q : Type*} {k u t n : ℕ}

section Binary

variable {ask : Q → A → Prop} {w : A → ℕ} {s : Finset A}

/-- Exchange the answer labels of probes that hit more than one member of s. -/
private def orient (s : Finset A) (ask : Q → A → Prop) (q : Q) (x : A) : Prop :=
  if 1 < (s.filter (ask q)).card then ¬ask q x else ask q x

private theorem relabel (s : Finset A) (win : Wins ask k 0 w) :
    Wins (orient s ask) k 0 w := by
  induction k generalizing w with
  | zero => exact win
  | succ k ih =>
    rcases win with stop | ⟨q, _, more⟩
    · exact done stop
    apply step q
    intro b
    apply ih
    by_cases flip : 1 < (s.filter (ask q)).card
    · have eq : update (orient s ask) w q b = update ask w q (¬b) := by
        funext x
        by_cases hit : ask q x <;> simp [update, orient, flip, hit]
      rw [eq]
      exact more _
    have eq : update (orient s ask) w q b = update ask w q b := by
      funext x
      simp [update, orient, flip]
    rw [eq]
    exact more _

private theorem active (many : 1 < s.card) (pos : ∀ x ∈ s, 0 < w x) : ¬Done w := by
  obtain ⟨x, hx, y, hy, ne⟩ := Finset.one_lt_card.mp many
  exact fun stop => ne (stop (pos x hx) (pos y hy))

/-- A pair or triple of live candidates forces its total weight minus one,
plus every erasure, even with arbitrary binary questions. -/
theorem small_necessary (many : 1 < s.card) (few : s.card ≤ 3)
    (pos : ∀ x ∈ s, 0 < w x) (win : Wins ask k u w) :
    (∑ x ∈ s, w x) + u ≤ k + 1 := by
  have unique (q : Q) : {x ∈ (s : Set A) | orient s ask q x}.Subsingleton := by
    have size : (s.filter (orient s ask q)).card ≤ 1 := by
      have split := s.card_filter_add_card_filter_not (ask q)
      by_cases flip : 1 < (s.filter (ask q)).card
      · simp only [orient, if_pos flip]
        omega
      simp only [orient, if_neg flip]
      exact Nat.le_of_not_gt flip
    exact fun _ hx _ hy =>
      Finset.card_le_one_iff.mp size (Finset.mem_filter.mpr hx) (Finset.mem_filter.mpr hy)
  obtain ⟨le, clean⟩ := win.strip (active many pos)
  have cost := singleton_necessary unique many pos (relabel s clean)
  omega

/-- The three words can have unequal allowances and need not exhaust the state. -/
theorem three_necessary {x y z : A} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (px : 0 < w x) (py : 0 < w y) (pz : 0 < w z) (win : Wins ask k u w) :
    w x + w y + w z + u ≤ k + 1 := by
  have size : ({x, y, z} : Finset A).card = 3 :=
    Finset.card_eq_three.mpr ⟨x, y, z, xy, xz, yz, rfl⟩
  have pos : ∀ a ∈ ({x, y, z} : Finset A), 0 < w a := by
    simp [px, py, pz]
  simpa [xy, xz, yz, add_assoc] using small_necessary (by omega) size.le pos win

/-- Each of the first d answers can preserve the full allowance on at
least half the retained candidates. Three such survivors suffice. -/
theorem survivors {d : ℕ} (size : 3 * 2^d ≤ s.card) (fresh : ∀ x ∈ s, t < w x)
    (win : Wins ask k u w) : d + 3*t + 2 + u ≤ k := by
  induction d generalizing k s w with
  | zero =>
    simp only [pow_zero, mul_one] at size
    obtain ⟨a, sub, card⟩ := Finset.exists_subset_card_eq size
    obtain ⟨x, y, z, xy, xz, yz, rfl⟩ := Finset.card_eq_three.mp card
    have px := fresh x (sub (by simp))
    have py := fresh y (sub (by simp))
    have pz := fresh z (sub (by simp))
    have cost := three_necessary xy xz yz (by omega) (by omega) (by omega) win
    omega
  | succ d ih =>
    rw [Nat.pow_succ, ← mul_assoc] at size
    have enough : 0 < 2^d := Nat.pow_pos (by decide)
    have live := active (s := s) (by omega) (w := w) fun x hx =>
      Nat.zero_lt_of_lt (fresh x hx)
    cases k with
    | zero => exact (live win).elim
    | succ k =>
      obtain ⟨q, _, more⟩ := Or.resolve_left win live
      have split := s.card_filter_add_card_filter_not (ask q)
      by_cases yes : 3 * 2^d ≤ (s.filter (ask q)).card
      · have bound := ih yes (fun x hx => by
          obtain ⟨mem, hit⟩ := Finset.mem_filter.mp hx
          simpa [update, hit] using fresh x mem) (more True)
        omega
      have no : 3 * 2^d ≤ (s.filter fun x => ¬ask q x).card := by omega
      have bound := ih no (fun x hx => by
        obtain ⟨mem, miss⟩ := Finset.mem_filter.mp hx
        simpa [update, miss] using fresh x mem) (more False)
      omega

end Binary

variable {ask : Q → Word → Prop} {w : Word → ℕ}

private theorem sufficient {s : Finset Word} (sel : Selects ask n) (sub : s ⊆ words n)
    (support : ∀ a, 0 < w a → a ∈ s) (le : u ≤ k) (cost : (∑ a ∈ s, w a) + u ≤ k + 1) :
    Wins ask k u w := by
  have sep (x) (hx : x ∈ s) (y) (hy : y ∈ s) (ne : x ≠ y) : ∃ q, ask q x ≠ ask q y := by
    obtain ⟨q, test⟩ := singletons sel x (sub hx)
    exact ⟨q, fun eq => ne ((test y (sub hy)).mp (eq.mp ((test x (sub hx)).mpr rfl))).symm⟩
  have clean := AdaptiveProbes.sufficient (k := k-u) sep support (by omega)
  simpa only [Nat.sub_add_cancel le] using clean.retry u

/-- For exactly three live words of the given length the bound is attained
by singleton probes, independently of the positions of the words. -/
theorem three_iff {x y z : Word} (sel : Selects ask n)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (px : 0 < w x) (py : 0 < w y) (pz : 0 < w z)
    (len : ∀ a, 0 < w a → a.length = n)
    (support : ∀ a, 0 < w a → a ∈ ({x, y, z} : Finset Word)) :
    Wins ask k u w ↔ w x + w y + w z + u ≤ k + 1 := by
  refine ⟨three_necessary xy xz yz px py pz, fun cost => ?_⟩
  apply sufficient sel _ support (by omega)
  · simpa [xy, xz, yz, add_assoc] using cost
  simp [Finset.insert_subset_iff, mem_words, len x px, len y py, len z pz]

/-- The uniform lower bound has no restriction on the available questions. -/
theorem necessary (hn : 2 ≤ n) (win : Sequential ask {x | x.length = n} k u t) :
    n + 3*t + u ≤ k := by
  have size : 3 * 2^(n-2) ≤ (words n).card := by
    rw [words_card, show 2^n = 2^2 * 2^(n-2) by rw [← pow_add, Nat.add_sub_of_le hn]]
    exact Nat.mul_le_mul_right _ (by decide)
  have fresh : ∀ x ∈ words n, t < initial {x : Word | x.length = n} t x := by
    intro x hx
    simp [initial, mem_words.mp hx]
  have cost := survivors size fresh win
  omega

/-- At one bit the two live candidates cost only one plus twice the
lie allowance. Thus every positive allowance violates the extension of
the three-survivor bound to height one. -/
theorem one_iff (sel : Selects ask 1) :
    Sequential ask {x | x.length = 1} k u t ↔ 1 + 2*t + u ≤ k := by
  rw [← words_eq, Sequential]
  have size : (words 1).card = 2 := words_card 1
  have pos (x) (hx : x ∈ words 1) : 0 < initial (words 1 : Set Word) t x := by
    simp [initial, hx]
  have total : ∑ x ∈ words 1, initial (words 1 : Set Word) t x = 2 * (t+1) := by
    rw [← size]
    exact Finset.sum_const_nat fun x hx => by simp [initial, hx]
  constructor
  · intro win
    have cost := small_necessary (by omega) (by omega) pos win
    omega
  intro cost
  apply sufficient sel (Finset.Subset.refl (words 1)) _ (by omega) (by rw [total]; omega)
  intro x hx
  by_contra no
  simp [initial, no] at hx

/-- The two separate budgets are attainable when the first block is
truthful and only the last digit can receive false answers. -/
theorem separate_budgets (n t : ℕ) :
    Sequential mixed {x | x.length = n-1} (n-1) 0 0 ∧
      Sequential mixed {x | x.length = 1} (1 + 2*t) 0 t := by
  exact ⟨HarmonicLiftAdaptive.mixed_drives (r := n-1) (b := 1) (by simp) (by simp),
    (one_iff (mixed_selects 1)).mpr le_rfl⟩

/-- If lies may occur anywhere, combining the separate budgets requires
at least t additional probes, even with unrestricted binary tests. -/
theorem seam_necessary {seam : ℕ} (hn : 2 ≤ n)
    (win : Sequential ask {x | x.length = n} ((n-1) + (1 + 2*t) + seam) 0 t) :
    t ≤ seam := by
  have cost := necessary hn win
  omega

/-- Four unit weights already refute the sum-minus-one formula.
The four length-two words require exactly two questions. -/
theorem four_counterexample :
    let w := initial {x : Word | x.length = 2} 0
    (words 2).card = 4 ∧ (∀ x ∈ words 2, w x = 1) ∧
      ∀ k, Wins mixed k 0 w ↔ 2 ≤ k := by
  refine ⟨words_card 2, fun x hx => ?_, fun k => ⟨fun win => ?_, fun cost => ?_⟩⟩
  · simp [initial, mem_words.mp hx]
  · exact necessary (by decide) win
  exact HarmonicLiftAdaptive.mixed_drives (r := 1) (b := 2) (by decide) cost

end Max.HarmonicLiftThreeSurvivors
