import Max.Heat.PrefixHistoryRematch

/-! # Fixed maps between weighted prefix histories

A reference query only needs a physical representative on the image.
One orientation must work on the entire support, including the exterior. -/

namespace Max.PrefixHistory

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftOrbit HarmonicLiftRobust

set_option autoImplicit false

variable {n m l k u : ℕ} {a : Trie n} {b : Trie m} {c : Trie l}
  {f g : Word → Word}

/-- A physical prefix and the orientation of its replies. -/
structure Split where
  probe : Word
  flip : Bool

def Split.matches (s : Split) (q x y : Word) : Prop :=
  (decide (s.probe <+: x) ^^ s.flip) = decide (q <+: y)

instance (s : Split) (q x y : Word) : Decidable (s.matches q x y) := by
  unfold Split.matches
  infer_instance

/-- The exact row checked by the native verifier. -/
def Split.valid (s : Split) (q x y : Word) (v w : ℕ) : Prop :=
  s.probe.length ≤ x.length ∧ q.length ≤ y.length ∧ 0 < v ∧ v ≤ w ∧ s.matches q x y

instance (s : Split) (q x y : Word) (v w : ℕ) : Decidable (s.valid q x y v w) := by
  unfold Split.valid
  infer_instance

structure Embeds (a : Trie n) (b : Trie m) (f : Word → Word) : Prop where
  injective : Set.InjOn f {x | 0 < a.weight x}
  bound : ∀ x, a.weight x ≤ b.weight (f x)
  pull : ∀ q, ∃ s : Split, s.probe.length ≤ n ∧
    ∀ x, 0 < a.weight x → s.matches q x (f x)

namespace Embeds

theorem transport (ab : Embeds a b f) (win : Wins cut k u b.weight) :
    Wins cut k u a.weight := by
  refine simulate f ab.injective ab.bound ?_ win
  intro q
  obtain ⟨s, _, same⟩ := ab.pull q
  refine ⟨s.probe, fun r => if s.flip then ¬r else r, fun x hx => ?_⟩
  have eq := same x hx
  unfold Split.matches at eq
  unfold cut
  cases h : s.flip <;> by_cases hit : s.probe <+: x <;> by_cases ref : q <+: f x <;>
    simp [h, hit, ref] at eq ⊢

theorem rematch (ab : Embeds a b f) (h : ℕ) : Rematch h a b :=
  Rematch.iff_wins.mpr fun _ _ => ab.transport

/-- Every physical output must map to the reference survivor. The
reference may still have a survivor on an impossible physical history. -/
theorem decode (ab : Embeds a b f) (stop : Done b.weight) {x : Word}
    (found : a.decode ((ab.rematch 0).terminal stop) = some x) :
    b.decode stop = some (f x) :=
  (Trie.decode_some stop _).mpr (((ab.rematch 0).decode stop x).mp found |>.trans_le (ab.bound x))

theorem trans (ab : Embeds a b f) (bc : Embeds b c g) : Embeds a c (g ∘ f) := by
  have live (x) (hx : 0 < a.weight x) := hx.trans_le (ab.bound x)
  refine ⟨fun x hx y hy eq => ab.injective hx hy (bc.injective (live x hx) (live y hy) eq),
    fun x => (ab.bound x).trans (bc.bound _), ?_⟩
  intro q
  obtain ⟨t, _, right⟩ := bc.pull q
  obtain ⟨s, len, left⟩ := ab.pull t.probe
  refine ⟨⟨s.probe, s.flip ^^ t.flip⟩, len, fun x hx => ?_⟩
  simp only [Split.matches, Function.comp_apply, ← Bool.xor_assoc]
  rw [show _ = decide (t.probe <+: f x) from left x hx]
  exact right _ (live x hx)

/-- The original map also works after either reply. -/
theorem reply (ab : Embeds a b f) {s : Split} {q : Word}
    (same : ∀ x, 0 < a.weight x → s.matches q x (f x)) (r : Bool) :
    Embeds (a.reply s.probe r) (b.reply q (r ^^ s.flip)) f := by
  have live (x) (hx : 0 < (a.reply s.probe r).weight x) : 0 < a.weight x := by
    rw [Trie.weight_reply] at hx
    split at hx <;> omega
  refine ⟨ab.injective.mono (fun x hx => live x hx), ?_, ?_⟩
  · intro x
    rw [Trie.weight_reply, Trie.weight_reply]
    by_cases hx : 0 < a.weight x
    · have eq := same x hx
      unfold Split.matches at eq
      simp only [← eq, Bool.xor_left_inj]
      split
      · exact ab.bound _
      exact Nat.sub_le_sub_right (ab.bound _) _
    simp [Nat.eq_zero_of_not_pos hx]
  intro p
  obtain ⟨t, len, matchAll⟩ := ab.pull p
  exact ⟨t, len, fun x hx => matchAll x (live x hx)⟩

/-- Shared ancestors need just one whole-support scan. -/
def probes (xs : List Word) (f : Word → Word) : List Word :=
  (Std.TreeSet.ofList (xs.flatMap fun x => (f x).inits)).toList

theorem mem_probes (xs : List Word) (q : Word) :
    q ∈ probes xs f ↔ ∃ x ∈ xs, q <+: f x := by
  simp only [probes, Std.TreeSet.mem_toList, Std.TreeSet.mem_ofList, List.contains_iff_mem,
    List.mem_flatMap, List.mem_inits]

/-- Check explicit live words without enumerating the ambient cube.
Only prefixes of images need a proposed translation. -/
def check (a : Trie n) (b : Trie m) (xs : List Word) (f : Word → Word)
    (route : Word → Split) : Bool :=
  decide (xs.Nodup ∧ xs.length = a.volume 0 ∧ (xs.map f).Nodup ∧
    ∀ q ∈ probes xs f, ∀ y ∈ xs,
      (route q).valid q y (f y) (a.weight y) (b.weight (f y)))

private theorem count (a : Trie n) :
    ((words n).filter (fun x => 0 < a.weight x)).card = a.volume 0 := by
  rw [Trie.volume_eq, Finset.card_filter]
  simp [PrefixExchange.ball]

/-- The witness need not supply any instructions outside the image. -/
def recover (xs : List Word) (f : Word → Word) (route : Word → Split) (q : Word) : Split :=
  if ∃ x ∈ xs, q <+: f x then route q else ⟨[], true⟩

/-- Keep the same executable route even after the mapped support shrinks. -/
structure Realizes (a : Trie n) (b : Trie m) (f : Word → Word) (route : Word → Split) : Prop where
  injective : Set.InjOn f {x | 0 < a.weight x}
  bound : ∀ x, a.weight x ≤ b.weight (f x)
  legal : ∀ q, (route q).probe.length ≤ n
  agrees : ∀ q x, 0 < a.weight x → (route q).matches q x (f x)

variable {route : Word → Split} {xs : List Word}

theorem Realizes.embedding (h : Realizes a b f route) : Embeds a b f :=
  ⟨h.injective, h.bound, fun q => ⟨route q, h.legal q, h.agrees q⟩⟩

theorem Realizes.step (h : Realizes a b f route) (q : Word) (r : Bool) :
    Realizes (a.reply (route q).probe r) (b.reply q (r ^^ (route q).flip)) f route := by
  have ab := h.embedding.reply (h.agrees q) r
  refine ⟨ab.injective, ab.bound, h.legal, fun p x hx => h.agrees p x ?_⟩
  rw [Trie.weight_reply] at hx
  split at hx <;> omega

theorem checked (ok : check a b xs f route = true) :
    Realizes a b f (recover xs f route) := by
  obtain ⟨unique, size, images, rows⟩ := of_decide_eq_true ok
  have base (x) (hx : x ∈ xs) :=
    rows [] ((mem_probes ..).mpr ⟨x, hx, List.nil_prefix⟩) x hx
  have full : xs.toFinset = (words n).filter (fun x => 0 < a.weight x) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      have pos := (base x (List.mem_toFinset.mp hx)).2.2.1
      exact Finset.mem_filter.mpr ⟨mem_words.mpr (a.support x pos), pos⟩
    rw [List.toFinset_card_of_nodup unique, size, count]
  have mem (x) (hx : 0 < a.weight x) : x ∈ xs := by
    rw [← List.mem_toFinset, full]
    exact Finset.mem_filter.mpr ⟨mem_words.mpr (a.support x hx), hx⟩
  have valid (q : Word) :
      (recover xs f route q).probe.length ≤ n ∧
      ∀ x, 0 < a.weight x → (recover xs f route q).matches q x (f x) := by
    unfold recover
    split
    · next hit =>
        obtain ⟨x, hx, hq⟩ := hit
        have all := rows q ((mem_probes ..).mpr ⟨x, hx, hq⟩)
        exact ⟨(all x hx).1.trans_eq (a.support x (base x hx).2.2.1),
          fun y hy => (all y (mem y hy)).2.2.2.2⟩
    next miss =>
      refine ⟨Nat.zero_le _, fun x hx => ?_⟩
      have off : ¬q <+: f x := fun h => miss ⟨x, mem x hx, h⟩
      simp [Split.matches, off]
  refine ⟨fun x hx y hy => (List.nodup_map_iff_inj_on unique).mp images x (mem x hx)
    y (mem y hy), ?_, fun q => (valid q).1, fun q => (valid q).2⟩
  intro x
  by_cases hx : 0 < a.weight x
  · exact (base x (mem x hx)).2.2.2.1
  exact (Nat.le_of_not_gt hx).trans (Nat.zero_le _)

theorem iff_check : Embeds a b f ↔ ∃ xs route, check a b xs f route = true := by
  refine ⟨fun ab => ?_, fun ⟨_, _, ok⟩ => (checked ok).embedding⟩
  let xs := ((words n).filter (fun x => 0 < a.weight x)).toList
  have pos (x) (hx : x ∈ xs) := (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
  choose route legal same using ab.pull
  have unique : xs.Nodup := Finset.nodup_toList _
  refine ⟨xs, route, decide_eq_true ⟨unique, by simp [xs, count],
    (List.nodup_map_iff_inj_on unique).mpr (fun x hx y hy => ab.injective (pos x hx) (pos y hy)),
    fun q hq y hy => ?_⟩⟩
  obtain ⟨x, hx, hit⟩ := (mem_probes ..).mp hq
  have len (z) (hz : z ∈ xs) := b.support (f z) ((pos z hz).trans_le (ab.bound z))
  exact ⟨(legal q).trans_eq (a.support y (pos y hy)).symm,
    hit.length_le.trans_eq ((len x hx).trans (len y hy).symm),
    pos y hy, ab.bound y, same q y (pos y hy)⟩

end Embeds
end Max.PrefixHistory
