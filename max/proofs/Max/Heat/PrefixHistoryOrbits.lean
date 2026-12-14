import Max.Heat.HarmonicLiftOrbit
import Max.Heat.PrefixHistory

/-!
# Representative probes in a physical history

For each uniform block, list just the all-zero extensions of its root, one
per possible depth. A fork includes its own root and retains all representatives
of both children in their physical positions.
-/

namespace Max.PrefixHistory.Trie

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftOrbit

set_option autoImplicit false

variable {n k : ℕ}

def probes : {n : ℕ} → Trie n → List Word
  | n, .uniform _ => (List.range (n+1)).map fun d => List.replicate d false
  | _, .fork l r => [] :: (l.probes.map (false :: ·) ++ r.probes.map (true :: ·))

theorem legal {s : Trie n} {p : Word} (h : p ∈ s.probes) : p.length ≤ n := by
  induction s generalizing p with
  | uniform v =>
    rw [probes, List.mem_map] at h
    obtain ⟨d, hd, rfl⟩ := h
    simpa using List.mem_range.mp hd
  | fork l r il ir =>
    simp only [probes, List.mem_cons, List.mem_append, List.mem_map] at h
    rcases h with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (il hq)
    exact Nat.succ_le_succ (ir hq)

/-- Refining a uniform block of height h adds exactly h representatives.
Bounding each such charge by n counts every fork once. -/
theorem probes_length (s : Trie n) :
    s.probes.length ≤ n + 1 + (s.nodes - 1) / 2 * n := by
  induction s with
  | uniform v => simp [probes, nodes]
  | @fork n l r il ir =>
    have pos (t : Trie n) : 0 < t.nodes := by cases t <;> simp [nodes]
    have lower : (l.nodes - 1) / 2 + (r.nodes - 1) / 2 + 1 ≤
        (1 + l.nodes + r.nodes - 1) / 2 := by
      have := pos l
      have := pos r
      omega
    have cost := Nat.mul_le_mul_right (n+1) lower
    rw [Nat.mul_succ, Nat.add_mul, Nat.add_mul, Nat.one_mul] at cost
    simp only [probes, List.length_cons, List.length_append, List.length_map, nodes]
    omega

theorem probes_replay (t : ℕ) (xs : List (Reading n)) :
    ((uniform t).replay xs).probes.length ≤ n + 1 + xs.length * n * n := by
  apply (probes_length _).trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  have bound := nodes_replay (uniform t) xs
  rw [nodes, Nat.mul_assoc] at bound
  omega

/-- Retain the full exterior state when moving a probe inside a subtree. -/
private theorem representative_in {m : ℕ} {w : Word → ℕ} (support : ∀ x, 0 < w x → x.length = m)
    (s : Trie n) (base : Word) (depth : base.length + n = m)
    (region : ∀ x, w (base ++ x) = s.weight x) (p : Word) (hp : p.length ≤ n) :
    ∃ q ∈ s.probes, q.length = p.length ∧ ∀ (k u : ℕ) (b : Prop),
      Wins cut k u (update cut w (base ++ p) b) ↔
        Wins cut k u (update cut w (base ++ q) b) := by
  induction s generalizing base p with
  | @uniform n v =>
    let q := List.replicate p.length false
    have size : q.length = p.length := List.length_replicate
    refine ⟨q, List.mem_map.mpr ⟨p.length, List.mem_range.mpr (by omega), rfl⟩,
      size, fun k u b => ?_⟩
    apply equivalent support _ (List.prefix_append base p) (List.prefix_append base q)
      (by simp [size])
    rintro _ _ hx hy ⟨x, rfl⟩ ⟨y, rfl⟩
    rw [List.length_append] at hx hy
    rw [region, region, weight, weight, if_pos (by omega), if_pos (by omega)]
  | @fork n l r il ir =>
    cases p with
    | nil => exact ⟨[], List.mem_cons_self, rfl, fun _ _ _ => Iff.rfl⟩
    | cons c p =>
      have len : (base ++ [c]).length + n = m := by simp; omega
      have room := Nat.le_of_succ_le_succ hp
      cases c
      · obtain ⟨q, hq, size, same⟩ := il (base ++ [false]) len
          (fun x => by simp [region, weight]) p room
        exact ⟨false :: q, List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_map_of_mem hq)), by simp [size], by simpa using same⟩
      obtain ⟨q, hq, size, same⟩ := ir (base ++ [true]) len
        (fun x => by simp [region, weight]) p room
      exact ⟨true :: q, List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_map_of_mem hq)), by simp [size], by simpa using same⟩

/-- The representative works for every budget, erasure count and reply. -/
theorem representative (s : Trie n) {p : Word} (hp : p.length ≤ n) :
    ∃ q ∈ s.probes, q.length = p.length ∧ ∀ (k u : ℕ) (b : Prop),
      Wins cut k u (update cut s.weight p b) ↔ Wins cut k u (update cut s.weight q b) := by
  simpa using representative_in s.support s [] (by simp) (fun _ => rfl) p hp

theorem winning_probe {s : Trie n} (live : ¬ Done s.weight)
    (win : Wins cut (k+1) 0 s.weight) :
    ∃ p ∈ s.probes, ∀ b : Bool, Wins cut k 0 (s.reply p b).weight := by
  obtain ⟨p, _, hp, _, _, _, next⟩ := nonconstant s.support live win
  obtain ⟨q, hq, _, same⟩ := representative s hp
  refine ⟨q, hq, fun b => ?_⟩
  rw [← s.physical (ask := cut) (q := q) (fun _ _ => Iff.rfl) b]
  exact (same k 0 _).mp (next _)

end Max.PrefixHistory.Trie
