import Max.Heat.HarmonicLiftDesignConverse
import Max.Heat.HarmonicLiftMixed

/-!
# Critical localization for fragmented one-lie states

At height plus one, a winning first probe must be constant on the least
common ancestor of the heavy leaves, provided it lies strictly below the
root. A probe splitting that ancestor misses some heavy leaf. Rejection
keeps that leaf heavy alongside the entire opposite half of the tree.
-/

namespace Max.HarmonicLiftLocalization

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftDesign
open scoped Classical

set_option autoImplicit false

variable {Q : Type*} {ask : Q → Word → Prop} {n : ℕ} {p : Word} {w : Word → ℕ}

/-- The longest common prefix of the nonempty set of heavy leaves. -/
structure HeavyLCA (p : Word) (w : Word → ℕ) : Prop where
  nonempty : ∃ x, 1 < w x
  common : ∀ x, 1 < w x → p <+: x
  longest : ∀ c : Word, (∀ x, 1 < w x → c <+: x) → c <+: p

/-- Restriction keeps the original words, hence also the original probes. -/
noncomputable def restrict (p : Word) (w : Word → ℕ) (x : Word) : ℕ :=
  if p <+: x then w x else 0

/-- Even a probe hitting only truthful leaves inside the ancestor must
be excluded if its rejection is to fit in the remaining height. -/
theorem constant_of_rejection (model : Represented ask n)
    (full : ∀ x, 0 < w x ↔ x.length = n) (proper : 0 < p.length)
    (lca : HeavyLCA p w) {q : Q} (no : Wins ask n 0 (update ask w q False)) :
    ∃ b : Prop, ∀ x : Word, x.length = n → p <+: x → ask q x = b := by
  by_cases hit : ∃ x : Word, x.length = n ∧ p <+: x ∧ ask q x
  case neg => exact ⟨False, fun x lx px => eq_false fun h => hit ⟨x, lx, px, h⟩⟩
  obtain ⟨x, lx, px, yes⟩ := hit
  obtain ⟨c, _, region⟩ := positive_eq_region model q ⟨x, lx, yes⟩
  have test (y : Word) (ly : y.length = n) : ask q y ↔ c <+: y := by
    have eq := Set.ext_iff.mp region y
    simpa [positive, PrefixDesign.Design.region, ly, List.prefix_iff_eq_take, eq_comm] using eq
  by_cases above : c <+: p
  · exact ⟨True, fun y ly py => eq_true ((test y ly).mpr (above.trans py))⟩
  have below := (List.prefix_or_prefix_of_prefix ((test x lx).mp yes) px).resolve_left above
  have missed : ¬ ∀ z, 1 < w z → c <+: z := fun all => above (lca.longest c all)
  push Not at missed
  obtain ⟨z, fresh, outside⟩ := missed
  have lz := (full z).mp (by omega)
  have miss := (test z lz).not.mpr outside
  have pos : 0 < n := proper.trans_le (px.length_le.trans_eq lx)
  have same {y : Word} (py : p <+: y) : y.take 1 = p.take 1 := by
    obtain ⟨u, rfl⟩ := py
    exact List.take_append_of_le_length proper
  have live (y) (hy : y ∈ extensions [] n) (opp : y.take 1 ≠ z.take 1) :
      0 < update ask w q False y := by
    rw [extensions_nil] at hy
    have out : ¬ask q y := fun h =>
      opp ((same (below.trans ((test y hy).mp h))).trans (same (lca.common z fresh)).symm)
    simpa [update, out] using (full y).mpr hy
  have keep (y) (hy : y ∈ extensions z 0) : 1 < update ask w q False y := by
    obtain ⟨u, hu, rfl⟩ := hy
    simpa [List.length_eq_zero_iff.mp hu, update, miss] using fresh
  have bound := (HarmonicLiftMixed.necessary_opposite model (by simp : [].length + n = n)
    (show z.length + 0 = n from lz) List.nil_prefix pos live keep no).1
  omega

/-- For full support and a proper heavy ancestor, the critical budget
is feasible exactly when its restriction fits after one probe. -/
theorem critical (model : Represented ask n) (sel : Selects ask n)
    (cap : ∀ x, w x ≤ 2) (full : ∀ x, 0 < w x ↔ x.length = n)
    (proper : 0 < p.length) (lca : HeavyLCA p w) :
    Wins ask (n+1) 0 w ↔ Wins ask n 0 (restrict p w) := by
  constructor
  · rintro (stop | ⟨q, _, next⟩)
    · apply (done (ask := ask) (k := n) (u := 0) stop).weaken
      intro x
      by_cases inside : p <+: x <;> simp [restrict, inside]
    obtain ⟨b, same⟩ := constant_of_rejection model full proper lca (next False)
    apply (next b).weaken
    intro x
    by_cases live : 0 < w x
    · by_cases inside : p <+: x
      · simp [restrict, inside, update, same x ((full x).mp live) inside]
      simp [restrict, inside]
    simp [restrict, Nat.eq_zero_of_not_pos live]
  intro win
  obtain ⟨z, hz⟩ := lca.nonempty
  have len := (lca.common z hz).length_le.trans_eq ((full z).mp (by omega))
  obtain ⟨q, test⟩ := sel p len
  apply confirm (t := 1) q cap _ le_rfl
  · intro v sub hit
    apply win.weaken
    intro x
    by_cases live : 0 < v x
    · have lx := (full x).mp (live.trans_le (sub x))
      have inside := List.prefix_iff_eq_take.mpr ((test x lx).mp (hit x live)).symm
      simpa [restrict, inside] using sub x
    simp [Nat.eq_zero_of_not_pos live]
  · intro v sub small
    apply HarmonicLiftOneLie.clean sel (p := []) (by simp) small
    intro x hx
    rw [extensions_nil]
    exact (full x).mp (hx.trans_le (sub x))
  intro x miss
  by_contra! heavy
  have lx := (full x).mp (by omega)
  exact miss ((test x lx).mpr (List.prefix_iff_eq_take.mp (lca.common x heavy)).symm)

end Max.HarmonicLiftLocalization
