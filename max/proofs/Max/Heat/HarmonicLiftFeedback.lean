import Max.Heat.HarmonicLiftBatches
import Max.Heat.HarmonicLiftExterior

/-! Feedback saves exponentially many experiments for a divider with two free ports.
With only Y free, an adversary can keep answering no until one ladder remains. -/

namespace Max.BatchedProbes

set_option autoImplicit false

variable {A Q : Type*} {ask : Q → A → Prop} {s : Set A} {ks : List ℕ}

private theorem trivial_budget (small : s.Subsingleton) : Solves ask ks s := by
  induction ks generalizing s with
  | nil => exact small
  | cons k ks ih => exact ⟨∅, Nat.zero_le _, fun _ sub _ => ih (small.anti sub)⟩

/-- Singleton probes have the same worst-case cost for every batching schedule. -/
theorem singleton_budget {a : Finset A}
    (unique : ∀ q, {x ∈ (a : Set A) | ask q x}.Subsingleton)
    (cover : ∀ x ∈ a, ∃ q, ask q x) :
    Solves ask ks ↑a ↔ a.card ≤ ks.sum + 1 := by
  classical
  induction ks generalizing a with
  | nil =>
    rw [Solves, List.sum_nil, zero_add, Finset.card_le_one_iff]
    exact ⟨fun h _ _ hx hy => h hx hy, fun h _ hx _ hy => h hx hy⟩
  | cons k ks ih =>
    rw [List.sum_cons]
    constructor
    · rintro ⟨b, cost, more⟩
      let hit := fun q => a.filter (ask q)
      let yes := b.biUnion hit
      have le : yes.card ≤ b.card := by
        refine Finset.card_biUnion_le.trans ?_
        have one (q : Q) (_ : q ∈ b) : (hit q).card ≤ 1 :=
          Finset.card_le_one_iff.mpr fun hx hy =>
            unique q (Finset.mem_filter.mp hx) (Finset.mem_filter.mp hy)
        simpa using b.sum_le_card_nsmul (fun q => (hit q).card) 1 one
      have sub : yes ⊆ a := Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset ..
      have no := more ↑(a \ yes) (Finset.coe_subset.mpr Finset.sdiff_subset) (by
        intro q hq x hx _ _ ax
        obtain ⟨ha, hn⟩ := Finset.mem_sdiff.mp hx
        exact (hn (Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨ha, ax⟩⟩)).elim)
      have bound := (ih (a := a \ yes) (fun q => (unique q).anti fun _ h =>
        ⟨Finset.sdiff_subset h.1, h.2⟩) (fun x hx => cover x (Finset.sdiff_subset hx))).mp no
      rw [Finset.card_sdiff_of_subset sub] at bound
      omega
    · intro budget
      obtain ⟨u, sub, card⟩ := Finset.exists_subset_card_eq (min_le_right k a.card)
      by_cases empty : IsEmpty Q
      · exact trivial_budget (fun x hx => (empty.false (cover x hx).choose).elim)
      haveI := not_isEmpty_iff.mp empty
      choose! probe ok using cover
      refine ⟨u.image probe, Finset.card_image_le.trans (card.le.trans (min_le_left ..)), ?_⟩
      intro t ta same
      let r := a.filter (· ∈ t)
      have eq : t = ↑r := by ext x; simp [r]; exact @ta x
      by_cases any : ∃ x ∈ t, x ∈ u
      · obtain ⟨x, hx, hu⟩ := any
        have ha := ok x (ta hx)
        have all (y) (hy : y ∈ t) := same (probe x) (Finset.mem_image_of_mem _ hu) x hx y hy ha
        exact trivial_budget fun y hy z hz =>
          unique (probe x) ⟨ta hy, all y hy⟩ ⟨ta hz, all z hz⟩
      have small : r ⊆ a \ u := by
        intro x hx
        obtain ⟨ha, ht⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_sdiff.mpr ⟨ha, fun h => any ⟨x, ht, h⟩⟩
      rw [eq]
      apply (ih (fun q => (unique q).anti fun _ h => ⟨(Finset.mem_filter.mp h.1).1, h.2⟩)
        (fun x hx => ⟨probe x, ok x (Finset.mem_filter.mp hx).1⟩)).mpr
      apply (Finset.card_le_card small).trans
      rw [Finset.card_sdiff_of_subset sub]
      omega

end Max.BatchedProbes

namespace Max.HarmonicLiftFeedback

open HarmonicLiftBatches HarmonicLiftExterior HarmonicLiftSeparation BatchedProbes

set_option autoImplicit false

def twoEdge (q : {p : ℤ × ℤ // 0 < p.1 ∧ 0 < p.2}) (w : Word) : Prop :=
  ExteriorLift w q.val.1 q.val.2

theorem fixed_port (n : ℕ) (ks : List ℕ) :
    Solves twoEdge ks {w | w.length = n} ↔ 2^n ≤ ks.sum + 1 := by
  let a := Finset.univ.image (List.ofFn (α := Bool) (n := n))
  have words : {w : Word | w.length = n} = ↑a := by
    ext w
    simp only [Set.mem_setOf_eq, Finset.mem_coe, a, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro h
      subst n
      exact ⟨w.get, List.ofFn_get _⟩
    · rintro ⟨f, rfl⟩
      exact List.length_ofFn
  have len (w : Word) (hw : w ∈ a) : w.length = n := by
    change w ∈ (a : Set Word) at hw
    rwa [← words] at hw
  have size : a.card = 2^n := by
    rw [Finset.card_image_of_injective _ List.ofFn_injective, Finset.card_univ,
      Fintype.card_pi_const, Fintype.card_bool]
  rw [words, ← size]
  apply singleton_budget
  · intro q x hx y hy
    exact exterior_unique q.property.1 q.property.2 ((len x hx.1).trans (len y hy.1).symm) hx.2 hy.2
  · intro x _
    obtain ⟨g, h, hg, hh, _, test⟩ := exterior_selects x
    exact ⟨⟨(g, h), hg, hh⟩, (test x rfl).mpr rfl⟩

theorem free_ports (n : ℕ) (ks : List ℕ) :
    Solves Lift ks {w | w.length = n} ↔ n ≤ bits ks :=
  exact_budget (divider_drive n) (divider_selects n) ks

/-- Restricting every conductance to 4n+6 bits costs no extra experiments. -/
theorem bounded_ports (n : ℕ) (ks : List ℕ) :
    Solves (fun (d : {d : Divider // d.source < 2^(4*n+6) ∧ d.sink < 2^(4*n+6) ∧
      d.shunt < 2^(4*n+6)}) => Lift d.val) ks {w | w.length = n} ↔ n ≤ bits ks := by
  refine exact_budget (fun d => divider_drive n d.val) ?_ ks
  intro p hp
  obtain ⟨d, hs, hk, hy, test⟩ := bounded_divider_selects n p hp
  exact ⟨⟨d, hs, hk, hy⟩, test⟩

end Max.HarmonicLiftFeedback
