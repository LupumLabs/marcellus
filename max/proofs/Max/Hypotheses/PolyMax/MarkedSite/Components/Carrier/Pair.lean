import Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier.Code

/-! # Two contacts suffice when the site lifts span five dimensions

Take the first two contacts through a marker i. If they do not
determine the equation, their sum T has dimension at most four.
Choose another marker j outside T. Of two distinct contacts through
j at least one omits i. Its intersection with at least one of the
first two contacts has dimension at most one.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier

open Module Set

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {p : ι → Space} {i j : ι} {h : Form}

theorem block_le (p : ι → Space) (i j k : ι) : finrank ℝ (block p i j k) ≤ 3 := by
  classical
  let v := ![site (p i),site (p j),site (p k)]
  have eq : range v = {site (p i),site (p j),site (p k)} := by
    ext w
    simp [v]; tauto
  rw [block,← eq]
  apply (finrank_span_le_card _).trans
  rw [Set.toFinset_card]
  simpa using Fintype.card_range_le v

/-- Two contacts and the rank condition certifying uniqueness. -/
structure Pair (p : ι → Space) (i j : ι) (a : Fin 4 → ι) (h : Form) : Prop where
  fst : h ∈ block p i (a 0) (a 1)
  snd : h ∈ block p j (a 2) (a 3)
  small : finrank ℝ (block p i (a 0) (a 1) ⊓ block p j (a 2) (a 3) : Submodule ℝ Form) ≤ 1

theorem Pair.scale {v : Form} {a : Fin 4 → ι} (a₁ : Pair p i j a h) (a₂ : Pair p i j a v)
    (hn : h ≠ 0) (vn : v ≠ 0) : ∃ t : ℝ, t ≠ 0 ∧ h = t • v :=
  scale_of_rank a₁.small ⟨a₁.fst,a₁.snd⟩ ⟨a₂.fst,a₂.snd⟩ hn vn

private theorem small_side {A B C : Submodule ℝ Form} {x y : Form}
    (two : finrank ℝ (A ⊓ B : Submodule ℝ Form) ≤ 2) (three : finrank ℝ C ≤ 3)
    (hit : x ∈ A ⊓ B) (miss : x ∉ C) (out : y ∉ A ⊔ B) (mem : y ∈ C) :
    finrank ℝ (A ⊓ C : Submodule ℝ Form) ≤ 1 ∨
    finrank ℝ (B ⊓ C : Submodule ℝ Form) ≤ 1 := by
  let T := (A ⊔ B) ⊓ C
  have dim : finrank ℝ T ≤ 2 := by
    rw [show T = C ⊓ (A ⊔ B) from inf_comm ..]
    exact Nat.le_of_lt_succ ((drop_rank mem out).trans_le three)
  by_contra! large
  have eq₁ := Submodule.eq_of_le_of_finrank_le
    (show A ⊓ C ≤ T from inf_le_inf le_sup_left le_rfl)
    (dim.trans large.1)
  have eq₂ := Submodule.eq_of_le_of_finrank_le
    (show B ⊓ C ≤ T from inf_le_inf le_sup_right le_rfl)
    (dim.trans large.2)
  have sub : T ≤ A ⊓ B := le_inf (eq₁.ge.trans inf_le_left) (eq₂.ge.trans inf_le_left)
  have eq := Submodule.eq_of_le_of_finrank_le sub (two.trans (show 2 ≤ finrank ℝ T by rw [← eq₁]; exact large.1))
  exact miss ((show x ∈ T from eq.symm ▸ hit).2)


private theorem avoids_marker {T E : Submodule ℝ Form} {x : Form} {a : Fin 6 → ι}
    (c : Code p j a h) (out : site (p j) ∉ T) (hit : x ∈ T) (miss : x ∉ E)
    (ht : h ∈ T) (he : h ∈ E) (nz : h ≠ 0) :
    x ∉ block p j (a 0) (a 1) ∨ x ∉ block p j (a 2) (a 3) := by
  let V := block p j (a 0) (a 1) ⊓ block p j (a 2) (a 3)
  have d : finrank ℝ V < 3 :=
    (drop_rank (second p j _ _) c.omit_left).trans_eq c.three
  have e : finrank ℝ (V ⊓ T : Submodule ℝ Form) < finrank ℝ V :=
    drop_rank ⟨first p j _ _,first p j _ _⟩ out
  by_contra! both
  have u := drop_rank (A := V ⊓ T) ⟨both,hit⟩ miss
  have bot := Submodule.finrank_eq_zero.mp
    (show finrank ℝ (V ⊓ T ⊓ E : Submodule ℝ Form) = 0 by omega)
  exact nz (Submodule.mem_bot ℝ |>.mp
    (show h ∈ (⊥ : Submodule ℝ Form) from bot ▸ (show h ∈ V ⊓ T ⊓ E from
      ⟨⟨⟨c.main,c.left⟩,ht⟩,he⟩)))

/-- Only a marked label and four companions besides their respective
markers need to be specified. -/
theorem select_pair {κ : Type*} (e : κ → ι) (l : κ)
    (wide : ∀ T : Submodule ℝ Form, finrank ℝ T ≤ 4 → ∃ j, site (p (e j)) ∉ T)
    (nz : h ≠ 0)
    (co : ∀ t, ∃ a, Code p (e t) a h ∧ ∀ k, a k ≠ e t) :
    ∃ j a, Pair p (e l) (e j) a h ∧
      a 0 ≠ e l ∧ a 1 ≠ e l ∧ a 2 ≠ e j ∧ a 3 ≠ e j := by
  obtain ⟨a,c,ca⟩ := co l
  let A := block p (e l) (a 0) (a 1)
  let B := block p (e l) (a 2) (a 3)
  by_cases small : finrank ℝ (A ⊓ B : Submodule ℝ Form) ≤ 1
  · exact ⟨l,![a 0,a 1,a 2,a 3],⟨c.main,c.left,small⟩,ca 0,ca 1,ca 2,ca 3⟩
  have two : finrank ℝ (A ⊓ B : Submodule ℝ Form) ≤ 2 :=
    Nat.le_of_lt_succ ((drop_rank (second p (e l) _ _) c.omit_left).trans_eq c.three)
  have dim : finrank ℝ (A ⊔ B : Submodule ℝ Form) ≤ 4 := by
    have add := Submodule.finrank_sup_add_finrank_inf_eq A B
    have r : finrank ℝ A = 3 := c.three
    have s : finrank ℝ B ≤ 3 := block_le ..
    omega
  obtain ⟨j,out⟩ := wide _ dim
  obtain ⟨b,d,cb⟩ := co j
  have choose : ∃ u v, h ∈ block p (e j) (b u) (b v) ∧
      site (p (e l)) ∉ block p (e j) (b u) (b v) := by
    rcases avoids_marker d out (Submodule.mem_sup_left (first p (e l) _ _))
      c.omit_right (Submodule.mem_sup_left c.main) c.right nz with m|m
    · exact ⟨0,1,d.main,m⟩
    exact ⟨2,3,d.left,m⟩
  obtain ⟨u,v,mem,miss⟩ := choose
  rcases small_side two (block_le p (e j) (b u) (b v))
    ⟨first p (e l) _ _,first p (e l) _ _⟩ miss out (first p _ _ _) with r|r
  · exact ⟨j,![a 0,a 1,b u,b v],⟨c.main,mem,r⟩,ca 0,ca 1,cb u,cb v⟩
  exact ⟨j,![a 2,a 3,b u,b v],⟨c.left,mem,r⟩,ca 2,ca 3,cb u,cb v⟩

end
end Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier
