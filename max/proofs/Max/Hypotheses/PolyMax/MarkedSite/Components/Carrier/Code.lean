import Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier.Form

/-! # Encoding equations by six site labels

At a prescribed site i take a section containing j, then one through
i omitting j, then one through j omitting i. Each is determined by
its prescribed site and two more labels. Their real spans intersect
in dimension at most one, so the six labels determine any common
nonzero equation up to scaling.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier

open Module Set

set_option autoImplicit false
noncomputable section

variable {ι α : Type*} {p : ι → Space} {i : ι} {a : Fin 6 → ι} {h : Form}

def block (p : ι → Space) (i j k : ι) :=
  Submodule.span ℝ ({site (p i),site (p j),site (p k)} : Set Form)

theorem first (p : ι → Space) (i j k : ι) : site (p i) ∈ block p i j k :=
  Submodule.subset_span (by simp)

theorem second (p : ι → Space) (i j k : ι) : site (p j) ∈ block p i j k :=
  Submodule.subset_span (by simp)

/-- Three incidence subspaces with two distinct separating labels. -/
structure Code (p : ι → Space) (i : ι) (a : Fin 6 → ι) (h : Form) : Prop where
  three : finrank ℝ (block p i (a 0) (a 1)) = 3
  main : h ∈ block p i (a 0) (a 1)
  left : h ∈ block p i (a 2) (a 3)
  right : h ∈ block p (a 0) (a 4) (a 5)
  omit_left : site (p (a 0)) ∉ block p i (a 2) (a 3)
  omit_right : site (p i) ∉ block p (a 0) (a 4) (a 5)

theorem Code.map {g : α → ι} {i : α} {a : Fin 6 → α}
    (c : Code (p ∘ g) i a h) : Code p (g i) (g ∘ a) h :=
  ⟨c.three,c.main,c.left,c.right,c.omit_left,c.omit_right⟩

theorem drop_rank {A B : Submodule ℝ Form} {x : Form}
    (mem : x ∈ A) (out : x ∉ B) : finrank ℝ (A ⊓ B : Submodule ℝ Form) < finrank ℝ A := by
  by_contra! le
  have eq := Submodule.eq_of_le_of_finrank_le (inf_le_left : A ⊓ B ≤ A) le
  exact out ((show x ∈ A ⊓ B from eq.symm ▸ mem).2)

theorem scale_of_rank {V : Submodule ℝ Form} {v : Form}
    (small : finrank ℝ V ≤ 1) (hm : h ∈ V) (vm : v ∈ V)
    (hn : h ≠ 0) (vn : v ≠ 0) : ∃ t : ℝ, t ≠ 0 ∧ h = t • v := by
  obtain ⟨w,spans⟩ := finrank_le_one_iff.mp small
  obtain ⟨x,hx⟩ := spans ⟨h,hm⟩
  obtain ⟨y,hy⟩ := spans ⟨v,vm⟩
  have h1 : h = x • w.val := congrArg Subtype.val hx.symm
  have h2 : v = y • w.val := congrArg Subtype.val hy.symm
  have nx : x ≠ 0 := fun eq => hn (by rw [h1,eq,zero_smul])
  have ny : y ≠ 0 := fun eq => vn (by rw [h2,eq,zero_smul])
  exact ⟨x/y,div_ne_zero nx ny,by rw [h1,h2,smul_smul,div_mul_cancel₀ _ ny]⟩

theorem Code.scale {v : Form} (c : Code p i a h) (d : Code p i a v)
    (hn : h ≠ 0) (vn : v ≠ 0) : ∃ t : ℝ, t ≠ 0 ∧ h = t • v := by
  let A := block p i (a 0) (a 1)
  let B := block p i (a 2) (a 3)
  let C := block p (a 0) (a 4) (a 5)
  let V := A ⊓ B ⊓ C
  have r : finrank ℝ A = 3 := c.three
  have s : finrank ℝ (A ⊓ B : Submodule ℝ Form) < finrank ℝ A :=
    drop_rank (second p i _ _) c.omit_left
  have t : finrank ℝ V < finrank ℝ (A ⊓ B : Submodule ℝ Form) :=
    drop_rank ⟨first p i _ _,first p i _ _⟩ c.omit_right
  have small : finrank ℝ V ≤ 1 := by omega
  exact scale_of_rank small ⟨⟨c.main,c.left⟩,c.right⟩ ⟨⟨d.main,d.left⟩,d.right⟩ hn vn

/-- The observable can be the zero set in the original chart, even
when the labels index inverted sites. -/
theorem count_codes {κ : Type*} [Fintype κ] (R : κ → Form → Prop)
    (unique : ∀ {j h v}, R j h → R j v → h ≠ 0 → v ≠ 0 → ∃ t : ℝ, t ≠ 0 ∧ h = t • v)
    (f : Form → α)
    (scale : ∀ t : ℝ, t ≠ 0 → ∀ h, f (t • h) = f h)
    {S : Set α} (codes : ∀ x ∈ S, ∃ h, h ≠ 0 ∧ f h = x ∧ ∃ a, R a h) :
    S.Finite ∧ S.ncard ≤ Fintype.card κ := by
  choose! H nz eq code using codes
  choose a ha using fun x : S => code x.val x.property
  have inj : Function.Injective a := by
    intro x y same
    have h : R (a y) (H x) := same ▸ ha x
    obtain ⟨t,nt,smul⟩ := unique h (ha y) (nz _ x.property) (nz _ y.property)
    apply Subtype.ext
    rw [← eq _ x.property,← eq _ y.property,smul,scale _ nt]
  letI : Fintype S := Fintype.ofInjective a inj
  refine ⟨Set.toFinite _,?_⟩
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective a inj

end
end Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier
