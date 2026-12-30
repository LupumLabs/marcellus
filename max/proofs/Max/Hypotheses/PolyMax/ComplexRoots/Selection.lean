import Max.Hypotheses.PolyMax.ComplexRoots.Matching

/-! # Counting roots in a region with no simple boundary crossings -/

namespace Max.Hypotheses.PolyMax.ComplexRoots

open Filter Topology Set

set_option autoImplicit false
noncomputable section

open scoped Classical

variable {A ι J : Type} [Fintype ι] [Fintype J] {F : A → Vec ι → Vec ι}
    {a : A} {P : Vec ι → Prop} {D : ℕ}

/-- A finite, distinctly labelled selection of simple roots. -/
def Carries (J : Type) (f : Vec ι → Vec ι) (P : Vec ι → Prop) :=
  ∃ x : J → Vec ι, Function.Injective x ∧ ∀ j, Simple f (x j) ∧ P (x j)

theorem carries_iff (h : Bounded F D) :
    Carries J (F a) P ↔ (Fintype.card J : ℝ) ≤ h.total (fun z => if P z then 1 else 0) a := by
  let S := (h.fiber a).filter P
  have mass : h.total (fun z => if P z then 1 else 0) a = (Fintype.card S : ℝ) := by
    rw [Bounded.total,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,
      Fintype.card_coe]
  rw [mass,Nat.cast_le]
  constructor
  · rintro ⟨x,inj,sol⟩
    let f (j : J) : S := ⟨x j,Finset.mem_filter.mpr ⟨h.mem.mpr (sol j).1,(sol j).2⟩⟩
    exact Fintype.card_le_of_injective f fun i j e => inj (congrArg Subtype.val e)
  intro le
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le le
  refine ⟨fun j => f j,Subtype.val_injective.comp f.injective,fun j => ?_⟩
  obtain ⟨hz,hp⟩ := Finset.mem_filter.mp (f j).property
  exact ⟨h.mem.mp hz,hp⟩

/-- Persist only the roots chosen at the start. -/
theorem Carries.near [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
    (selected : Carries J (F a) P) (joint : ∀ w, AnalyticAt ℂ (Function.uncurry F) w)
    (stable : ∀ x, Simple (F a) x → P x → ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ b in 𝓝 a, Carries J (F b) P := by
  obtain ⟨x,inj,sol⟩ := selected
  obtain ⟨g,base,an,move⟩ := Simple.branches joint inj (fun j => (sol j).1)
  have stay (j) : ∀ᶠ b in 𝓝 a, P (g j b) := by
    have lim : Tendsto (g j) (𝓝 a) (𝓝 (x j)) := by rw [← base j]; exact (an j).continuousAt
    exact lim.eventually (stable _ (sol j).1 (sol j).2)
  filter_upwards [move,eventually_all.mpr stay] with b hb hp
  exact ⟨fun j => g j b,hb.1,fun j => ⟨hb.2 j,hp j⟩⟩

/-- Between maximizing parameters a local test suffices, even if exceptional
parameters intervene. The labels need not track the same branches. -/
theorem Carries.transport {h : Bounded F D} {u : ℂ → A}
    (selected : Carries J (F (u 0)) P) (pol : Pencil (F ∘ u))
    (start : u 0 ∈ h.good) (finish : u 1 ∈ h.good)
    (stable : ∀ t : ℂ, ‖t‖ < 2 → ∀ x, Simple (F (u t)) x → ∀ᶠ y in 𝓝 x, P y ↔ P x) :
    Carries J (F (u 1)) P := by
  have equal := Bounded.transport pol start finish (fun z => if P z then 1 else 0)
    (fun t ht x hx => (stable t ht x hx).mono fun _ e => by simp only [e])
  rw [carries_iff h,← equal]
  exact (carries_iff h).mp selected

end
end Max.Hypotheses.PolyMax.ComplexRoots
