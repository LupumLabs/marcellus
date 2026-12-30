import Max.Hypotheses.PolyMax.Challenge.Record.Exact.Branches
import Max.Hypotheses.PolyMax.Conditioned.Network

/-! # Joining a single new equilibrium to all the old branches -/

namespace Max.Hypotheses.PolyMax.Challenge.Record

open Electrostatics Filter Topology Set
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    {i : Fin n} {e x₀ : Space} {δ τ t s R : ℝ}

/-- The split creates exactly one additional equilibrium. All equilibria
are regular and the same two labels pass the pair test at every one. -/
structure ExactSplit (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n)
    (e : Space) (δ t s : ℝ) : Prop where
  sites : Function.Injective (shift p i e s)
  active : ∀ j, split q i t j ≠ 0
  original : {x | Equilibrium p q x}.Finite
  finite : {x | Equilibrium (shift p i e s) (split q i t) x}.Finite
  count : {x | Equilibrium (shift p i e s) (split q i t) x}.ncard =
    {x | Equilibrium p q x}.ncard + 1
  regular : ∀ x, Equilibrium (shift p i e s) (split q i t) x →
    Nondegenerate (shift p i e s) (split q i t) x
  pair : ∀ x, Equilibrium (shift p i e s) (split q i t) x →
    Pair δ (shift p i e s) (split q i t) x 0 i.succ

private theorem assemble [Finite {x | Equilibrium p q x}] {y : Space}
    {g : {x | Equilibrium p q x} → Space}
    (sites : Function.Injective (shift p i e s)) (active : ∀ j, split q i t j ≠ 0)
    (inj : Function.Injective g) (sep : ∀ a, g a ≠ y)
    (old : ∀ a, Nondegenerate (shift p i e s) (split q i t) (g a) ∧
      Pair δ (shift p i e s) (split q i t) (g a) 0 i.succ)
    (born : Nondegenerate (shift p i e s) (split q i t) y ∧
      Pair δ (shift p i e s) (split q i t) y 0 i.succ)
    (all : ∀ x, Equilibrium (shift p i e s) (split q i t) x → x ≠ y → x ∈ range g) :
    ExactSplit p q i e δ t s := by
  have eq : {x | Equilibrium (shift p i e s) (split q i t) x} = insert y (range g) := by
    ext x
    constructor
    · intro hx
      exact (eq_or_ne x y).imp_right (all x hx)
    rintro (rfl | ⟨a,rfl⟩)
    · exact born.1.1
    exact (old a).1.1
  have fresh : y ∉ range g := fun ⟨a,h⟩ => sep a h
  refine ⟨sites,active,finite_coe_iff.mp inferInstance,by rw [eq]; exact (finite_range _).insert _,?_,?_,?_⟩
  · rw [eq,ncard_insert_of_notMem fresh,ncard_range_of_injective inj,Nat.card_coe_set_eq]
  · intro x hx
    rcases eq_or_ne x y with rfl | ne
    · exact born.1
    obtain ⟨a,rfl⟩ := all x hx ne
    exact (old a).1
  intro x hx
  rcases eq_or_ne x y with rfl | ne
  · exact born.2
  obtain ⟨a,rfl⟩ := all x hx ne
  exact (old a).2

/-- Combine a unique small-scale branch and the old branches. An open
set containing the old roots will contain all but possibly the new one. -/
theorem exact_of_branches [Finite {x | Equilibrium p q x}] (hp : Function.Injective p)
    (he : ‖e‖ = 1) (active : ∀ j, split q i t j ≠ 0)
    {g : ℝ → {x | Equilibrium p q x} → Space} {C : ℝ}
    (lim : ∀ a, Tendsto (fun s => g s a) (𝓝 0) (𝓝 (a : Space)))
    (old : ∀ᶠ s in 𝓝 0, Function.Injective (g s) ∧
      (∀ a, Nondegenerate (shift p i e s) (split q i t) (g s a) ∧
        Pair δ (shift p i e s) (split q i t) (g s a) 0 i.succ) ∧
      ∀ x, Equilibrium (shift p i e s) (split q i t) x →
        x ∈ range (g s) ∨ ‖x - p i‖ ≤ C * |s|)
    {y : ℝ → Space} (near : Tendsto y (𝓝[≠] 0) (𝓝 (p i)))
    (born : ∀ᶠ s in 𝓝[≠] 0, Nondegenerate (shift p i e s) (split q i t) (y s) ∧
      Pair δ (shift p i e s) (split q i t) (y s) 0 i.succ)
    (unique : ∀ᶠ s in 𝓝[≠] 0, ∀ x, Equilibrium (shift p i e s) (split q i t) x →
      ‖x - p i‖ ≤ C * |s| → x = y s)
    {U : Set Space} (op : IsOpen U) (sub : {x | Equilibrium p q x} ⊆ U) (hR : 0 < R) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), ExactSplit p q i e δ t s ∧
      ∃ z, Equilibrium (shift p i e s) (split q i t) z ∧ ‖z - p i‖ < R ∧
        ∀ x, Equilibrium (shift p i e s) (split q i t) x → x ≠ z → x ∈ U := by
  have sep : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ a, g s a ≠ y s := by
    refine eventually_all.mpr fun a => ?_
    have h := (((lim a).mono_left nhdsWithin_le_nhds).sub near).eventually_ne
      (sub_ne_zero.mpr (a.property.1 i))
    exact h.mono fun _ ne => sub_ne_zero.mp ne
  have inside : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ a, g s a ∈ U :=
    eventually_all.mpr fun a => (lim a).eventually (op.mem_nhds (sub a.property))
  filter_upwards [shift_injective hp i he,sep,old.filter_mono nhdsWithin_le_nhds,
    inside.filter_mono nhdsWithin_le_nhds,born,unique,
    near.eventually (Metric.ball_mem_nhds (p i) hR)] with s sites fresh h inside' b u hy
  have all : ∀ x, Equilibrium (shift p i e s) (split q i t) x → x ≠ y s → x ∈ range (g s) :=
    fun x hx ne => (h.2.2 x hx).resolve_right fun bound => ne (u x hx bound)
  refine ⟨assemble sites active h.1 fresh h.2.1 b all,y s,b.1.1,?_,?_⟩
  · simpa only [Metric.mem_ball,dist_eq_norm] using hy
  exact fun x hx ne => range_subset_iff.mpr inside' (all x hx ne)

theorem anchored [Finite {x | Equilibrium p q x}] (i : Fin n) (hτ : 0 < τ)
    (off : ∀ j, x₀ ≠ p j) :
    ∀ᶠ t in atTop, ∃ U : Set Space, IsOpen U ∧ IsPreconnected U ∧
      x₀ ∈ U ∧ {x | Equilibrium p q x} ⊆ U ∧
      ∀ᶠ z in 𝓝 (duplicate p i,split q i t), U ⊆ smallField z.1 z.2 τ := by
  classical
  let J := {x | Equilibrium p q x}
  letI : Fintype J := Fintype.ofFinite J
  let v : Option J → Space := fun k => k.elim x₀ Subtype.val
  have away : ∀ k j, v k ≠ duplicate p i j := by
    rintro (_ | a)
    · exact duplicate_off off i
    exact duplicate_off a.property.1 i
  have fixed (t) : field (duplicate p i) (split q i t) = field (duplicate p i) (split q i 0) :=
    (same p q i t).trans (same p q i 0).symm
  filter_upwards [Conditioned.network away fixed ⟨0,split_zero q i⟩ hτ] with t h
  obtain ⟨U,op,con,mem,stable⟩ := h
  exact ⟨U,op,con,mem (mem_range_self (f := v) none),
    fun x hx => mem (mem_range_self (f := v) (some ⟨x,hx⟩)),stable⟩

end
end Max.Hypotheses.PolyMax.Challenge.Record
