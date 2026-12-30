import Max.Hypotheses.PolyMax.Splitting.Generic
import Max.Hypotheses.PolyMax.Lift

/-! # Selecting one displacement for all isolated roots

A common direction works for every local pair and ensures regularity at
both signs of a sequence tending to zero. Disjoint neighborhoods give two
distinct points per original root. One sign therefore supplies at least
the original count, even when it supplies no points in some neighborhoods.
-/

namespace Max.Hypotheses.PolyMax.OneSite

open Electrostatics Filter Topology Set MeasureTheory

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n} {δ : ℝ}

namespace Opposite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {root : E → Space → Prop}

/-- The two distinct physical points may choose opposite signs
of the same parameter, or use the same sign. -/
def Pair (root : E → Space → Prop) (U : Set Space) (e : E) (t : ℝ) : Prop :=
  ∃ y ∈ U, ∃ z ∈ U, y ≠ z ∧
    (∃ s : ℝ, |s| = t ∧ root (s • e) y) ∧ (∃ s : ℝ, |s| = t ∧ root (s • e) z)

variable {α : Type*} [Fintype α]

private theorem majority (P : α × Bool → Prop) :
    Nonempty (α ↪ {x // P x}) ∨ Nonempty (α ↪ {x // ¬ P x}) := by
  classical
  by_cases le : Fintype.card α ≤ Fintype.card {x // P x}
  · exact Or.inl (Function.Embedding.nonempty_of_card_le le)
  right
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_bool]
  omega

private theorem one_sign {U : α → Set Space} {e : E} {t : ℝ} (ht : 0 < t)
    (sep : ∀ a b y, y ∈ U a → y ∈ U b → a = b)
    (pairs : ∀ a, Pair root (U a) e t) :
    ∃ s : ℝ, |s| = t ∧ ∃ w : α → Space, Function.Injective w ∧
      ∀ a, (∃ b, w a ∈ U b) ∧ root (s • e) (w a) := by
  unfold Pair at pairs
  choose y hy z hz ne ey ez using pairs
  let x : α × Bool → Space := fun a => if a.2 then y a.1 else z a.1
  have mem (a : α × Bool) : x a ∈ U a.1 := by
    unfold x
    split
    · exact hy _
    · exact hz _
  have inj : Function.Injective x := by
    rintro ⟨a,i⟩ ⟨b,k⟩ eq
    have ab : a = b := sep _ _ _ (mem (a,i)) (eq.symm ▸ mem (b,k))
    subst b
    cases i <;> cases k
    · rfl
    · exact ((ne a) eq.symm).elim
    · exact ((ne a) eq).elim
    · rfl
  let P := fun a => root (t • e) (x a)
  rcases majority P with pos | neg
  · let f := Classical.choice pos
    exact ⟨t,abs_of_pos ht,fun a => x (f a),
      inj.comp (Subtype.val_injective.comp f.injective),
      fun a => ⟨⟨_,mem _⟩,(f a).property⟩⟩
  let f := Classical.choice neg
  refine ⟨-t,by rw [abs_neg, abs_of_pos ht],fun a => x (f a),
    inj.comp (Subtype.val_injective.comp f.injective),fun a => ⟨⟨_,mem _⟩,?_⟩⟩
  have ex (b : α × Bool) : ∃ s : ℝ, |s| = t ∧ root (s • e) (x b) := by
    unfold x
    split
    · exact ey _
    · exact ez _
  obtain ⟨s,hs,h⟩ := ex (f a)
  rcases (abs_eq ht.le).mp hs with rfl | rfl
  · exact ((f a).property h).elim
  · exact h

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- The local assertion may depend on direction through a completely
nonuniform threshold. The conditions on the displacement use countably many pullbacks. -/
theorem choose_scale {P : E → Prop} {B : E → ℝ → Prop}
    (good : ∀ᵐ h ∂volume, P h)
    (pairs : ∀ᵐ e ∂volume, ∀ᶠ t in 𝓝[>] (0 : ℝ), B e t)
    {Q : E → Prop} (small : ∀ᶠ h in 𝓝 (0 : E), Q h) :
    ∃ (e : E) (t : ℝ), 0 < t ∧ B e t ∧
      ∀ s : ℝ, |s| = t → s • e ≠ 0 ∧ Q (s • e) ∧ P (s • e) := by
  let r (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have pos (k : ℕ) : 0 < r k := by unfold r; positivity
  have reg : ∀ᵐ e ∂volume, ∀ k, P (r k • e) ∧ P (-r k • e) := by
    refine ae_all_iff.mpr fun k => ?_
    exact ((volume.quasiMeasurePreserving_smul (pos k).ne').ae good).and
      ((volume.quasiMeasurePreserving_smul (neg_ne_zero.mpr (pos k).ne')).ae good)
  obtain ⟨e,he,hpair,hr⟩ := ((volume.ae_ne (0 : E)).and (pairs.and reg)).exists
  have lim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have lim' : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨lim, Eventually.of_forall pos⟩
  have plus : Tendsto (fun k => r k • e) atTop (𝓝 (0 : E)) := by
    simpa using lim.smul_const e
  have minus : Tendsto (fun k => -r k • e) atTop (𝓝 (0 : E)) := by
    simpa using lim.neg.smul_const e
  obtain ⟨k,hk,hp,hm⟩ := ((lim'.eventually hpair).and
    ((plus.eventually small).and (minus.eventually small))).exists
  refine ⟨e,r k,pos k,hk,fun s hs => ⟨smul_ne_zero (abs_pos.mp (hs.symm ▸ pos k)) he, ?_⟩⟩
  rcases (abs_eq (pos k).le).mp hs with rfl | rfl
  · exact ⟨hp,(hr k).1⟩
  · exact ⟨hm,(hr k).2⟩

/-- The threshold can depend on the direction and the individual
root. A single small perturbation retains at least the old count. -/
theorem select {S D : Set Space} (fin : S.Finite)
    (near : ∀ x ∈ S, D ∈ 𝓝 x) {P Q : E → Prop}
    (good : ∀ᵐ h ∂volume, P h) (small : ∀ᶠ h in 𝓝 (0 : E), Q h)
    (split : ∀ x ∈ S, ∀ U ∈ 𝓝 x, ∀ᵐ e ∂volume,
      ∀ᶠ t in 𝓝[>] (0 : ℝ), Pair root U e t) :
    ∃ h, h ≠ 0 ∧ Q h ∧ P h ∧ ∃ y : S → Space, Function.Injective y ∧
      ∀ a, y a ∈ D ∧ root h (y a) := by
  letI := fin.fintype
  let U (a : S) := D ∩
    {y : Space | ∀ b : S, a ≠ b → dist y a.val < dist y b.val}
  have nb (a : S) : U a ∈ 𝓝 a.val := by
    refine inter_mem (near _ a.property) (eventually_all.mpr fun b => ?_)
    by_cases eq : a = b
    · exact Eventually.of_forall fun _ ne => (ne eq).elim
    have lt : dist a.val a.val < dist a.val b.val := by
      simpa using dist_pos.mpr (Subtype.val_injective.ne eq)
    exact ((continuous_id.dist continuous_const).continuousAt.eventually_lt
      (continuous_id.dist continuous_const).continuousAt lt).mono fun _ h _ => h
  have sep (a b : S) (y : Space) (ha : y ∈ U a) (hb : y ∈ U b) : a = b := by
    by_contra ne
    exact (ha.2 b ne).not_ge (hb.2 a (Ne.symm ne)).le
  have pairs : ∀ᵐ e ∂volume, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a, Pair root (U a) e t := by
    have all := ae_all_iff.mpr fun a : S => split _ a.property _ (nb a)
    exact all.mono fun _ h => eventually_all.mpr h
  obtain ⟨e,t,ht,hits,both⟩ := choose_scale good pairs small
  obtain ⟨s,hs,y,inj,roots⟩ := one_sign ht sep hits
  obtain ⟨ne,ok,extra⟩ := both s hs
  refine ⟨s • e,ne,ok,extra,y,inj,fun a => ?_⟩
  obtain ⟨⟨_,hy⟩,he⟩ := roots a
  exact ⟨hy.1,he⟩

end Opposite

/-- Two different physical points in the same neighborhood. Each may
choose either sign of the displacement independently. -/
def PairedHit (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (U : Set Space)
    (e : Space) (t : ℝ) : Prop :=
  Opposite.Pair (fun h => Equilibrium (move p j h) q) U e t

/-- The selected roots can all be kept in any prescribed neighborhood
of the original isolated locus. Their assignment to old roots is arbitrary. -/
theorem select_displacement_with (hp : Function.Injective p) (hq : q j ≠ 0) (hd : 0 < δ)
    {D : Set Space} (near : ∀ x ∈ isolatedLocus p q, D ∈ 𝓝 x)
    {P : Space → Prop} (good : ∀ᵐ h ∂volume, P h)
    (split : ∀ x ∈ isolatedLocus p q, ∀ U ∈ 𝓝 x, ∀ᵐ e ∂volume,
      ∀ᶠ t in 𝓝[>] (0 : ℝ), PairedHit p q j U e t) :
    ∃ h : Space, h ≠ 0 ∧ ‖h‖ < δ ∧ Function.Injective (move p j h) ∧ P h ∧
      (∀ x, Equilibrium (move p j h) q x → Nondegenerate (move p j h) q x) ∧
      ∃ y : isolatedLocus p q → Space, Function.Injective y ∧
        ∀ a, y a ∈ D ∧ Nondegenerate (move p j h) q (y a) := by
  have small : ∀ᶠ h in 𝓝 (0 : Space), ‖h‖ < δ ∧ Function.Injective (move p j h) :=
    (continuous_norm.continuousAt.eventually_lt continuousAt_const
      (by simpa using hd)).and (eventually_injective hp j)
  obtain ⟨h,ne,⟨lt,distinct⟩,⟨extra,reg⟩,y,inj,roots⟩ :=
    Opposite.select (isolated_equilibria_finite p q).1 near (good.and (ae_regular p hq))
      small (root := fun h => Equilibrium (move p j h) q) split
  exact ⟨h,ne,lt,distinct,extra,reg,y,inj,fun a => ⟨(roots a).1,reg _ (roots a).2⟩⟩

theorem select_displacement_in (hp : Function.Injective p) (hq : q j ≠ 0) (hd : 0 < δ)
    {D : Set Space} (near : ∀ x ∈ isolatedLocus p q, D ∈ 𝓝 x)
    (split : ∀ x ∈ isolatedLocus p q, ∀ U ∈ 𝓝 x, ∀ᵐ e ∂volume,
      ∀ᶠ t in 𝓝[>] (0 : ℝ), PairedHit p q j U e t) :
    ∃ h : Space, h ≠ 0 ∧ ‖h‖ < δ ∧ Function.Injective (move p j h) ∧
      (∀ x, Equilibrium (move p j h) q x → Nondegenerate (move p j h) q x) ∧
      ∃ y : isolatedLocus p q → Space, Function.Injective y ∧
        ∀ a, y a ∈ D ∧ Nondegenerate (move p j h) q (y a) := by
  simpa using select_displacement_with hp hq hd near
    (P := fun _ => True) (Eventually.of_forall fun _ => trivial) split

end
end Max.Hypotheses.PolyMax.OneSite
