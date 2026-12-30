import Max.Hypotheses.PolyMax.MarkedSite.Components.Tight.Geometry

/-! # The incidence obstruction on each critical level

At nonzero level augment the system by infinity, using inversion at
any free point. Transfer the resulting ratios back before applying
the two distance-locus lemmas in the original coordinates.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Components

open Electrostatics Electrostatics.Kelvin EuclideanGeometry Set Resonance

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Space} {q : ι → ℝ}
  {c : Space} {L : ℝ}

/-- Equilibria of level L outside the counted lines and circles. -/
def residual (p : ι → Space) (q : ι → ℝ) (L : ℝ) : Set Space :=
  {x ∈ remainder p q | potential p q x = L}

theorem obstruction_zero [Nonempty ι] (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (inf : (residual p q 0).Infinite) : Obstruction (ChargedRound p q) := by
  have many := inf.sdiff (finite_nonexceptional hp hq)
  have cover := Tight.cover hp hq (fun _ => id) (fun _ h => Finset.card_pos.mp
    (lt_of_lt_of_le (by decide) h.four)) (inf.mono fun _ hx => ⟨hx.1.1,hx.2⟩)
  refine Tight.obstruction hp many (fun _ h => h.1.1) (Option.some_injective ι) cover ?_
  intro i j inc
  apply (Tight.ratio hp hq (fun _ => id) inc).subset
  exact image_mono fun x h =>
    ⟨⟨h.1.1.1,by_contra fun nz => h.2 ⟨h.1.1.1,nz⟩⟩,h.1.2⟩

omit [Fintype ι] in
/-- A squared-distance ratio with finite image after inversion has
finite image in the original coordinates, allowing infinity as a label. -/
theorem Tight.pull_ratio (off : c ∉ range p) {S : Set Space} (away : ∀ x ∈ S, x ≠ c)
    {i j : Option ι}
    (fin : ((fun y => dist y (correctedSites (addCenter c p) j)^2 /
      dist y (correctedSites (addCenter c p) i)^2) '' (inversion c 1 '' S)).Finite) :
    ((fun x => Tight.form p j x / Tight.form p i x) '' S).Finite := by
  let Y := correctedSites (addCenter c p)
  have pc (j) : p j ≠ c := fun h => off ⟨j,h⟩
  let d (i : Option ι) := i.elim 1 (fun j => dist (p j) c ^ 2)
  have dn (i) : d i ≠ 0 := by
    cases i with
    | none => exact one_ne_zero
    | some j => exact pow_ne_zero _ (dist_ne_zero.mpr (pc j))
  have formula (x) (hx : x ≠ c) (i : Option ι) :
      dist (inversion c 1 x) (Y i)^2 =
        Tight.form p i x / (dist x c ^ 2 * d i) := by
    cases i with
    | none =>
      change dist (inversion c 1 x) (inversion c 1 c)^2 = 1 / (dist x c^2 * 1)
      rw [inversion_self,dist_inversion_center,one_pow,div_pow,one_pow,mul_one]
    | some j =>
      change dist (inversion c 1 x) (inversion c 1 (p j))^2 =
        dist x (p j)^2 / (dist x c^2 * dist (p j) c^2)
      rw [dist_inversion_inversion hx (pc j),one_pow]
      ring
  refine (fin.image (fun v => v * (d j / d i))).subset ?_
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨_,⟨_,mem_image_of_mem (inversion c 1) hx,rfl⟩,?_⟩
  change dist (inversion c 1 x) (Y j)^2 / dist (inversion c 1 x) (Y i)^2 * _ = _
  rw [formula x (away x hx),formula x (away x hx)]
  field_simp [dn,dist_ne_zero.mpr (show x ≠ c from (away x hx))]

/-- A selected family in the inverted picture may be tested before
forgetting maximality of its sections. -/
theorem obstruction_lift (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (off : c ∉ range p) (ne : L ≠ 0) (inf : (residual p q L).Infinite)
    {P : Finset (Option ι) → Prop}
    (incl : ∀ A, ChargedRound (correctedSites (addCenter c p))
      (correctedCharges (addCenter c p) (addZero q) L) A → P A)
    (large : ∀ A, P A → A.Nonempty) : Obstruction P := by
  let Y := correctedSites (addCenter c p)
  let W := correctedCharges (addCenter c p) (addZero q) L
  let S := (residual p q L \ {x | Equilibrium p q x ∧ ∑ i, weight p q x i ≠ 0}) \ {c}
  have many : S.Infinite := (inf.sdiff (finite_nonexceptional hp hq)).sdiff (finite_singleton _)
  have pc (j) : p j ≠ c := fun h => off ⟨j,h⟩
  have inj : Function.Injective Y := correctedSites_injective (Resonance.injective hp off)
  have act : ∀ i, W i ≠ 0 := by
    rintro (_|i)
    · exact neg_ne_zero.mpr ne
    exact div_ne_zero (hq i) (dist_ne_zero.mpr (pc i))
  have sol (x) (hx : x ∈ S) :
      Exceptional Y W (inversion c 1 x) ∧ potential Y W (inversion c 1 x) = 0 := by
    have ex := hx.1.1.1.1
    exact Resonance.transfer_at_center hp off hx.2
      ⟨ex,by_contra fun nz => hx.1.2 ⟨ex,nz⟩⟩ hx.1.1.2
  have cover := Tight.cover inj act incl large
    ((Set.Infinite.image (inversion_injective c (one_ne_zero : (1:ℝ) ≠ 0)).injOn many).mono
      (by rintro _ ⟨x,hx,rfl⟩; exact ⟨(sol x hx).1.1,(sol x hx).2⟩))
  refine Tight.obstruction hp many (fun _ h => h.1.1.1) Function.injective_id cover ?_
  intro i j inc
  apply Tight.pull_ratio off (fun _ hx => hx.2)
  apply (Tight.ratio inj act incl inc).subset
  apply image_mono
  rintro _ ⟨x,hx,rfl⟩
  exact sol x hx

/-- In the original coordinates all tests at infinity are on the
augmented family `Section`, with no choice of inversion center. -/
theorem obstruction_nonzero (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (ne : L ≠ 0) (inf : (residual p q L).Infinite) :
    Obstruction (Resonance.Section p q L) := by
  obtain ⟨c,off⟩ := (finite_range p).exists_notMem
  exact obstruction_lift hp hq off ne inf (fun _ => Resonance.Section.of_corrected hp off)
    (fun _ h => Finset.card_pos.mp (lt_of_lt_of_le (by decide) h.four))

end
end Max.Hypotheses.PolyMax.MarkedSite.Components
