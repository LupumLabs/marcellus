import Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier.Construction
import Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier.Move
import Max.Hypotheses.PolyMax.MarkedSite.Components.Tight.Levels

/-! # A single chart for every potential level

Choose any fixed free center. In its inverted chart every critical
level becomes zero after adding the corresponding correction. The
locations are independent of both the strengths and the level. On
level zero the center has zero strength and may be dropped.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier

open Electrostatics Electrostatics.Kelvin EuclideanGeometry Resonance Set

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Space} {q : ι → ℝ} {h : Form} {c : Space}

def augmented (p : ι → Space) (c : Space) := correctedSites (addCenter c p)

omit [Fintype ι] in
theorem augmented_injective (hp : Function.Injective p) (off : c ∉ range p) :
    Function.Injective (augmented p c) :=
  correctedSites_injective (Resonance.injective hp off)

/-- Move an infinite part of the carrier disjoint from the whole
equilibrium lines and circles to level zero. -/
theorem sample (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (off : c ∉ range p)
    (inf : (original c h ∩ remainder p q).Infinite) :
    ∃ (W : Option ι → ℝ) (S : Set Space), S.Nonempty ∧
      (∀ i, W (some i) ≠ 0) ∧ Spread (augmented p c) S ∧
      (∀ y ∈ S, Exceptional (augmented p c) W y ∧ potential (augmented p c) W y = 0) ∧
      ∀ y ∈ S, value y h = 0 := by
  let X := ((original c h ∩ remainder p q) \
    {x | Equilibrium p q x ∧ ∑ i, weight p q x i ≠ 0}) \ {c}
  have many : X.Infinite := (inf.sdiff (finite_nonexceptional hp hq)).sdiff (finite_singleton c)
  have sub : X ⊆ {x | Equilibrium p q x} := fun _ hx => hx.1.1.2.1
  have level : ∃ L, (X ∩ potential p q ⁻¹' {L}).Infinite := by
    by_contra! fin
    exact many (Set.Finite.of_finite_fibers (potential p q)
      ((finite_critical_values p q).subset (image_mono sub)) (fun L _ => fin L))
  obtain ⟨L,large⟩ := level
  let Z := X ∩ potential p q ⁻¹' {L}
  have away (x) (hx : x ∈ Z) : x ≠ c := hx.1.2
  let W := correctedCharges (addCenter c p) (addZero q) L
  refine ⟨W,inversion c 1 '' Z,large.nonempty.image _,fun i =>
    div_ne_zero (hq _) (dist_ne_zero.mpr (show p i ≠ c from fun eq => off ⟨i,eq⟩)),?_,?_,?_⟩
  · intro i j k ij ik jk
    by_contra! missing
    exact Tight.no_triple hp large (fun _ hx => hx.1.1.1.2) ij ik jk
      (Tight.pull_ratio off away missing.1) (Tight.pull_ratio off away missing.2)
  · rintro _ ⟨x,hx,rfl⟩
    have hx' := sub hx.1
    exact Resonance.transfer_at_center hp off (away _ hx)
      ⟨hx',by_contra fun nz => hx.1.1.2 ⟨hx',nz⟩⟩ hx.2
  rintro _ ⟨x,hx,rfl⟩
  have eq : value x (flip c h) = 0 := hx.1.1.1.1
  rw [inversion_identity (away _ hx)] at eq
  exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ (dist_ne_zero.mpr (away _ hx)))

variable {Y : Option ι → Space} {W : Option ι → ℝ} {S : Set Space}

theorem drop_center (zero : W none = 0) {y : Space}
    (good : Exceptional Y W y ∧ potential Y W y = 0) :
    Exceptional (Y ∘ some) (W ∘ some) y ∧ potential (Y ∘ some) (W ∘ some) y = 0 := by
  obtain ⟨⟨⟨away,force⟩,mass⟩,level⟩ := good
  refine ⟨⟨⟨fun j => away (some j),?_⟩,?_⟩,?_⟩
  · simpa [field,weight,Fintype.sum_option,zero] using force
  · simpa [weight,Fintype.sum_option,zero] using mass
  simpa [potential,Fintype.sum_option,zero] using level

omit [Fintype ι] in
theorem drop_spread (spread : Spread Y S) : Spread (Y ∘ some) S :=
  fun i j k ij ik jk => spread (some i) (some j) (some k)
    (mt Option.some.inj ij) (mt Option.some.inj ik) (mt Option.some.inj jk)

end
end Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier
