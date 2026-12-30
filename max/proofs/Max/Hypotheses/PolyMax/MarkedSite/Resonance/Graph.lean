import Max.Hypotheses.PolyMax.MarkedSite.Resonance.Cover
import Max.Hypotheses.Electrostatics.KelvinLift

/-! # A cover in the original coordinates, with a site at infinity

A section through infinity is a line of at least three sites.
All other sections are circles of at least four sites. Their charge
relations are expressed in the original coordinates. For the smallest
sections they reduce to a single real cubic test.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite

open Electrostatics Electrostatics.Kelvin Electrostatics.SevenSystem EuclideanGeometry Set

set_option autoImplicit false
noncomputable section

/-- Enlarging the family of allowed sections preserves an exact cover. -/
theorem FractionalCover.mono {ι : Type*} {P Q : Finset ι → Prop}
    (h : FractionalCover P) (sub : ∀ A, P A → Q A) : FractionalCover Q := by
  classical
  obtain ⟨s,w,pos,eq⟩ := h
  let e : {A // P A} ↪ {A // Q A} :=
    ⟨fun a => ⟨a.val,sub _ a.property⟩,fun _ _ ha =>
      Subtype.ext (congrArg (fun b : {A // Q A} => b.val) ha)⟩
  let v (a : {A // Q A}) := if h : P a.val then w ⟨a.val,h⟩ else 0
  have lift (a) : v (e a) = w a := dif_pos a.property
  refine ⟨s.map e,v,?_,fun i => ?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
    rw [lift]
    exact pos b hb
  simp only [Finset.sum_map,lift]
  exact eq i

namespace Resonance

variable {ι : Type*} [Fintype ι] {p : ι → Space} {q : ι → ℝ}
  {c : Space} {L : ℝ} {A : Finset (Option ι)}

/-- The section test no longer depends on the inversion center.
In a minimal section the test applies to *every* real relation with
the indicated support and moment. -/
structure Section (p : ι → Space) (q : ι → ℝ) (L : ℝ) (A : Finset (Option ι)) : Prop where
  four : 4 ≤ A.card
  line : none ∈ A → Collinear ℝ (p '' (A.eraseNone : Set ι))
  circle : none ∉ A → Concyclic (p '' (A.eraseNone : Set ι))
  balance : ∃ w ∈ complexify (graph p), (∀ i, w i ≠ 0 ↔ i ∈ A) ∧
    ∃ z : Option ι → ℂ, (∀ i, z i ^ 3 = ((i.elim (-L) q : ℝ) : ℂ) ^ 2 * w i) ∧ ∑ i, z i = 0
  real_support : A.card = 4 → ∃ b : ι → ℝ, Relation p b ∧
    (∀ i, b i ≠ 0 ↔ i ∈ A.eraseNone) ∧ (second p b ≠ 0 ↔ none ∈ A)
  cubic : A.card = 4 → ∀ b : ι → ℝ, Relation p b → (∀ i, i ∉ A.eraseNone → b i = 0) →
    (none ∉ A → second p b = 0) → (∑ i, root (q i ^ 2 * b i)) ^ 3 = L ^ 2 * second p b

private def factor (c : Space) (p : ι → Space) (i : Option ι) :=
  i.elim 1 (fun j => (dist (p j) c ^ 2)⁻¹)

omit [Fintype ι] in
private theorem factor_ne (off : c ∉ range p) (i) : factor c p i ≠ 0 := by
  cases i with
  | none => exact one_ne_zero
  | some j => exact inv_ne_zero (pow_ne_zero _ (dist_ne_zero.mpr
      (show p j ≠ c from fun h => off ⟨j,h⟩)))

private theorem inverse (off : c ∉ range p) {u : Option ι → ℝ}
    (hu : u ∈ zeroRelations (correctedSites (addCenter c p))) :
    (fun i => factor c p i * u i) ∈ graph p := by
  let y := correctedSites (addCenter c p)
  let b i := factor c p (some i) * u (some i)
  have rel : Relation y u := mem_moments.mp hu.1
  have total : ∑ i, b i = 0 := by
    have ht := hu.2 c
    rw [Fintype.sum_option] at ht
    have term (i) : u (some i) * dist c (y (some i)) ^ 2 = b i := by
      change u (some i) * dist c (inversion c 1 (p i)) ^ 2 =
        (dist (p i) c ^ 2)⁻¹ * u (some i)
      rw [dist_comm,dist_inversion_center,one_pow,one_div,inv_pow,mul_comm]
    change u none * dist c (y none)^2 + ∑ i, u (some i) * dist c (y (some i))^2 = 0 at ht
    simpa only [term,show y none = c from inversion_self c 1,dist_self,ne_eq,
      OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_add] using ht
  have first : ∑ i, b i • p i = 0 := by
    have h : ∑ i, u i • (y i - c) = 0 := by
      simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,rel.1,rel.2,zero_smul,sub_zero]
    have term (i) : u (some i) • (y (some i) - c) = b i • (p i - c) := by
      change u (some i) • (inversion c 1 (p i) - c) =
        ((dist (p i) c ^ 2)⁻¹ * u (some i)) • (p i - c)
      rw [show inversion c 1 (p i)-c = (1 / dist (p i) c)^2 • (p i-c) from
        inversion_vsub_center c 1 (p i),one_div,inv_pow,smul_smul,mul_comm]
    rw [Fintype.sum_option] at h
    simp only [term,show y none = c from inversion_self c 1,sub_self,smul_zero,zero_add] at h
    simpa only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,total,zero_smul,sub_zero] using h
  have rel' : Relation p b := ⟨total,first⟩
  refine ⟨mem_moments.mpr rel',fun x => ?_⟩
  change 1 * u none + ∑ i, b i * dist x (p i) ^ 2 = 0
  rw [one_mul,second_eq rel',← second_eq rel' c]
  have term (i) : b i * dist c (p i)^2 = u (some i) := by
    change (dist (p i) c ^ 2)⁻¹ * u (some i) * dist c (p i)^2 = _
    rw [dist_comm c]
    field_simp [dist_ne_zero.mpr (show p i ≠ c from fun h => off ⟨i,h⟩)]
  simp_rw [term]
  exact (Fintype.sum_option u).symm.trans rel.1

private theorem inverse_complex (off : c ∉ range p) {w : Option ι → ℂ}
    (hw : w ∈ relations (correctedSites (addCenter c p))) :
    (fun i => (factor c p i : ℂ) * w i) ∈ complexify (graph p) := by
  constructor
  · simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      using inverse off hw.1
  · simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      using inverse off hw.2

theorem Section.of_corrected (hp : Function.Injective p) (off : c ∉ range p)
    (h : ChargedRound (correctedSites (addCenter c p))
      (correctedCharges (addCenter c p) (addZero q) L) A) : Section p q L A := by
  classical
  have size := h.four
  have inj := injective hp off
  have img : p '' (A.eraseNone : Set ι) =
      addCenter c p '' ((A.erase none : Finset _) : Set (Option ι)) := by
    rw [← Finset.map_some_eraseNone,Finset.coe_map,image_image]
    rfl
  refine ⟨size,?_,?_,?_,?_,fun card _ => cube_identity hp off h card⟩
  · intro mark
    rw [img]
    rcases h.round with line|circle
    · exact (line_pullback mark line).subset (image_mono (Finset.erase_subset ..))
    exact circle_pullback inj mark (Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem mark]; omega)) circle
  · intro miss
    rw [img,Finset.erase_eq_of_notMem miss]
    exact h.pullback inj miss
  · obtain ⟨w,hw,supp,z,cube,sum⟩ := h.balance
    refine ⟨_,inverse_complex off hw,fun i => ?_,z,fun i => ?_,sum⟩
    · simp [factor_ne off i,supp i]
    rw [cube]
    cases i with
    | none => simp [factor,correctedCharges]
    | some i =>
      change ((q i / dist (p i) c : ℝ) : ℂ)^2 * w (some i) =
        (q i : ℂ)^2 * (((dist (p i) c ^2)⁻¹ : ℝ) * w (some i))
      rw [Complex.ofReal_div,div_pow,div_eq_mul_inv,mul_assoc,
        Complex.ofReal_inv,Complex.ofReal_pow]
  · intro card
    obtain ⟨w,hw,supp⟩ := h.real_relation (correctedSites_injective inj) card
    have hg := inverse off hw
    let b i := factor c p (some i) * w (some i)
    have eq : w none + second p b = 0 := by
      simpa only [factor,b,second,Option.elim_none,Option.elim_some,one_mul,dist_zero_left]
        using hg.2 0
    refine ⟨b,mem_moments.mp hg.1,?_,?_⟩
    · intro i
      simp [b,factor_ne off (some i),supp (some i)]
    rw [add_eq_zero_iff_neg_eq.mp eq |>.symm,neg_ne_zero]
    exact supp none

/-- Each nonzero level with infinitely many equilibria gives an
exact fractional cover of the sites augmented by infinity. -/
theorem graph_cover (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (ne : L ≠ 0) (inf : {x | Equilibrium p q x ∧ potential p q x = L}.Infinite) :
    FractionalCover (Section p q L) := by
  obtain ⟨c,off⟩ := (finite_range p).exists_notMem
  exact (nonzero_cover hp hq ne inf off).mono fun _ => Section.of_corrected hp off

end Resonance
end
end Max.Hypotheses.PolyMax.MarkedSite
