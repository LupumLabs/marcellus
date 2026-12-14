import Mhd.Kyp.Hall.Locality.SampledComplementFirst
import Mhd.Kyp.Hall.Locality.SampledComplementGrid
import Mhd.Kyp.Hall.Locality.SampledCertificate

/-!
# Completeness of paired cosine certificates

Below the live sample count one complementary cosine polynomial
decides every tolerance, with strictness preserved. On even grids
this gives the converse to the paired half-grid test.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Real Finset Mhd.Kyp.Hall.Locality.CosineExchange
open Mhd.Certificates.Polynomial.SignedMoments
open Mhd.Certificates.Polynomial.SignedMoments.Exchange

variable {m n d r : ℕ} {g : ℝ → ℝ}

theorem Harmonics.moments (hg : Harmonics r g) (hg0 : g 0 = 1) (hn : d+r+1 = m/2) :
    Moments d (node m) (fun i => topWeight m i * g (angle m i)) := by
  obtain ⟨p,hp,he⟩ := hg.as_polynomial
  have hp1 : p.eval 1 = 1 := by simpa using (he 0).trans hg0
  simpa only [node,he] using complement_moments (topWeight_moments hn) hp hp1

/-- Every even-grid moment witness has exactly one normalized alternating
representation. The zero-based index i corresponds to sample i+1. -/
theorem moments_iff_alternating (hn : d+r+1 = n) {w : Fin (2*n/2) → ℝ} :
    Moments d (node (2*n)) w ↔ ∃! g, Harmonics r g ∧ g 0 = 1 ∧
      ∀ i, w i = (if i.val+1 = n then 1 else 2) * (-1:ℝ)^i.val *
        g (point (2*n) (i.val+1)) := by
  simpa only [topWeight_even,angle_point] using
    (moments_iff_topWeight (w := w) (show d+r+1 = 2*n/2 by omega))

/-- A single complementary multiplier attains minimum mass and gives
both the open and the closed tolerance thresholds. It has exactly r
zeros among the distinct live nodes. -/
theorem complement_optimum (hn : d+r+1 = m/2) :
    ∃ g, Harmonics r g ∧ g 0 = 1 ∧
      (univ.filter fun i => g (angle m i) = 0).card = r ∧
      (∀ u, Harmonics r u → u 0 = 1 → complementMass m g ≤ complementMass m u) ∧
      (∀ η, (∃ a : Coeff d, Primal (node m) a η) ↔ (complementMass m g)⁻¹ ≤ η) ∧
      ∀ η, PassesAt m d η ↔ 1 < complementMass m g * η := by
  obtain ⟨s,hs,hw,hsupp,hp,hmin,hopt⟩ := synthesize (node_injective m)
    (fun i => (node_lt_one i).ne) (d := d) (by rw [Fintype.card_fin]; omega)
  obtain ⟨g,⟨hg,hg0,he⟩,_⟩ := (moments_iff_topWeight hn).mp hw
  have hmass : complementMass m g = mass (rule (node m) s) :=
    congrArg mass (funext he).symm
  refine ⟨g,hg,hg0,?_,?_,by rw [hmass]; exact hopt,?_⟩
  · have hne := full_rule_ne_zero (fun i => (node_lt_one i).ne)
      (show d+r+1 = Fintype.card (Fin (m/2)) by simpa using hn) (topWeight_moments hn)
    have hz : (univ.filter fun i => g (angle m i) = 0) = sᶜ := by
      rw [← hsupp]
      ext i
      simp [he,hne]
    rw [hz,card_compl,hs,Fintype.card_fin]
    omega
  · intro u hu hu0
    rw [hmass]
    exact hmin _ (hu.moments hu0 hn)
  intro η
  rw [hmass]
  constructor
  · rintro ⟨a,ha,h⟩
    exact hw.strict_bound ha h
  intro h
  have hm : 0 < mass (rule (node m) s) := by
    have hu := abs_sum_le_sum_abs (rule (node m) s) univ
    rw [hw.total,abs_one] at hu
    exact zero_lt_one.trans_le hu
  have hinv : (mass (rule (node m) s))⁻¹ < η := by
    rw [← one_div,div_lt_iff₀ hm,mul_comm]
    exact h
  exact ⟨_,hp.1,fun i => (hp.2 i).trans_lt hinv⟩

/-- The lower certificate is necessary even when strict feasibility
fails exactly at the boundary. -/
theorem degree_lower_iff_complement (hd : 1 ≤ d) (hu : d ≤ m/2) :
    d ≤ scalarDegree m ↔ ∃ g, Harmonics (m/2-d) g ∧ g 0 = 1 ∧ complementMass m g ≤ 6 := by
  have he : scalarDegree m ≤ d-1 ↔ Passes m (d-1) :=
    (degree_le_iff _ _).trans (strict_sixth_iff _ _).symm
  have hn : d-1+(m/2-d)+1 = m/2 := by omega
  constructor
  · intro h
    obtain ⟨g,hg,hg0,_,_,_,ht⟩ := complement_optimum hn
    refine ⟨g,hg,hg0,?_⟩
    have hs : ¬ Passes m (d-1) := fun h' => (show ¬ scalarDegree m ≤ d-1 by omega) (he.mpr h')
    have hle := le_of_not_gt (mt (ht (1/6)).mpr hs)
    linarith only [hle]
  rintro ⟨g,hg,hg0,hm⟩
  by_contra! h
  exact (not_lt_of_ge hm) ((passes_iff _ _).mp (he.mp (by omega)) _ (hg.moments hg0 hn))

/-- Both parities admit a complete primal and complementary certificate. -/
theorem degree_iff_complement (hd : 1 ≤ d) (hu : d ≤ m/2) :
    scalarDegree m = d ↔ ∃ f g, Harmonics d f ∧ Good (1/6) m f ∧
      Harmonics (m/2-d) g ∧ g 0 = 1 ∧ complementMass m g ≤ 6 := by
  constructor
  · intro h
    obtain ⟨a,ha,hb⟩ := (show Passes m d from h ▸ passes_min m)
    obtain ⟨g,hg,hg0,hm⟩ := (degree_lower_iff_complement hd hu).mp h.ge
    exact ⟨_,g,Harmonics.of_coeff a,coeff_good ha hb,hg,hg0,hm⟩
  rintro ⟨f,g,hf,hb,hg,hg0,hm⟩
  exact le_antisymm (Nat.sInf_le (s := {e | Passes m e}) (passes_of_good hf hb))
    ((degree_lower_iff_complement hd hu).mpr ⟨g,hg,hg0,hm⟩)

/-- The real half-grid checks are complete, including d=n and n=1. -/
theorem cosine_pair_iff (hd : 1 ≤ d) (hu : d ≤ n) :
    scalarDegree (2*n) = d ↔ ∃ f g, Harmonics d f ∧ f 0 = 1 ∧
      (∀ j, 1 ≤ j → j ≤ n → |f (point (2*n) j)| < 1/6) ∧
      Harmonics (n-d) g ∧ g 0 = 1 ∧
      2*(∑ j ∈ Ico 1 n, |g (point (2*n) j)|) + |g (point (2*n) n)| ≤ 6 := by
  constructor
  · intro h
    obtain ⟨f,g,hf,hb,hg,hg0,hm⟩ :=
      (degree_iff_complement hd (show d ≤ 2*n/2 by omega)).mp h
    rw [show 2*n/2 = n by omega] at hg
    rw [complementMass_even (by omega)] at hm
    exact ⟨f,g,hf,hb.1,fun j hj hu => hb.2 j hj (by omega),hg,hg0,hm⟩
  rintro ⟨f,g,hf,hf0,hb,hg,hg0,hm⟩
  exact degree_of_cosine_pair hu hf hf0 hb hg hg0 hm

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
