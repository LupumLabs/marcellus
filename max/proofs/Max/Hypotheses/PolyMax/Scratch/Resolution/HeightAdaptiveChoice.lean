import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveChart

/-! # Choosing the derivative scale separately at each centre

Either there is no large quadratic response through K, when the linear
chart at K applies, or we can drop to the first qualifying level. At
that level use a harmonic chart if flat and the enlarged linear chart
otherwise. This lowers the common grid exponent from 2K+96 to K+86.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveChoice

open Electrostatics SplitScale BranchSpectrum BranchBinarySlice BranchHarmonicCover
open HeightAdaptiveCost LiftProject Finset

set_option autoImplicit false
noncomputable section

variable {n K k J : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {c : Space} {T : Finset Space}

def Eligible (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (k : ℕ) : Prop :=
  (Weak p q c k ∧ ¬ Flat p q c (precision k)) ∨
    (Flat p q c (precision k) ∧ Large p q c k)

theorem level_eq (k : ℕ) : BranchFlatNormal.level (k+30) = precision k := by
  unfold BranchFlatNormal.level precision
  omega

theorem select (good : Good p q K c) : ∃ k ≤ K, Eligible p q c k := by
  induction K with
  | zero =>
    rw [Good,level_eq] at good
    refine ⟨0,le_rfl,?_⟩
    by_cases h : Flat p q c (precision 0)
    · exact .inr ⟨h,good.resolve_left (not_not.mpr h)⟩
    exact .inl ⟨.inl rfl,h⟩
  | succ k ih =>
    by_cases h : Large p q c k
    · obtain ⟨j,le,chosen⟩ := ih (Or.inr h)
      exact ⟨j,Nat.le_succ_of_le le,chosen⟩
    rw [Good,level_eq] at good
    refine ⟨k+1,le_rfl,?_⟩
    by_cases f : Flat p q c (precision (k+1))
    · exact .inr ⟨f,good.resolve_left (not_not.mpr f)⟩
    exact .inl ⟨.inr h,f⟩

theorem enlarge (off : ∀ i, c ≠ p i) (le : k ≤ K) :
    radius p c K ≤ radius p c k ∧ radius p c K ≤ BranchHarmonicBox.radius p c k := by
  rw [radius_eq,radius_eq,BranchHarmonicBox.radial]
  constructor <;>
    exact div_le_div_of_nonneg_left (gap_pos off).le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))

theorem cell (live : ∃ i, q i ≠ 0) (root : Equilibrium p q c)
    (good : Good p q K c) (roots : ∀ x ∈ T, Equilibrium p q x)
    (close : ∀ x ∈ T, HeightMomentBox.near p c (grid K) 2 x)
    (low : ∀ x ∈ T, 1 ≤ (2:ℝ)^J * |relative p q x|) :
    T.card ≤ HeightAnnulusBands.price J := by
  obtain ⟨k,le,chosen⟩ := select good
  have reach := enlarge root.1 le
  by_contra! many
  obtain ⟨U,inc,size⟩ := exists_subset_card_eq (Nat.succ_le_of_lt many)
  have sz : U.card ≤ 2^(J+53+3) := by
    rw [size,HeightAnnulusBands.price,pow_add]
    have := Nat.lt_two_pow_self (n := J+53)
    norm_num
    omega
  have all (x) (hx : x ∈ U) := roots x (inc hx)
  have det (x) (hx : x ∈ U) := low x (inc hx)
  have paid : J+22+(J+53+3) ≤ 2*(J+53) := by omega
  unfold HeightAnnulusBands.price at size
  rcases chosen with ⟨weak,high⟩|⟨flat,high⟩
  · have bd := HeightAdaptiveChart.linear live root weak high all
      (fun x hx => (close x (inc hx)).trans reach.1) det sz paid
    omega
  rw [← level_eq] at flat
  have bd := BranchHarmonicBox.count live root flat high all
    (fun x hx => (close x (inc hx)).trans reach.2) det sz paid
  omega

theorem boxes (live : ∃ i, q i ≠ 0) (roots : ∀ x ∈ T, Equilibrium p q x)
    (good : ∀ x ∈ T, Good p q K x) (low : ∀ x ∈ T, 1 ≤ (2:ℝ)^J * |relative p q x|) :
    HeightAnnulusBands.Boxes p (grid K) J T :=
  fun c hc _ sub close => cell live (roots c hc) (good c hc)
    (fun x hx => roots x (sub hx)) close (fun x hx => low x (sub hx))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveChoice
