import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakEntry

/-! # Separate initial losses and regular entries at a single tolerance

The starting sample is a finite set of positions, with no changes
of label. Apply the area test only to starts that survive the initial
test. Both losses are measured against the original size. An arbitrary
later subfamily can use every bearing outside one exceptional set
whose cost is its own size times 2⁻ᴸ.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDebit

open Electrostatics RayRationalFrame RayTrace RayAngle JointWeak JointWeakFloor
open JointWeakEntry RaySurface Set MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n d L r s : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {τ : ℝ} {T U V : Finset Space} {B Y : Set Plane}

def starts (p : Fin n → Space) (q : Fin n → ℝ) (τ : ℝ) (d : ℕ) (T : Finset Space) :=
  T.filter fun x => x ∉ weak p q τ d

def safe (p : Fin n → Space) (q : Fin n → ℝ) (τ : ℝ) (d L : ℕ) (x : Space) :=
  2^L * volume (exposed p q τ d x) ≤ 1

def keep (p : Fin n → Space) (q : Fin n → ℝ) (τ : ℝ) (d L : ℕ) (T : Finset Space) :=
  (starts p q τ d T).filter (safe p q τ d L)

def omitted (p : Fin n → Space) (q : Fin n → ℝ) (τ : ℝ) (d : ℕ) (V : Finset Space) :=
  ⋃ x ∈ V, exposed p q τ d x

theorem compose (start : T.card ≤ r + (starts p q τ d T).card)
    (entries : 2^L * ∑ x ∈ starts p q τ d T, volume (exposed p q τ d x) ≤ (s : ℝ≥0∞)) :
    let U := keep p q τ d L T
    U ⊆ T ∧ T.card ≤ r+s+U.card ∧ ∀ x ∈ U, x ∉ weak p q τ d ∧ safe p q τ d L x := by
  let W := starts p q τ d T
  let Z := W.filter fun x => ¬ safe p q τ d L x
  have fee : Z.card ≤ s := by
    have h : (2:ℝ≥0∞)^L * ∑ x ∈ Z, volume (exposed p q τ d x) ≤ s :=
      (mul_le_mul_right (Finset.sum_le_sum_of_subset (Finset.filter_subset ..)) _).trans entries
    rw [Finset.mul_sum] at h
    have lo (x) (hx : x ∈ Z) : 1 ≤ 2^L * volume (exposed p q τ d x) :=
      le_of_not_ge (Finset.mem_filter.mp hx).2
    have t := (Finset.sum_le_sum lo).trans h
    simpa using t
  have eq : (keep p q τ d L T).card + Z.card = W.card :=
    Finset.card_filter_add_card_filter_not ..
  change T.card ≤ r + W.card at start
  exact ⟨(Finset.filter_subset ..).trans (Finset.filter_subset ..),by omega,
    fun _ h => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2,
      (Finset.mem_filter.mp h).2⟩⟩

theorem eighth (start : 8 * (T.card - (starts p q τ d T).card) ≤ T.card)
    (entries : 8 * (2^L * ∑ x ∈ starts p q τ d T, volume (exposed p q τ d x)) ≤
      (T.card : ℝ≥0∞)) :
    3 * T.card ≤ 4 * (keep p q τ d L T).card := by
  let W := starts p q τ d T
  let Z := W.filter fun x => ¬ safe p q τ d L x
  have fee : 8 * Z.card ≤ T.card := by
    have lo (x) (hx : x ∈ Z) : 1 ≤ 2^L * volume (exposed p q τ d x) :=
      le_of_not_ge (Finset.mem_filter.mp hx).2
    have f := Finset.sum_le_sum lo
    rw [← Finset.mul_sum] at f
    have e := (mul_le_mul_right (f.trans (mul_le_mul_right
      (Finset.sum_le_sum_of_subset (show Z ⊆ W from Finset.filter_subset ..)) _)) 8).trans entries
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at e
    exact_mod_cast e
  have eq : (keep p q τ d L T).card + Z.card = W.card :=
    Finset.card_filter_add_card_filter_not ..
  change 8 * (T.card - W.card) ≤ T.card at start
  omega

theorem later (ok : ∀ x ∈ U, safe p q τ d L x) (sub : V ⊆ U) :
    2^L * volume (omitted p q τ d V) ≤ (V.card : ℝ≥0∞) := by
  apply (mul_le_mul_right (measure_biUnion_finset_le V (exposed p q τ d)) _).trans
  rw [Finset.mul_sum]
  have e (x) (hx : x ∈ V) := ok x (sub hx)
  unfold safe at e
  simpa using Finset.sum_le_sum e

theorem room (ok : ∀ x ∈ U, safe p q τ d L x) (sub : V ⊆ U)
    (inside : Y ⊆ RayBudget.square) (free : (V.card : ℝ≥0∞) < 2^L * volume (Y \ B)) :
    ∃ a ∈ Y \ B, ∀ x ∈ V, ∀ c : Space, 0 < c 0 → angle c = a →
      ∀ u y, (u,y) ∈ route p q x c → y ∉ weak p q τ d := by
  have h : ¬ Y \ B ⊆ omitted p q τ d V :=
    fun s => free.not_ge ((mul_le_mul_right (measure_mono s) _).trans (later ok sub))
  obtain ⟨a,ha,miss⟩ := Set.not_subset.mp h
  exact ⟨a,ha,fun x hx _ cp dir _ _ path => JointWeakEntry.all (inside ha.1)
    (fun hit => miss (mem_iUnion₂.mpr ⟨x,hx,hit⟩)) cp dir path⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDebit
