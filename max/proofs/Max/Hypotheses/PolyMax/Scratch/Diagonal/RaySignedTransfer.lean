import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedStable
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedEmbed

/-! # Preserving a signed score under many vanishing dipoles

A fixed tolerance suffices on an entire compact nonzero-field patch.
The old array may move. Any number of extra labels and transports
are allowed, provided the enlarged set of poles keeps a common
clearance and the total transported moment is sufficiently small.
The menu only has to contain the original positive lengths.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedTransfer

open Electrostatics (field)
open RaySignedPlan RaySignedEmbed RaySignedStable RaySignedFee RayExposeExtend Finset
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {ι κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
  {n m : ℕ} [NeZero n] [NeZero m] {p : Fin n → Space} {q : Fin n → ℝ}
  {P : Fin m → Space} {Q : Fin m → ℝ} {x : Space} {B r : ℝ}
  {f : Fin n → Fin m} {L : Fin n → ι → ℝ} {V : Fin m → κ → ℝ} {K : Set Space}

def Keeps (f : Fin n → Fin m) (L : Fin n → ι → ℝ) (V : Fin m → κ → ℝ) :=
  ∀ i a, ∃ b, V (f i) b = L i a

theorem compare (pos : 0 < B) (keeps : Keeps f L V)
    (comp : ∀ i a, burden P Q (f i) (L i a) x ≤ B * burden p q i (L i a) x) :
    (ENNReal.ofReal B ^ 2)⁻¹ * weight p q L x ≤ weight P Q V x := by
  obtain ⟨⟨i,a⟩,_,eq⟩ := exists_mem_eq_sup' univ_nonempty
    (fun a : Fin n × ι => score p q a.1 (L a.1 a.2) x)
  obtain ⟨b,e⟩ := keeps i a
  apply le_trans _ (slot P Q V (f i) b x)
  rw [e,weight,eq,score,score,← ENNReal.mul_inv (Or.inr (by finiteness))
    (Or.inl (by finiteness)),← mul_pow,← ENNReal.ofReal_mul pos.le]
  exact ENNReal.inv_le_inv.mpr (pow_le_pow_left₀ (by positivity)
    (ENNReal.ofReal_le_ofReal (comp i a)) _)

omit [NeZero n] [Fintype ι] [Nonempty ι] in
theorem preserve [Finite ι] (cp : IsCompact K) (off : ∀ x ∈ K, ∀ i, x ≠ p i)
    (nz : ∀ x ∈ K, field p q x ≠ 0) (pos : ∀ i a, 0 < L i a) (rp : 0 < r) (high : 1 < B) :
    ∃ δ > 0, ∃ t > 0, ∀ (m l : ℕ) (P : Fin m → Space) (Q : Fin m → ℝ) (T : Plan m l)
      (f : Fin n → Fin m) (a : Input n),
      dist a (p,q) < δ → Extends f a.1 a.2 P Q → moment P T < t →
      ∀ x ∈ K, (∀ j, r ≤ dist x (P j)) →
      field P (add Q T) x ≠ 0 ∧
      ∀ i u, burden P (add Q T) (f i) (L i u) x ≤ B * burden p q i (L i u) x := by
  obtain ⟨δ,dp,ok⟩ := Metric.eventually_nhds_iff.mp (uniform cp off nz pos high)
  obtain ⟨t,tp,step⟩ := small (n := n) rp dp
  refine ⟨δ,dp,t,tp,?_⟩
  intro m l P Q T f a da ext tm x hx gap
  let y := field P (add Q T) x - field a.1 a.2 x
  let Z := fderiv ℝ (field P (add Q T)) x - fderiv ℝ (field a.1 a.2) x
  have next : dist (a,y,Z) (input p q) < δ := by
    rw [input,Prod.dist_eq,max_lt_iff]
    refine ⟨da,?_⟩
    change dist (y,Z) (0,0) < δ
    rw [Prod.dist_eq,max_lt_iff]
    simpa only [dist_zero_right] using step m l P Q T f _ _ x ext gap tm
  obtain ⟨ne,h⟩ := ok next x hx
  constructor
  · simpa only [force,y,add_sub_cancel] using ne
  intro i u
  simpa only [fee,force,burden,ext.sites,y,Z,add_sub_cancel] using h i u

theorem stable (cp : IsCompact K) (off : ∀ x ∈ K, ∀ i, x ≠ p i)
    (nz : ∀ x ∈ K, field p q x ≠ 0) (pos : ∀ i a, 0 < L i a) (rp : 0 < r) (high : 1 < B) :
    ∃ δ > 0, ∃ t > 0, ∀ (m l : ℕ) [NeZero m] (P : Fin m → Space) (Q : Fin m → ℝ)
      (T : Plan m l) (f : Fin n → Fin m) (a : Input n),
      dist a (p,q) < δ → Extends f a.1 a.2 P Q → moment P T < t →
      ∀ x ∈ K, (∀ j, r ≤ dist x (P j)) →
      ∀ (κ : Type) [Fintype κ] [Nonempty κ] (V : Fin m → κ → ℝ), Keeps f L V →
      (ENNReal.ofReal B ^ 2)⁻¹ * weight p q L x ≤ weight P (add Q T) V x := by
  obtain ⟨δ,dp,t,tp,h⟩ := preserve cp off nz pos rp high
  refine ⟨δ,dp,t,tp,?_⟩
  intro m l _ P Q T f a da ext tm x hx gap κ _ _ V keep
  exact compare (zero_lt_one.trans high) keep (h m l P Q T f a da ext tm x hx gap).2

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedTransfer
