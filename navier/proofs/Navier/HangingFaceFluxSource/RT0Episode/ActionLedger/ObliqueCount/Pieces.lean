import Mathlib.Data.Set.Card
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Pieces of a function on an interval

A piece of `ρ : ℝ → α` on `[z₀, z₁]` is a maximal nonempty open subinterval on which `ρ` is
constant; pieces are recorded by their endpoint pairs. A point of the open interval that lies in
no piece is a seam: an isolated point of another value, or a point where two pieces meet (the
end points `z₀`, `z₁` lie in no piece by definition).
Two counts are proved here. If `ρ` is locally constant off a finite set `Z`, a piece ends at
`z₁` or at a point of `Z`, and two pieces never share their right end, so there are at most
`|Z| + 1` pieces. If `ρ` is locally constant at `m` increasing interior points with consecutive
values distinct, the pieces through these points have strictly increasing right ends, so there
are at least `m` pieces.
-/

open Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount

variable {α : Type*}

/-- `(a, b)` is a piece of `ρ` on `[z₀, z₁]`: a nonempty open subinterval on which `ρ` is
constant, contained in no larger open subinterval of `[z₀, z₁]` on which `ρ` is constant. -/
def IsPiece (ρ : ℝ → α) (z₀ z₁ a b : ℝ) : Prop :=
  z₀ ≤ a ∧ a < b ∧ b ≤ z₁ ∧ (∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, ρ x = ρ y) ∧
    ∀ a' b', z₀ ≤ a' → b' ≤ z₁ → Ioo a b ⊆ Ioo a' b' →
      (∀ x ∈ Ioo a' b', ∀ y ∈ Ioo a' b', ρ x = ρ y) → a' = a ∧ b' = b

/-- The pieces of `ρ` on `[z₀, z₁]`, as endpoint pairs. -/
def pieces (ρ : ℝ → α) (z₀ z₁ : ℝ) : Set (ℝ × ℝ) := {q | IsPiece ρ z₀ z₁ q.1 q.2}

variable {ρ ρ' : ℝ → α} {z₀ z₁ : ℝ}

theorem IsPiece.of_eqOn {a b : ℝ} (h : ∀ x ∈ Ioo z₀ z₁, ρ x = ρ' x)
    (hp : IsPiece ρ z₀ z₁ a b) : IsPiece ρ' z₀ z₁ a b := by
  obtain ⟨h₀, hab, h₁, hc, hmax⟩ := hp
  have sub {a' b' : ℝ} (ha : z₀ ≤ a') (hb : b' ≤ z₁) {x : ℝ} (hx : x ∈ Ioo a' b') :
      ρ x = ρ' x := h x ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩
  refine ⟨h₀, hab, h₁, fun x hx y hy => ?_, fun a' b' ha hb hsub hc' => hmax a' b' ha hb hsub ?_⟩
  · rw [← sub h₀ h₁ hx, ← sub h₀ h₁ hy]
    exact hc x hx y hy
  · intro x hx y hy
    rw [sub ha hb hx, sub ha hb hy]
    exact hc' x hx y hy

/-- Pieces see `ρ` only on the open interval. -/
theorem pieces_congr (h : ∀ x ∈ Ioo z₀ z₁, ρ x = ρ' x) : pieces ρ z₀ z₁ = pieces ρ' z₀ z₁ := by
  ext q
  exact ⟨IsPiece.of_eqOn h, IsPiece.of_eqOn fun x hx => (h x hx).symm⟩

/-- Two pieces with the same right end coincide. -/
theorem IsPiece.left_eq {a a' b : ℝ} (h : IsPiece ρ z₀ z₁ a b) (h' : IsPiece ρ z₀ z₁ a' b) :
    a = a' := by
  rcases le_total a a' with e | e
  · exact ((h'.2.2.2.2 a b h.1 h.2.2.1 (Ioo_subset_Ioo_left e) h.2.2.2.1).1)
  · exact ((h.2.2.2.2 a' b h'.1 h'.2.2.1 (Ioo_subset_Ioo_left e) h'.2.2.2.1).1).symm

/-- A piece cannot end inside the interval at a point where `ρ` is locally constant. -/
theorem IsPiece.not_locallyConstant_right {a b : ℝ} (h : IsPiece ρ z₀ z₁ a b) (hb : b < z₁)
    (loc : ∀ᶠ y in 𝓝 b, ρ y = ρ b) : False := by
  obtain ⟨h₀, hab, -, hc, hmax⟩ := h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 loc
  set b' := min (b + ε / 2) z₁ with hb'
  have lt : b < b' := lt_min (by linarith) hb
  have near {x : ℝ} (hx : |x - b| < ε) : ρ x = ρ b := hball (by rwa [Real.dist_eq])
  have all : ∀ x ∈ Ioo a b', ρ x = ρ b := by
    intro x hx
    rcases lt_or_ge x b with hxb | hxb
    · set y := (max a (b - ε) + b) / 2
      have hy : y ∈ Ioo a b := ⟨by
        have := le_max_left a (b - ε)
        have := max_lt hab (by linarith : b - ε < b)
        simp only [y]
        linarith, by
        have := max_lt hab (by linarith : b - ε < b)
        simp only [y]
        linarith⟩
      have hyb : |y - b| < ε := by
        have h1 := le_max_right a (b - ε)
        have h2 := max_lt hab (by linarith : b - ε < b)
        rw [abs_lt]
        constructor <;> simp only [y] <;> linarith
      rw [hc x ⟨hx.1, hxb⟩ y hy, near hyb]
    · apply near
      have := min_le_left (b + ε / 2) z₁
      rw [abs_lt]
      constructor <;> linarith [hx.2]
  have e := hmax a b' h₀ (min_le_right _ _) (Ioo_subset_Ioo_right lt.le)
    fun x hx y hy => by rw [all x hx, all y hy]
  exact lt.ne' e.2

/-- At most `|Z| + 1` pieces when `ρ` is locally constant off the finite set `Z`. -/
theorem encard_pieces_le (Z : Finset ℝ)
    (loc : ∀ x ∈ Ioo z₀ z₁, x ∉ Z → ∀ᶠ y in 𝓝 x, ρ y = ρ x) :
    (pieces ρ z₀ z₁).encard ≤ Z.card + 1 := by
  have maps : MapsTo (fun q : ℝ × ℝ => q.2) (pieces ρ z₀ z₁) (↑(insert z₁ Z) : Set ℝ) := by
    intro q hq
    simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe]
    rcases eq_or_lt_of_le hq.2.2.1 with e | lt
    · exact Or.inl e
    · by_contra hn
      push Not at hn
      exact hq.not_locallyConstant_right lt
        (loc q.2 ⟨hq.1.trans_lt hq.2.1, lt⟩ hn.2)
  have inj : InjOn (fun q : ℝ × ℝ => q.2) (pieces ρ z₀ z₁) := by
    intro q hq q' hq' e
    simp only at e
    have hq'' : IsPiece ρ z₀ z₁ q'.1 q.2 := e ▸ hq'
    exact Prod.ext (IsPiece.left_eq hq hq'') e
  calc (pieces ρ z₀ z₁).encard = ((fun q : ℝ × ℝ => q.2) '' pieces ρ z₀ z₁).encard :=
        inj.encard_image.symm
    _ ≤ (↑(insert z₁ Z) : Set ℝ).encard := encard_le_encard maps.image_subset
    _ = ((insert z₁ Z).card : ℕ∞) := encard_coe_eq_coe_finsetCard _
    _ ≤ Z.card + 1 := by exact_mod_cast Finset.card_insert_le _ _

/-- A point where `ρ` is locally constant lies in a piece. -/
theorem exists_piece {x : ℝ} (hx : x ∈ Ioo z₀ z₁) (loc : ∀ᶠ y in 𝓝 x, ρ y = ρ x) :
    ∃ q ∈ pieces ρ z₀ z₁, q.1 < x ∧ x < q.2 := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 loc
  set c := max z₀ (x - ε / 2)
  set d := min z₁ (x + ε / 2)
  have hc : c < x := max_lt hx.1 (by linarith)
  have hd : x < d := lt_min hx.2 (by linarith)
  have cd : ∀ y ∈ Ioo c d, ρ y = ρ x := by
    intro y hy
    apply hball
    rw [Real.dist_eq, abs_lt]
    have := le_max_right z₀ (x - ε / 2)
    have := min_le_right z₁ (x + ε / 2)
    constructor <;> linarith [hy.1, hy.2]
  set Sl := {a' | z₀ ≤ a' ∧ a' ≤ c ∧ ∀ y ∈ Ioo a' d, ρ y = ρ x}
  set Sr := {b' | d ≤ b' ∧ b' ≤ z₁ ∧ ∀ y ∈ Ioo c b', ρ y = ρ x}
  have cSl : c ∈ Sl := ⟨le_max_left _ _, le_rfl, cd⟩
  have dSr : d ∈ Sr := ⟨le_rfl, min_le_left _ _, cd⟩
  have bddL : BddBelow Sl := ⟨z₀, fun _ h => h.1⟩
  have bddR : BddAbove Sr := ⟨z₁, fun _ h => h.2.1⟩
  set a := sInf Sl
  set b := sSup Sr
  have ac : a ≤ c := csInf_le bddL cSl
  have db : d ≤ b := le_csSup bddR dSr
  have za : z₀ ≤ a := le_csInf ⟨c, cSl⟩ fun _ h => h.1
  have bz : b ≤ z₁ := csSup_le ⟨d, dSr⟩ fun _ h => h.2.1
  have const : ∀ y ∈ Ioo a b, ρ y = ρ x := by
    intro y hy
    rcases lt_or_ge y d with hyd | hyd
    · obtain ⟨a', ha', hlt⟩ := exists_lt_of_csInf_lt ⟨c, cSl⟩ hy.1
      exact ha'.2.2 y ⟨hlt, hyd⟩
    · obtain ⟨b', hb', hlt⟩ := exists_lt_of_lt_csSup ⟨d, dSr⟩ hy.2
      exact hb'.2.2 y ⟨by linarith, hlt⟩
  refine ⟨(a, b), ⟨za, by linarith, bz, fun y hy y' hy' => by rw [const y hy, const y' hy'],
    fun a' b' ha' hb' hsub hc' => ?_⟩, by simp only; linarith, by simp only; linarith⟩
  obtain ⟨la, rb⟩ := (Ioo_subset_Ioo_iff (by linarith)).1 hsub
  have xin : x ∈ Ioo a' b' := ⟨by linarith, by linarith⟩
  have val : ∀ y ∈ Ioo a' b', ρ y = ρ x := fun y hy => hc' y hy x xin
  refine ⟨le_antisymm la (csInf_le bddL ⟨ha', by linarith, fun y hy => val y ⟨hy.1, ?_⟩⟩),
    le_antisymm (le_csSup bddR ⟨by linarith, hb', fun y hy => val y ⟨?_, hy.2⟩⟩) rb⟩
  · linarith [hy.2]
  · linarith [hy.1]

/-- At least `m` pieces when `ρ` is locally constant at `m` increasing interior points whose
consecutive values differ. -/
theorem le_encard_pieces (m : ℕ) (y : ℕ → ℝ) (mono : ∀ k, k + 1 < m → y k < y (k + 1))
    (mem : ∀ k < m, y k ∈ Ioo z₀ z₁) (loc : ∀ k < m, ∀ᶠ x in 𝓝 (y k), ρ x = ρ (y k))
    (alt : ∀ k, k + 1 < m → ρ (y k) ≠ ρ (y (k + 1))) :
    (m : ℕ∞) ≤ (pieces ρ z₀ z₁).encard := by
  have strict : ∀ i j, i < j → j < m → y i < y j := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | h
      · exact (ih h (by omega)).trans (mono j hj)
      · subst h
        exact mono i hj
  have ex : ∀ k : Fin m, ∃ q ∈ pieces ρ z₀ z₁, q.1 < y k ∧ y k < q.2 := fun k =>
    exists_piece (mem k k.2) (loc k k.2)
  choose f hf hlo hhi using ex
  have step : ∀ k : Fin m, ∀ hk : k.1 + 1 < m, (f k).2 ≤ y (k.1 + 1) := by
    intro k hk
    by_contra hlt
    push Not at hlt
    have h₁ : y k ∈ Ioo (f k).1 (f k).2 := ⟨hlo k, hhi k⟩
    have h₂ : y (k.1 + 1) ∈ Ioo (f k).1 (f k).2 :=
      ⟨(hlo k).trans (mono k hk), hlt⟩
    exact alt k hk ((hf k).2.2.2.1 _ h₁ _ h₂)
  have smono : StrictMono fun k : Fin m => (f k).2 := by
    intro i j hij
    have hij' : i.1 < j.1 := hij
    have hs := step i (by omega)
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij') with e | lt
    · have : y (i.1 + 1) = y j := by rw [show i.1 + 1 = j.1 from e]
      linarith [hhi j]
    · linarith [strict (i.1 + 1) j lt j.2, hhi j]
  have inj : Function.Injective f := fun i j e => smono.injective (by simp only [e])
  calc (m : ℕ∞) = (range f).encard := by
        rw [← image_univ, inj.encard_image, encard_univ, ENat.card_eq_coe_fintype_card,
          Fintype.card_fin]
    _ ≤ (pieces ρ z₀ z₁).encard := encard_le_encard (range_subset_iff.2 hf)

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount
