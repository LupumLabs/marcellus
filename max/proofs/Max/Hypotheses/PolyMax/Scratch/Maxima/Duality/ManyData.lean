import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ManyJets
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Actual

/-! # Restricting physical configurations to a reweighted subset

The strict side is fixed by a marked position and a tangent normal to the
marked line. The number of positive sources in that side cannot increase.
The prescribed maxima keep their original positions, gradients and Hessians.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ManyData

open Electrostatics Challenge Jet Actual Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n m r : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l : Fin n}
  {v e : Space} {b : ℝ}

/-- Data for a specified orientation of the two negative sites. -/
structure System (p : Fin n → Space) (q : Fin n → ℝ) (k l : Fin n)
    (v : Space) (b : ℝ) (e : Space) : Prop where
  inj : Function.Injective p
  ne : k ≠ l
  left : q k < 0
  right : q l < 0
  pos : ∀ i, i ≠ k → i ≠ l → 0 < q i
  unit : ‖v‖ = 1
  level : ∀ i, ⟪v, p i⟫ = b
  tangent : ⟪v, e⟫ = 0
  perp : ⟪e, p l - p k⟫ = 0
  nonzero : e ≠ 0

/-- Positive sources in the selected open half-plane. -/
def near (p : Fin n → Space) (q : Fin n → ℝ) (o e : Space) :=
  {i | 0 < q i ∧ 0 < ⟪e, p i - o⟫}

/-- Nondegenerate maxima in the same open half-plane. -/
def peaks (p : Fin n → Space) (q : Fin n → ℝ) (v : Space) (b : ℝ) (o e : Space) :=
  {x | (x ∈ equilibria q p ∧ ⟪v, x⟫ = b ∧ ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 →
      iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0) ∧ 0 < ⟪e, x - o⟫}

variable {f : Fin m ↪ Fin n} {a : Fin m → ℝ} {s t : Fin m}

/-- Deleting labels and positively reweighting the rest preserves the system
as long as both negative marks were kept. -/
theorem System.restrict (h : System p q k l v b e)
    (hs : f s = k) (ht : f t = l) (ha : ∀ i, 0 < a i) :
    System (p ∘ f) (fun i => a i * q (f i)) s t v b e := by
  refine ⟨h.inj.comp f.injective, fun e => h.ne (hs.symm.trans ((congrArg f e).trans ht)),
    mul_neg_of_pos_of_neg (ha _) (hs.symm ▸ h.left),
    mul_neg_of_pos_of_neg (ha _) (ht.symm ▸ h.right), ?_, h.unit, fun i => h.level (f i),
    h.tangent, ?_, h.nonzero⟩
  · intro i hi hj
    exact mul_pos (ha _) (h.pos _ (fun he => hi (f.injective (he.trans hs.symm)))
      (fun he => hj (f.injective (he.trans ht.symm))))
  · simpa only [Function.comp_apply, hs, ht] using h.perp

/-- Charge signs and the side of each retained position are unchanged. -/
theorem near_le (f : Fin m ↪ Fin n) (ha : ∀ i, 0 < a i) (o : Space) :
    (near (p ∘ f) (fun i => a i * q (f i)) o e).encard ≤ (near p q o e).encard := by
  refine encard_le_encard_of_injOn (f := f) ?_ f.injective.injOn
  intro i hi
  exact ⟨pos_of_mul_pos_right hi.1 (ha i).le, hi.2⟩

/-- If the original list hosts all the given maxima, the shorter one can
retain them with the same gradients and Hessians. -/
theorem compress (h : System p q k l v b e) (j : Fin r) (x : Fin r → Space)
    (hx : ∀ i, x i ∈ peaks p q v b (p k) e) (B : Axes v) :
    ∃ (m : ℕ) (_ : m ≤ 5 * r) (f : Fin m ↪ Fin n) (Q : Fin m → ℝ) (s t : Fin m),
      f s = k ∧ f t = l ∧ System (p ∘ f) Q s t v b e ∧
        (near (p ∘ f) Q (p (f s)) e).encard ≤ (near p q (p k) e).encard ∧
        (∀ i, x i ∈ peaks (p ∘ f) Q v b (p (f s)) e) ∧
        ∀ i, load (coord B ∘ (p ∘ f)) (coord B (x i)) Q =
          load (coord B ∘ p) (coord B (x i)) q := by
  have good (i : Fin r) := max_of_crest B h.level (hx i).1.2.1 (hx i).1.1 (hx i).1.2.2
  have off (i) (u) : x i ≠ p u := (mem_iff.mp (hx i).1.1).1 u
  have away (u) : (coord B ∘ p) u ≠ (coord B ∘ x) j :=
    coord_ne B (h.level u) (hx j).1.2.1 (off j u).symm
  obtain ⟨m, bound, f, a, s, t, hs, ht, ha, eq⟩ :=
    ManyJets.marked (x := coord B ∘ x) (fun i hi hj => (h.pos i hi hj).le) j away (good j)
  have sys := h.restrict hs ht ha
  refine ⟨m, bound, f, _, s, t, hs, ht, sys, ?_, ?_, eq⟩
  · rw [hs]
    exact near_le f ha (p k)
  intro i
  have jet := (eq i).symm ▸ good i
  obtain ⟨crit, down⟩ :=
    crest_of_max B sys.level (hx i).1.2.1 (fun u => off i (f u)) jet
  rw [hs]
  exact ⟨⟨crit, (hx i).1.2.1, down⟩, (hx i).2⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ManyData
