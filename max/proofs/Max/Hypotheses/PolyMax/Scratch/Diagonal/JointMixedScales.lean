import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedThreshold
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedQuiet

/-! # Testing several fold precisions on one fixed set of starts

Each pair (L,t) pays for up to t components in a region at precision
2^(-L). For positive capacity first remove components with a
regular observation at L bits. The labels then inspect the remaining
folds and starts. The original sample, exclusions and bearing stay
fixed for both the single donor and the entire star.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedScales

open Electrostatics JointMixedNetwork JointMixedRegions JointMixedMinority JointMixedStar
open JointMixedPeel
open scoped Classical

set_option autoImplicit false
noncomputable section

abbrev Tests := Finset (ℕ × ℕ)
abbrev Tag (n : ℕ) := Σ _ : ℕ × ℕ, Edge n
abbrev Mark (n : ℕ) := Space ⊕ Tag n

variable {n k : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
  {T : Finset Space} {I : Finset (Fin n)} {S : Tests} {F : Finset (Edge n)}

def pairs (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (I : Finset (Fin n)) : Finset (Edge n) := I.sigma fun i => mixed p q i j T

omit [NeZero n] in
theorem sub (hi : I ⊆ senders j) : pairs p q j T I ⊆ pool p q j T := by
  intro e he
  exact Finset.mem_sigma.mpr ⟨hi (Finset.mem_sigma.mp he).1,(Finset.mem_sigma.mp he).2⟩

def visiting (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (L : ℕ) (U C : Block) :=
  Visits p q i j L C U

def atFold (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (S : Tests)
    (a : Tag n) (e : Edge n) :=
  a.1 ∈ S ∧ e.1 = a.2.1 ∧ visiting p q a.2.1 j a.1.1 a.2.2 e.2

def incident (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space) (S : Tests) :
    Mark n → Edge n → Prop := Sum.elim (atRoot T) (atFold p q j S)

def cap (n k : ℕ) : Mark n → ℕ := Sum.elim (fun _ => k) (fun a => a.1.2)

def cost (S : Tests) := ∑ a ∈ S, (a.1+1)^3 * a.2

structure AtScales (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (I : Finset (Fin n)) (k : ℕ) (S : Tests) (F : Finset (Edge n)) : Prop where
  mixed : F ⊆ pairs p q j T I
  quiet : ∀ e ∈ F, ∀ a ∈ S, 0 < a.2 → ¬ JointMixedQuiet.Flag p q e.1 j a.1 e.2
  roots : ∀ e ∈ F, ∀ x ∈ starts T e.2, k < (donors T x F).card
  folds : ∀ e ∈ F, ∀ a ∈ S, ∀ U, visiting p q e.1 j a.1 U e.2 →
    a.2 < ((slice F e.1).filter (visiting p q e.1 j a.1 U)).card

theorem stable (hi : I ⊆ senders j) (h : F ⊆ pairs p q j T I)
    (quiet : ∀ e ∈ F, ∀ a ∈ S, 0 < a.2 → ¬ JointMixedQuiet.Flag p q e.1 j a.1 e.2)
    (dense : DenseAt (incident p q j T S) (cap n k) F) : AtScales p q j T I k S F := by
  refine ⟨h,quiet,?_,?_⟩
  · intro e he x hx
    rw [distinct (h.trans (sub hi))]
    exact dense (.inl x) e he hx
  intro e he a ha U hit
  let t : Tag n := ⟨a,⟨e.1,U⟩⟩
  have pay : a.2 < (F.filter (atFold p q j S t)).card :=
    dense (.inr t) e he ⟨ha,rfl,hit⟩
  refine pay.trans_le (Finset.card_le_card_of_injOn Sigma.snd ?_ ?_)
  · rintro ⟨l,D⟩ hd
    obtain ⟨g,_,eq,visit⟩ := Finset.mem_filter.mp hd
    change l = e.1 at eq
    subst l
    exact Finset.mem_filter.mpr ⟨in_slice.mpr g,visit⟩
  rintro ⟨l,D⟩ hd ⟨m,C⟩ hc eq
  have f : l = m := (Finset.mem_filter.mp hd).2.2.1.trans (Finset.mem_filter.mp hc).2.2.1.symm
  change D = C at eq
  subst l D
  rfl

theorem original (hi : I ⊆ senders j) (h : AtScales p q j T I k S F)
    (base : (JointPolynomialPrice.linear n,n^51) ∈ S) :
    JointMixedNetworkTarget.Supported p q j T k F :=
  ⟨h.mixed.trans (sub hi),h.roots,fun e he => h.folds e he _ base⟩

omit [NeZero n] in
theorem singleton (i : Fin n) (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n)
    (T : Finset Space) :
    (pairs p q j T {i}).card = (mixed p q i j T).card := by
  rw [pairs,Finset.card_sigma,Finset.sum_singleton]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedScales
