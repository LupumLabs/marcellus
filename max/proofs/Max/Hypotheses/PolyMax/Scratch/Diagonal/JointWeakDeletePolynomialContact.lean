import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePolynomialStep

/-! # Charges for opposite roots on one moving array

The test compares pairs on the actual zero set, with the vanishing
pole included at final time. Its connected sets need not be disjoint.
Only the original observations are required to be distinct. A pair
may pass through several singular events.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePolynomialContact

open Electrostatics Challenge SignSpread
open JointWeakDeleteGeneric JointWeakDeleteMerge JointWeakDeleteTips
open JointWeakDeleteFamily JointWeakDeleteIndex JointWeakDeleteContact
open JointWeakDeletePolynomialStep JointWeakDeletePairs JointWeakDeleteSpine

set_option autoImplicit false
noncomputable section

variable {n m k L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}

/-- Both observations are old roots, with opposite Jacobian signs. -/
def Link (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (x y : Space) :=
  Equilibrium p q x ∧ Equilibrium p q y ∧ 0 < jac p q x ∧ jac p q y < 0 ∧
    ∃ K ⊆ surface p q (merge q i j), IsCompact K ∧ IsConnected K ∧
      ((0:ℝ),x) ∈ K ∧ ((0:ℝ),y) ∈ K

/-- The opposite endpoints are automatically disjoint by their signs. -/
def Packed (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (k : ℕ) :=
  ∃ f g : Fin k → Space, Function.Injective f ∧ Function.Injective g ∧
    ∀ a, Link p q i j (f a) (g a)

theorem packing (r : Ready p q) (d : Directed q i j) :
    Packed p q i j (capacity p q i j) := by
  obtain ⟨C⟩ := attained p q i j
  exact ⟨C.f,C.g,C.left,C.right,fun a =>
    ⟨(C.roots a).1,(C.roots a).2,(C.signs a).1,(C.signs a).2,
      C.physical r.prepared.inj r.prepared.active r.net d a⟩⟩

theorem size (r : Ready p q) (h : Packed p q i j k) : k ≤ maxCount n := by
  obtain ⟨f,_,inj,_,links⟩ := h
  let g : Fin k → all p q := fun a =>
    ⟨_,(JointWeakDeletePartition.member r.prepared.initial).mpr (links a).1⟩
  have mono : Function.Injective g := fun _ _ e => inj (congrArg Subtype.val e)
  have small : k ≤ (all p q).card := by simpa using Fintype.card_le_of_injective g mono
  exact small.trans (JointWeakDeleteDebit.limit r.prepared.inj r.prepared.active)

/-- One common set of charged observations suffices even when a single
physical component contains many possible pairs. -/
theorem cover (h : Packed p q i j k) {S : Finset Space}
    (hit : ∀ x y, Link p q i j x y → x ∈ S ∨ y ∈ S) : k ≤ S.card := by
  classical
  obtain ⟨f,g,fi,gi,h⟩ := h
  let pick : Fin k → S := fun a => if ha : f a ∈ S then ⟨_,ha⟩
    else ⟨_,(hit _ _ (h a)).resolve_left ha⟩
  have ne (a b) : f a ≠ g b := by
    intro eq
    exact (h b).2.2.2.1.not_ge (eq ▸ (h a).2.2.1.le)
  have mono : Function.Injective pick := by
    intro a b eq
    have same := congrArg Subtype.val eq
    unfold pick at same
    split_ifs at same
    · exact fi same
    · exact (ne a b same).elim
    · exact (ne b a same.symm).elim
    · exact gi same
  simpa using Fintype.card_le_of_injective pick mono

theorem actual {p : Fin (m+1) → Space} {q : Fin (m+1) → ℝ} {i j : Fin (m+1)}
    (hm : 0 < m) (r : Ready p q) (d : Directed q i j)
    (cost : 2 * capacity p q i j + 1 ≤ L) : Survives p q i j L := by
  let A := drop p (merge q i j) i
  have good := JointWeakDeleteActual.legal r.prepared.inj r.prepared.active r.net
    d.ne (r.active i j) (r.endpoint i j)
  obtain ⟨reg,le⟩ := JointWeakDeleteActual.exact_count hm r.prepared.inj
    r.prepared.active r.net r.prepared.initial d (r.active i j) (r.endpoint i j)
  have enough : (all p q).card - L ≤ (all A.1 A.2).card := by
    change (all p q).card ≤ (all A.1 A.2).card + 2 * capacity p q i j + 1 at le
    omega
  let f := (all A.1 A.2).equivFin.symm
  let g := Fin.castLEEmb enough
  exact ⟨good,fun a => (f (g a)).val,Subtype.val_injective.comp
    (f.injective.comp g.injective),fun a => reg _ (f (g a)).property⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePolynomialContact
