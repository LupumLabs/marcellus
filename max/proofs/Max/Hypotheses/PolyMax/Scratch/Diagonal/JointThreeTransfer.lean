import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeResidue

/-! # Transfer polynomial identities at a variable scale

Evaluate each expression in the ring of moderate real sequences.
A residual of size at most the inverse of the index-th power
vanishes after reduction. All pointwise inequalities are preserved.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeTransfer

open Hyperreal Filter JointThreeScale JointThreeResidue
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {s : Scale}

def seq : (ℕ → ℝ) →+* ℝ* where
  toFun := ofSeq
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def terms (s : Scale) := s.ring.toSubring.comap seq

def pack (s : Scale) (x : ℕ → ℝ) (h : ∀ i, |x i| ≤ s.val i) : ↥(terms s) := by
  refine ⟨x,show seq x ∈ s.ring from ⟨1,?_⟩⟩
  rw [pow_one,abs_le]
  exact ⟨ofSeq_le_ofSeq.mpr (Eventually.of_forall fun i => (abs_le.mp (h i)).1),
    ofSeq_le_ofSeq.mpr (Eventually.of_forall fun i => (abs_le.mp (h i)).2)⟩

def view (s : Scale) (i : ℕ) : ↥(terms s) →+* ℝ :=
  (Pi.evalRingHom (fun _ : ℕ => ℝ) i).comp (terms s).subtype

@[simp] theorem view_pack (x : ℕ → ℝ) (h : ∀ i, |x i| ≤ s.val i) (i : ℕ) :
    view s i (pack s x h) = x i := rfl

def lift (s : Scale) : ↥(terms s) →+* s.Part where
  toFun x := ⟨seq x.val,x.property⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def image (s : Scale) := reduce.comp (lift s)

theorem order {x y : ↥(terms s)} (h : ∀ i, view s i x ≤ view s i y) :
    image s x ≤ image s y :=
  JointThreeResidue.mono (ofSeq_le_ofSeq.mpr (Eventually.of_forall h) :
    ofSeq x.val ≤ ofSeq y.val)

theorem vanish {x : ↥(terms s)} (h : ∀ i, |view s i x| ≤ (s.val i^i)⁻¹) :
    image s x = 0 := by
  apply JointThreeResidue.zero.mpr
  intro d
  have ev : ∀ᶠ i in hyperfilter ℕ, |(x.val * s.val^d) i| < 1 := by
    filter_upwards [(eventually_gt_atTop d).filter_mono Nat.hyperfilter_le_atTop] with i hi
    have big : 1 < s.val i := lt_of_lt_of_le (by norm_num) (s.low i)
    have pos : 0 < s.val i := zero_lt_one.trans big
    change |view s i x * (s.val i)^d| < 1
    rw [abs_mul,abs_of_pos (pow_pos pos _)]
    apply (mul_le_mul_of_nonneg_right (h i) (pow_pos pos d).le).trans_lt
    rwa [inv_mul_lt_iff₀ (pow_pos pos _),mul_one,pow_lt_pow_iff_right₀ big]
  rw [← abs_of_pos (pow_pos s.pos d),← abs_mul]
  change |ofSeq (x.val * s.val^d)| < 1
  exact abs_lt.mpr ⟨ofSeq_lt_ofSeq.mpr (ev.mono fun _ hi => (abs_lt.mp hi).1),
    ofSeq_lt_ofSeq.mpr (ev.mono fun _ hi => (abs_lt.mp hi).2)⟩

theorem same {x y : ↥(terms s)} (h : ∀ i, |view s i x - view s i y| ≤ (s.val i^i)⁻¹) :
    image s x = image s y := by
  rw [← sub_eq_zero,← map_sub]
  exact vanish fun i => by rw [map_sub]; exact h i

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeTransfer
