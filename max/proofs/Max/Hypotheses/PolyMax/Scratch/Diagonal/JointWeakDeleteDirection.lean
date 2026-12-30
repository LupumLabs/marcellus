import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteActual

/-! # Full-measure simplicity on all the transfer lines

The displacement parameter s is the actual quantity transferred.
The physical segment uses s = t qᵢ and may be negatively oriented.
The site-independent direction is fixed before the generic translation.
Endpoint regularity uses a separate transversality argument, valid
despite the erased strength.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteDirection

open Electrostatics Challenge SignSpread MeasureTheory Set
open JointWeakDeleteMerge JointWeakDeleteTips JointWeakDeleteSpine JointWeakDeleteIndex

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}

def step (i j : Fin n) (s : ℝ) := Generic.axis j s - Generic.axis i s
def path (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (s : ℝ) :=
  (p,q) + step i j s

theorem smooth (i j : Fin n) : ContDiff ℝ 1 (step i j) :=
  (Generic.smooth j).sub (Generic.smooth i)

theorem segment (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (t : ℝ) :
    path p q i j (t * q i) = (p,load q (merge q i j) t) := by
  refine Prod.ext (by simp [path,step,Generic.axis]) ?_
  funext k
  simp only [path,step,Generic.axis,Prod.snd_add,Prod.snd_sub,Pi.add_apply,Pi.sub_apply,
    Pi.single_apply,load,Pi.smul_apply,smul_eq_mul,merge,RaySignedPlan.add,edge,Fin.sum_univ_one]
  split_ifs <;> ring

def Smooth (p : Fin n → Space) (q : Fin n → ℝ) :=
  ∀ i j, Directed q i j → ∀ t ∈ Ico (0:ℝ) 1, Folds.Simple (path p q i j) (t*q i)

theorem all_lines :
    ∀ᵐ A : Path.P n ∂volume, Path.Good A → Smooth A.1 A.2 := by
  have generic := ae_all_iff.mpr fun i : Fin n => ae_all_iff.mpr fun j : Fin n =>
    Folds.ae_simple_one (step i j) (smooth i j)
  filter_upwards [generic] with A good ok i j dir t ht
  apply good i j
  change Path.Good (path A.1 A.2 i j _)
  rw [segment]
  exact ⟨ok.injective,nonzero ok.active dir ht,(no_loss ..).trans_ne ok.mass,ok.span⟩

theorem all_ends (hn : 3 ≤ n) :
    ∀ᵐ A : Path.P n ∂volume, (∀ k, A.2 k ≠ 0) →
      ∀ i j, Regular A.1 (merge A.2 i j) := by
  have generic := ae_all_iff.mpr fun i : Fin n => ae_all_iff.mpr fun j : Fin n =>
    GenericField.regular (JointWeakDeleteBackground.smooth i j)
  filter_upwards [generic] with A good active i j
  obtain ⟨k,ki,kj⟩ := JointWeakDeleteBackground.third hn i j
  exact good i j ⟨k,(unchanged A.2 ki kj).trans_ne (active k)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteDirection
