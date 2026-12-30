import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWall
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesFrame

/-! # Keeping all closed inequalities of the fitted cones

A change of nearest site or of largest displacement coordinate can
be the first way that a new signed test becomes available. Retain
both types of inequalities, with ties. Off the sites the height is
then automatically positive.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointConeFace

open Electrostatics JointWall JointProbe JointBlocks JointPolynomial RayRationalFrame
open MvPolynomial Resolution.HeightApolloniusJet

set_option autoImplicit false
noncomputable section

abbrev Face (n : ℕ) := Fin n ⊕ Fin 3 × Bool

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space} {f : Chart n}

def coord (z : Space) (j : Fin 3 × Bool) := C (RayDial.sign j.2) * delta z j.1

def face (p : Fin n → Space) (f : Chart n) : Face n → Wall
  | .inl i => (square (p f.1) - square (p i),0)
  | .inr j => (coord (p f.1) j - coord (p f.1) f.2,0)

theorem degree (p : Fin n → Space) (f : Chart n) (i : Face n) :
    JointWall.Low (face p f i) 2 := by
  have lo (z : Space) (j : Fin 3 × Bool) : (coord z j).totalDegree ≤ 2 := by
    apply (totalDegree_mul ..).trans
    rw [totalDegree_C,zero_add]
    exact (delta_degree ..).trans (by decide)
  constructor
  · rcases i with i | j
    · exact (totalDegree_sub ..).trans (max_le (square_degree _) (square_degree _))
    exact (totalDegree_sub ..).trans (max_le (lo ..) (lo ..))
  · cases i <;> simp [face]

theorem sign_le (b : Bool) (z : ℝ) : RayDial.sign b * z ≤ |z| := by
  cases b <;> simp [RayDial.sign,le_abs_self,neg_le_abs]

theorem sides (p : Fin n → Space) (q : Fin n → ℝ) (f : Chart n) (x : Space) :
    (∀ i, value p q (face p f i) x ≤ 0) ↔
      (∀ i, dist x (p f.1) ≤ dist x (p i)) ∧
      (∀ k, |(x-p f.1) k| ≤ height p f x) := by
  have near (i) : value p q (face p f (.inl i)) x ≤ 0 ↔ dist x (p f.1) ≤ dist x (p i) := by
    simp only [value,face,JointProbe.read,map_zero,zero_mul,add_zero,map_sub,radius,
      vec.apply_symm_apply,sub_nonpos]
    exact sq_le_sq₀ dist_nonneg dist_nonneg
  have big (j : Fin 3 × Bool) : value p q (face p f (.inr j)) x ≤ 0 ↔
      RayDial.sign j.2 * (x-p f.1) j.1 ≤ height p f x := by
    simp only [value,face,coord,delta,JointProbe.read,map_zero,zero_mul,add_zero,map_sub,
      map_mul,eval_C,eval_X,sub_nonpos]
    rfl
  constructor
  · intro h
    refine ⟨fun i => (near i).mp (h _),fun k => ?_⟩
    rw [← RayDial.signed]
    exact (big (k,RayDial.slot _)).mp (h _)
  rintro ⟨a,b⟩ (i | j)
  · exact (near i).mpr (a i)
  apply (big j).mpr
  apply le_trans _ (b j.1)
  exact sign_le _ _

theorem fitted (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (f : Chart n) :
    (∀ i, value p q (face p f i) x ≤ 0) ↔ Fits p f x := by
  rw [sides]
  refine ⟨fun ⟨a,b⟩ => ?_,fun h => ⟨h.near,h.accept⟩⟩
  have nn := (abs_nonneg _).trans (b 0)
  have up : dist x (p f.1) ≤ 2 * height p f x := by
    apply le_of_sq_le_sq _ (by positivity)
    have h (j) := (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (b j) 2)
    rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    nlinarith only [h 0,h 1,h 2,sq_nonneg (height p f x)]
  have pos : 0 < height p f x := by linarith only [up,dist_pos.mpr (off f.1)]
  refine ⟨pos,a,?_,up,b⟩
  rw [dist_eq_norm]
  apply le_trans _ (PiLp.norm_apply_le (x-p f.1) f.2.1)
  rw [Real.norm_eq_abs,height]
  exact sign_le _ _

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointConeFace
