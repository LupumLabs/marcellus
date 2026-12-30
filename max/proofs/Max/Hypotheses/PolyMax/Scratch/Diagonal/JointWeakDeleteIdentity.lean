import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCorrection

/-! # Exact change of total root count from either orientation

At any regular interior time, twice the difference between the
counts lost and created in either sign equals the total deficit.
At the shortened endpoint the correction is the relative sign of
the donor. Selecting the opposite sign gives a one-unit saving.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteIdentity

open Electrostatics Challenge Index
open JointWeakDeleteRoute JointWeakDeleteMerge JointWeakDeleteTips
open JointWeakDeleteGeneric JointWeakDeleteFamily JointWeakDeleteInventory
open JointWeakDeleteIndex JointWeakDeleteSigned JointWeakDeleteFlux
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n} {t : unitInterval}

theorem slice (r : Ready p q) (d : Directed q i j) (ht : t < 1)
    (reg : Regular p (w q (merge q i j) t)) (σ : Bool) :
    let Q := w q (merge q i j) t
    (all p q).card + 2 * (side p Q (created p q i j t p Q) σ).card =
      (all p Q).card + 2 * (side p q (removed p q i j t) σ).card := by
  have h := account (i := i) (j := j) (t := t) r reg rfl (fun _ => id) σ
  dsimp only at h ⊢
  rw [JointWeakDeleteCorrection.interior r d ht reg,sub_self,mul_zero,add_zero] at h
  exact_mod_cast h

theorem terminal (r : Ready p q) (d : Directed q i j) :
    removed p q i j 1 = lost r d := by
  ext x
  rw [removed,Finset.mem_sdiff,JointWeakDeleteUnbroken.alive r d,listed]
  constructor
  · rintro ⟨old,no⟩
    by_contra miss
    exact no ⟨old,fun ⟨u,z,_,hit⟩ => miss ⟨u,z,hit⟩⟩
  rintro ⟨u,z,h,f⟩
  exact ⟨(JointWeakDeletePartition.member r.prepared.initial).mpr h.1,
    fun ex => ex.2 ⟨u,z,unitInterval.le_one u,h,f⟩⟩

variable {m : ℕ} {P : Fin (m+1) → Space} {Q : Fin (m+1) → ℝ} {a b : Fin (m+1)}

theorem exact_count (r : Ready P Q) (d : Directed Q a b) (σ : Bool) :
    let B := drop P (merge Q a b) a
    ((all P Q).card : ℝ) + 2 * (freshSide P Q a b σ).card =
      (all B.1 B.2).card + 2 * (lostSide r d σ).card + sign σ * orientation (Q a) := by
  let B := drop P (merge Q a b) a
  have same : field B.1 B.2 = field P (w Q (merge Q a b) 1) := by
    funext y
    rw [last,field,field,Fin.sum_univ_succAbove (n := m) _ a]
    simp only [Electrostatics.weight,zero Q d.ne,zero_div,zero_smul,zero_add,
      B,drop,Function.comp_apply]
  have reg : Regular B.1 B.2 := (JointWeakDeleteActual.legal r.prepared.inj r.prepared.active
    r.net d.ne (r.active a b) (r.endpoint a b)).regular
  have carry (x) (h : Equilibrium P (w Q (merge Q a b) 1) x) : Equilibrium B.1 B.2 x :=
    ⟨fun k => h.1 (a.succAbove k),(congrFun same x).trans h.2⟩
  have eq := account r reg same carry σ
  dsimp only at eq
  rw [terminal r d,JointWeakDeleteCorrection.endpoint r d] at eq
  exact eq

def opposite (y : ℝ) : Bool := decide (y < 0)

theorem saving (r : Ready P Q) (d : Directed Q a b) :
    let B := drop P (merge Q a b) a
    let σ := opposite (Q a)
    (all P Q).card + 1 + 2 * (freshSide P Q a b σ).card =
      (all B.1 B.2).card + 2 * (lostSide r d σ).card := by
  have pay : sign (opposite (Q a)) * orientation (Q a) = -1 := by
    rcases (r.prepared.active a).lt_or_gt with h|h <;>
      simp [opposite,sign,orientation,h,h.not_gt]
  have eq := exact_count r d (opposite (Q a))
  dsimp only at eq ⊢
  rw [pay] at eq
  have val := eq_sub_iff_add_eq.mp (by simpa only [sub_eq_add_neg] using eq :
    ((all P Q).card : ℝ) + 2 * (freshSide P Q a b (opposite (Q a))).card =
      ((all (drop P (merge Q a b) a).1 (drop P (merge Q a b) a).2).card : ℝ) +
        2 * (lostSide r d (opposite (Q a))).card - 1)
  rw [add_right_comm]
  exact_mod_cast val

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteIdentity
