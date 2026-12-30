import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTrace

/-! # Normalizing the terminal time

A reachable critical point determines its own target. Rescale the time
interval so that this target occurs at the right endpoint. Only times up
to the first terminal time can occur on the initial component. Thus the
rescaling is valid even though the original problem left the high
truncation arbitrary.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayScale

open Electrostatics Level RayChart RayEnd RayCount RayTrace Set Filter Topology
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
  {v w : unitInterval → Space} {t : unitInterval} {c x : Space} {R : ℝ}

theorem change (h : unitInterval → unitInterval) (ct : Continuous h) (zero : h 0 = 0)
    (cv : Continuous v) (eq : ∀ u ≤ t, v u = w (h u))
    (base : x ∈ {y | Regular p q (v 0) y})
    (hit : Reaches (⟨(0,x),base⟩ : locus p q v) t c) :
    (h t,c) ∈ closure (connectedComponentIn (locus p q w) (0,x)) := by
  let a : locus p q v := ⟨(0,x),base⟩
  let G (u : RayTube.Point) := (h u.1,u.2)
  have cg : Continuous G := (ct.comp continuous_fst).prodMk continuous_snd
  have sub : G '' arc a ⊆ locus p q w := by
    rintro _ ⟨_,⟨b,hb,rfl⟩,rfl⟩
    have lt : time b < t := by
      change time b ∈ Iio t
      rw [← RayTerminal.times cv rfl hit]
      exact ⟨b,hb,rfl⟩
    change Regular p q (w (h (time b))) (point b)
    rw [← eq _ lt.le]
    exact reg b
  have init : ((0:unitInterval),x) ∈ G '' arc a :=
    ⟨_,⟨a,mem_connectedComponent,rfl⟩,Prod.ext zero rfl⟩
  have conn : IsPreconnected (arc a) :=
    isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have maps : MapsTo G (arc a) (connectedComponentIn (locus p q w) (0,x)) :=
    mapsTo_iff_image_subset.mpr
      ((conn.image G cg.continuousOn).subset_connectedComponentIn init sub)
  exact maps.closure cg hit.2.2

def intervalMap (s : ℝ) (u : unitInterval) : unitInterval :=
  projIcc 0 1 zero_le_one ((u:ℝ)*s)

theorem continuous (s : ℝ) : Continuous (intervalMap s) :=
  continuous_projIcc.comp (continuous_subtype_val.mul continuous_const)

theorem initial (s : ℝ) : intervalMap s 0 = 0 := by
  unfold intervalMap
  rw [show ((0:unitInterval):ℝ) = 0 by rfl,zero_mul,projIcc_of_mem _ (by simp)]
  rfl

theorem rescale (s : ℝ) (pos : 0 < s) (endpt : (t:ℝ)*s ≤ 1) (u : unitInterval) (le : u ≤ t) :
    (intervalMap s u : ℝ) = (u:ℝ)*s := by
  have mem : (u:ℝ)*s ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (unitInterval.nonneg _) pos.le,
      (mul_le_mul_of_nonneg_right (show (u:ℝ) ≤ t from le) pos.le).trans endpt⟩
  simp only [intervalMap,projIcc_of_mem _ mem]

theorem normalized (s : Sample p q 0 z) (j : Fin m) (pos : 0 < t)
    (hit : Reaches (starts (RayDirection.path c R) (RayDirection.sample c R s) j) t x) :
    ((1:unitInterval),x) ∈ closure (route p q (z j) (field p q x)) := by
  have tp : 0 < (t:ℝ) := pos
  have value := hit.2.1
  have inv := rescale (t:ℝ)⁻¹ (inv_pos.mpr tp) (mul_inv_cancel₀ tp.ne').le
  have last : intervalMap (t:ℝ)⁻¹ t = 1 := Subtype.ext ((inv t le_rfl).trans
    (mul_inv_cancel₀ tp.ne'))
  have eq (u) (le : u ≤ t) :
      RayDirection.path c R u = RayTube.path (field p q x) (intervalMap (t:ℝ)⁻¹ u) := by
    rw [value,RayTube.path,inv u le,RayDirection.path,RayDirection.path,smul_smul]
    congr 1
    field_simp
  have ct : Continuous (RayDirection.path c R) := by unfold RayDirection.path; fun_prop
  rw [← last]
  exact change _ (continuous _) (initial _) ct eq (RayDirection.sample c R s |>.reg j) hit

theorem extend (s : Sample p q 0 z) (j : Fin m) (crit : Discriminant.critical p q x)
    (r : ℝ) (pos : 0 < r) (val : field p q x = r • c)
    (hit : ((1:unitInterval),x) ∈ closure (route p q (z j) (field p q x))) :
    RayDirection.Accessible c s x := by
  let v := RayTube.path (field p q x)
  let w := RayDirection.path c (2*r)
  have base : Regular p q (v 0) (z j) := by simpa [v,RayTube.path] using s.reg j
  have endpt : Reaches (⟨(0,z j),base⟩ : locus p q v) 1 x := by
    refine ⟨crit,by simp [v,RayTube.path],?_⟩
    rw [route,connectedComponentIn_eq_image (show ((0:unitInterval),z j) ∈ locus p q v
      from base)] at hit
    exact hit
  let h := intervalMap (1/2)
  have inv := rescale (t := 1) (1/2) (by norm_num) (by norm_num)
  have eq (u) (le : u ≤ 1) : v u = w (h u) := by
    unfold v w h
    rw [RayTube.path,RayDirection.path,inv u le,val,smul_smul]
    congr 1
    ring
  have inside : h 1 ∈ Ioo (0:unitInterval) 1 := by
    change 0 < (h 1:ℝ) ∧ (h 1:ℝ) < 1
    unfold h
    rw [inv _ le_rfl]
    norm_num
  have result := change h (continuous _) (initial _) (RayTube.time_cont _) eq base endpt
  have start := (RayDirection.sample c (2*r) s).reg j
  rw [connectedComponentIn_eq_image
    (show ((0:unitInterval),z j) ∈ locus p q w from start)] at result
  exact ⟨2*r,by positivity,j,h 1,inside,crit,endpt.2.1.trans (eq _ le_rfl),result⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayScale
