import Mhd.Bridges.HallContrastAeneasBridge
import Mhd.Frontiers.HallProfileRates
import Mhd.Frontiers.HallSplitProfile

/-! The common and split profile grids have different maximal contrasts.
Only the common witness here covers its entire subcritical interval. -/

open Aeneas Aeneas.Std Result
namespace Mhd.HallContrastReplay

open Mhd.Generated.HallContrast.hall_contrast.kernel

def frontierDesign : Design :=
  ⟨15063#i16, (-19694)#i16, 29711#i16, 20039#i16, 58474#u16⟩

theorem frontier_accepted :
    verify ⟨113#u8,215#u8,230#u8⟩ frontierDesign = .ok (.Ok ()) := by rfl

theorem admissible_contrast (p : Profile) (hd : 0 < p.contrast_den.val) :
    contrast p < HallContrast.critical ↔ contrast p ≤ 113/215 :=
  HallContrast.small_denominator_iff _ _ hd (by scalar_tac)

theorem contrast_bound {p : Profile} {w : Design} (h : verify p w = .ok (.Ok ())) :
    contrast p ≤ 113/215 := by
  apply (admissible_contrast p (accepted h).1).mp
  exact HallContrast.common_lt_critical (by unfold contrast; positivity) (common_of_accept h).weak

private theorem profile230 :
    HallContrast.Strict (decode frontierDesign) (113/215) ((230:ℝ)^2)⁻¹ := by
  have h := (accepted frontier_accepted).2.2.2
  change HallContrast.Strict (decode frontierDesign) (((113:ℕ):ℝ)/((215:ℕ):ℝ)) (((230:ℕ):ℝ)^2)⁻¹ at h
  simpa only [Nat.cast_ofNat] using h

/-- No loss of contrast coverage on the profile grid at rates 230 through 255. -/
theorem universal_design (p : Profile) (hl : 230 ≤ p.rate.val) :
    verify p frontierDesign = .ok (.Ok ()) ↔
      0 < p.contrast_den.val ∧ contrast p < HallContrast.critical := by
  constructor
  · intro h
    have hd := (accepted h).1
    exact ⟨hd,(admissible_contrast p hd).mpr (contrast_bound h)⟩
  · rintro ⟨hd,hc⟩
    refine accepts_iff.mpr ⟨hd,by decide,by omega,?_⟩
    have h := profile230.interpolate (by norm_num) (by unfold contrast; positivity)
      ((admissible_contrast p hd).mp hc)
    exact h.raise_rate (by norm_num) (by exact_mod_cast hl)

/-- At the maximal contrast no change of encoded design closes the
four-rate gap to real storage. -/
theorem maximal_contrast_rates (p : Profile) (hd : 0 < p.contrast_den.val)
    (hc : contrast p = 113/215) :
    (∃ w, verify p w = .ok (.Ok ())) ↔ 230 ≤ p.rate.val := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨_,hq,hl,h⟩ := accepted hw
    rw [hc] at h
    have hq' : (w.denominator.val : ℤ) ≤ 65535 := by scalar_tac
    have hn : 0 < (p.rate.val : ℝ) := by exact_mod_cast (show 0 < p.rate.val by omega)
    have he := HallContrast.grid_rate_lower
      (x := w.x.val) (y := w.y.val) (z := w.z.val) (w := w.difference.val)
      (by omega) hq' hn (by simpa only [decode,Int.cast_natCast] using h)
    have : 229 < p.rate.val := by exact_mod_cast he
    omega
  · intro hl
    exact ⟨_,(universal_design p hl).mpr ⟨hd,(admissible_contrast p hd).mpr hc.le⟩⟩

def splitFrontierDesign : SplitDesign :=
  ⟨⟨15055#i16, (-19894)#i16, 29710#i16, 19840#i16, 58614#u16⟩, 14654#i16, (-19710)#i16⟩

theorem split_frontier_accepted :
    verify_split ⟨43#u8,81#u8,198#u8⟩ splitFrontierDesign = .ok (.Ok ()) := by rfl

/-- A fixed split witness need not remain feasible at smaller contrast. -/
theorem split_interpolation_fails :
    verify_split ⟨43#u8,81#u8,198#u8⟩ splitFrontierDesign = .ok (.Ok ()) ∧
    verify_split ⟨0#u8,81#u8,198#u8⟩ splitFrontierDesign = .ok (.Err .FastMode) :=
  ⟨split_frontier_accepted,rfl⟩

open HallSixLayer Locality

/-- Greatest attainable contrast on the profile grid. The upper bound
allows arbitrary real designs. The witness uses the actual field widths. -/
theorem split_maximum :
    IsGreatest {c : ℝ | ∃ p w, contrast p = c ∧ verify_split p w = .ok (.Ok ())} (43/81) := by
  constructor
  · exact ⟨⟨43#u8,81#u8,198#u8⟩,_,by norm_num [contrast],split_frontier_accepted⟩
  · rintro _ ⟨p,w,rfl,h⟩
    have hl : p.rate.val ≤ 255 := by scalar_tac
    exact split_profile_bound (split_accepts_iff.mp h).1 (by scalar_tac)
      (by exact_mod_cast hl) (nearest_of_accept h)

/-- The same profile separates the two physical symmetry requirements
even if ambient storage may use any positive real rate. -/
theorem split_separation :
    Nearest true (43/81) 198 ∧
      ¬ ∃ l, 0 < l ∧ ∃ A, AmbientSymm A ∧ RangeOne A ∧ Feasible false (43/81) l A := by
  constructor
  · simpa [contrast] using nearest_of_accept split_frontier_accepted
  · rw [finite_ambient_iff (by norm_num)]
    have hu := HallContrast.critical_bracket.2
    unfold HallContrast.hi at hu
    linarith only [hu]

end Mhd.HallContrastReplay
