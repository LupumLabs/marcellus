import Navier.Evidence.Obligations
import Navier.Hall.Exact

/-!
# The physical Hall threshold

The abstract theorem consumes separate lower and upper certificates.
The concrete endpoint retains only the budget domain. The compiled
comparator is exercised separately and is absent from this inventory.
-/

namespace Navier.Evidence.Hall

open Lean Elab Command Obligations
open Navier.Analysis.Hall

set_option autoImplicit false

private def liveRow : Input := ⟨`hj, .domain, `hallLiveIndex⟩

def claims : List Claim := [
  ⟨``Grid.sample_bounds, [⟨`hi', .domain, `hallLiveIndex⟩]⟩,
  ⟨``Lower.sub, []⟩,
  ⟨``Lower.size, []⟩,
  ⟨``Lower.obstruction, []⟩,
  ⟨``Witness.degrees, []⟩,
  ⟨``Witness.valid, [liveRow]⟩,
  ⟨``Witness.verified, [liveRow]⟩,
  ⟨``Witness.rows, [liveRow]⟩,
  ⟨``Witness.realized, []⟩,
  ⟨``Threshold.exact_radius, [⟨`sub, .domain, `hallSupport⟩, ⟨`size, .domain, `hallCardinality⟩,
    ⟨`lower, .bound, `hallObstruction⟩, ⟨`hl, .domain, `hallPositiveRate⟩,
    ⟨`upper, .witness, `hallRealization⟩, ⟨`range, .domain, `hallBudget⟩]⟩,
  ⟨``minimum_radius, [⟨`factor, .domain, `hallFactor⟩]⟩]

def definitions : List Name :=
  [``Threshold.Exact, ``Threshold.Obstruction, ``Necessity.Weak, ``Stencil.Strict,
    ``Stencil.physical, ``Stencil.Supported, ``Stencil.Live, ``Stencil.distance, ``Stencil.generator,
    ``Necessity.Law, ``Stencil.Site, ``Stencil.Block, ``Stencil.field, ``Stencil.C, ``Stencil.H,
    ``Necessity.sample, ``Radius.Realized, ``Radius.Row442, ``Gain.polynomial, ``Witness.low,
    ``Witness.high, ``Witness.row, ``Witness.Row.valid, ``Lower.S]

def report : MetaM String := do
  let rows ← definitions.mapM fun n => definitionRow n
  return "\n".intercalate (rows ++ [← inventory claims])

/--
info: Navier.Analysis.Hall.Threshold.Exact #858786596
Navier.Analysis.Hall.Threshold.Obstruction #4207185905
Navier.Analysis.Hall.Necessity.Weak #1873600705
Navier.Analysis.Hall.Stencil.Strict #1035542929
Navier.Analysis.Hall.Stencil.physical #841473542
Navier.Analysis.Hall.Stencil.Supported #1276744666
Navier.Analysis.Hall.Stencil.Live #3355955922
Navier.Analysis.Hall.Stencil.distance #2256645708
Navier.Analysis.Hall.Stencil.generator #3997679553
Navier.Analysis.Hall.Necessity.Law #271739827
Navier.Analysis.Hall.Stencil.Site #2025331347
Navier.Analysis.Hall.Stencil.Block #3756630621
Navier.Analysis.Hall.Stencil.field #1346647487
Navier.Analysis.Hall.Stencil.C #28324722
Navier.Analysis.Hall.Stencil.H #2446214020
Navier.Analysis.Hall.Necessity.sample #1531486861
Navier.Analysis.Hall.Radius.Realized #3784290612
Navier.Analysis.Hall.Radius.Row442 #1698036055
Navier.Analysis.Hall.Gain.polynomial #3977829023
Navier.Analysis.Hall.Witness.low #4271914824
Navier.Analysis.Hall.Witness.high #1008803061
Navier.Analysis.Hall.Witness.row #3681014898
Navier.Analysis.Hall.Witness.Row.valid #405707434
Navier.Analysis.Hall.Lower.S #4155867077
Navier.Analysis.Hall.Grid.sample_bounds #380892758 requires hi'
  parameters i
Navier.Analysis.Hall.Lower.sub #3026455180 requires none
Navier.Analysis.Hall.Lower.size #1545939874 requires none
Navier.Analysis.Hall.Lower.obstruction #2598992474 requires none
Navier.Analysis.Hall.Witness.degrees #4052286409 requires none
Navier.Analysis.Hall.Witness.valid #2486679198 requires hj
  parameters j
Navier.Analysis.Hall.Witness.verified #2680624431 requires hj
  parameters j
  uses Navier.Analysis.Hall.Grid.sample_bounds, Navier.Analysis.Hall.Witness.valid
Navier.Analysis.Hall.Witness.rows #3863121549 requires hj
  parameters j
  uses Navier.Analysis.Hall.Grid.sample_bounds, Navier.Analysis.Hall.Witness.valid
Navier.Analysis.Hall.Witness.realized #2386266256 requires none
  uses Navier.Analysis.Hall.Witness.degrees, Navier.Analysis.Hall.Witness.rows
Navier.Analysis.Hall.Threshold.exact_radius #2027295404 requires sub, size, lower, hl, upper, range
  parameters S : Finset(val, nodup) #3492771019, l : Real(cauchy) #2459883004, cap : Real(cauchy)
    #2459883004, budget : Real(cauchy) #2459883004
Navier.Analysis.Hall.minimum_radius #4285556542 requires factor
  parameters K : Real(cauchy) #2459883004
  uses Navier.Analysis.Hall.Lower.obstruction, Navier.Analysis.Hall.Lower.size,
    Navier.Analysis.Hall.Lower.sub, Navier.Analysis.Hall.Threshold.exact_radius,
    Navier.Analysis.Hall.Witness.realized
Obligations by consumer
domain hallBudget (1) Navier.Analysis.Hall.Threshold.exact_radius.range
domain hallCardinality (1) Navier.Analysis.Hall.Threshold.exact_radius.size
domain hallFactor (1) Navier.Analysis.Hall.minimum_radius.factor
domain hallLiveIndex (4) Navier.Analysis.Hall.Grid.sample_bounds.hi',
    Navier.Analysis.Hall.Witness.valid.hj, Navier.Analysis.Hall.Witness.verified.hj,
    Navier.Analysis.Hall.Witness.rows.hj
bound hallObstruction (1) Navier.Analysis.Hall.Threshold.exact_radius.lower
domain hallPositiveRate (1) Navier.Analysis.Hall.Threshold.exact_radius.hl
witness hallRealization (1) Navier.Analysis.Hall.Threshold.exact_radius.upper
domain hallSupport (1) Navier.Analysis.Hall.Threshold.exact_radius.sub
-/
#guard_msgs (info, whitespace := lax) in
run_cmd liftTermElabM do
  logInfo (← report)

end Navier.Evidence.Hall
