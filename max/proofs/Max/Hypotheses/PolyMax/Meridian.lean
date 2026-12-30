import Max.Hypotheses.PolyMax.Meridian.Dual.Sharp
import Max.Hypotheses.PolyMax.Meridian.Interpolation
import Max.Hypotheses.PolyMax.Meridian.Weighted

/-! # Collinear charges and sharp line counts

`Orders.balance` counts the whole meridian with spatial orders and the
order at infinity. `Constraints.proportional` gives uniqueness on fixed
sites at equality. A one-charge perturbation splits off-axis orders.
Same-sign gaps consume at least one axial order each.

`Interpolation.Family.exists_iff` settles the inverse problem for
prescribed points, circles and moments. `Family.signs_iff` decides
compatibility with prescribed signs on sorted sites.

A field component on a line has at most 2n−1 isolated zeros away from
the sites. Small parallel offsets of a positive array attain the bound.
-/
