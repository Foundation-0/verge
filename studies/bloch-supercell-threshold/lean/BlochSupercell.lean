import BlochSupercell.Ring
import BlochSupercell.Ordered
import BlochSupercell.Scalars
import BlochSupercell.Golden
import BlochSupercell.Chebyshev
import BlochSupercell.QuadratureAndThreshold
import BlochSupercell.DegreeTwoExact
import BlochSupercell.DegreeThreeExact
import BlochSupercell.Models

/-!
# Supercell-aliasing phase transition for mean-one Bloch dispersion curves (Track Z1-B)

* `Ring`, `Ordered`, `Scalars`, `Golden`: scalars and certificate checking over pure `Init`.
* `Chebyshev`: Chebyshev and cosine polynomials, vanishing roots, Lagrange interpolation.
* `QuadratureAndThreshold`: Theorems Z1-B.1 and Z1-B.2.
* `DegreeTwoExact`: Theorem Z1-B.3.
* `DegreeThreeExact`: Theorem Z1-B.4.
* `Models`: the node lists as genuine cosine screens, and concrete models.
-/
