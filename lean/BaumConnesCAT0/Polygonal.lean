-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Definitions
public import BaumConnesCAT0.DecayDefs
public import BaumConnesCAT0.SpacesDefs

/-!
# Piecewise Euclidean polygonal complexes of dimension two (Definition 5.1)

The Euclidean plane is `ℂ`. A closed 2-cell is the image of a convex polygon under an isometric chart.

The definitions that the compared theorems need stand in `Definitions.lean`.
-/

@[expose] public section

namespace BaumConnesCAT0

universe u v

namespace PolygonalComplex

variable {X : Type u} [MetricSpace X] (𝒞 : PolygonalComplex X)

/-- The closed 2-cell. -/
def cellSet (P : 𝒞.Cell) : Set X := 𝒞.chart P '' 𝒞.poly P

end PolygonalComplex

end BaumConnesCAT0
