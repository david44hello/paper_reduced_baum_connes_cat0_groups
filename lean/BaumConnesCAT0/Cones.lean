-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Definitions
public import BaumConnesCAT0.Hadamard

/-!
# Asymptotic cones and the hypotheses of Theorem 3.3

The definitions that the compared theorems need stand in `Definitions.lean`.
-/

@[expose] public section

open Filter Topology

namespace BaumConnesCAT0

/-! ### Asymptotic cones -/

section cone
variable {X : Type*} [MetricSpace X]

theorem Cone.tendsto_dist {D : ConeData X} (y z : Cone D) :
    Tendsto (fun n => dist (y.1 n) (z.1 n) / D.scale n) D.ω (𝓝 (dist y z)) := y.tendsto_d z

end cone

end BaumConnesCAT0
