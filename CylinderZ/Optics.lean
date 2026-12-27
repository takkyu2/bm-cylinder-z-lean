module

public import CylinderZ.Interpolation
public import CylinderZ.Kubo

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

/-- The optical conclusions with the bulk longitudinal definition. -/
theorem Rules.optical {W : World} (Z : Rules W) :
    W.A.Longitudinal W.ρ ∧ BM3 (W.A.F W.ρ) ∧ LinearBounds (traceF (W.A.F W.ρ)) ∧
    (EqualAxes (W.A.F W.ρ) →
      (∀ u, u = axis ∨ u = north → LinearBounds (fun ν => W.A.F W.ρ ν u)) ∧
      BM4 (W.A.F W.ρ)) := by
  obtain ⟨_,hc,hC⟩ := Z.toControl.plane_low
  exact ⟨Z.homogeneous.longitudinal,hC.bm3 hc Z.homogeneous,Z.trace_bounds,
    Z.trace_bounds.axes⟩

end CylinderZ
