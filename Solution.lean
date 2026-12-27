module

public import CylinderZ.Optics
public import CylinderZ.Drive
public import CylinderZ.FourthSquare

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

/-- Uniform Peierls and longitudinal response limits, nonnegativity, and frequency monotonicity. -/
theorem uniform_kernel {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : ℕ} {J ρ : ℝ} (A : Sheet H 0 R J) (hu : A.Uniform ρ) :
    A.UniformField ρ ∧ A.Longitudinal ρ ∧
    ∀ u : Direction, ∀ ν μ : ℝ, 0 < ν → ν ≤ μ → 0 ≤ A.F ρ ν u ∧ A.F ρ ν u ≤ A.F ρ μ u := by
  refine ⟨hu.uniformField,hu.longitudinal,?_⟩
  intro u ν μ hν h
  exact ⟨hu.positive (inv_pos.mpr hν) u, hu.anti (inv_pos.mpr (hν.trans_le h)) (inv_anti₀ hν h) u⟩

/-- Plane one-site low-energy density bound and vanishing zero-energy projection from cylinder compression. -/
theorem density_transfer (W : World) (Z : Control W) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x : Site, ∀ s : ℝ, 0 < s →
      ‖W.A.K.P s (W.A.v W.ρ x)‖ ≤ C*s^2) ∧
    ∀ x : Site, W.A.K.P 0 (W.A.v W.ρ x) = 0 := by
  obtain ⟨C,hc,h⟩ := Z.plane_low
  exact ⟨⟨C,hc,h⟩,h.no_static⟩

/-- Plane infrared linear upper bound and vanishing Drude weight without cylinder or filling hypotheses. -/
theorem upper_from_density {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : ℕ} {J ρ : ℝ} (A : Sheet H 0 R J) (hu : A.Uniform ρ)
    (C : ℝ) (hc : 0 ≤ C)
    (hl : ∀ x : Site, ∀ s : ℝ, 0 < s → ‖A.K.P s (A.v ρ x)‖ ≤ C*s^2) :
    BM3 (A.F ρ) ∧ ∀ u : Direction, ∃ B : ℝ, 0 < B ∧
      ∀ ν : ℝ, 0 < ν → ν ≤ 1 → 0 ≤ A.F ρ ν u ∧ A.F ρ ν u ≤ B*ν := by
  have h : A.Low ρ C := hl
  refine ⟨h.bm3 hc hu,?_⟩
  intro u
  obtain ⟨B,hB,hb⟩ := h.upper hc hu u
  refine ⟨B,hB,?_⟩
  intro ν hp he
  rw [mul_comm B]
  exact ⟨hu.positive (inv_pos.mpr hp) u, (inv_mul_le_iff₀ hp).mp
    (hb ν⁻¹ ((one_le_inv₀ hp).mpr he))⟩

/-- Positive lower bound on L times the trace response along the specified circumference sequence. -/
theorem cofinal_trace (W : World) (Z : Rules W) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
      c ≤ (W.L i:ℝ) * traceF (W.A.F W.ρ) (W.L i:ℝ)⁻¹ := by
  obtain ⟨c,hc,h⟩ := Z.on_sizes
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with i hi
  simp only [traceF,Sheet.F,inv_inv]
  exact hi

/-- Main sufficiency theorem: uniform Peierls response and infrared linear bounds in the plane. -/
theorem theorem_Z (W : World) (Z : Rules W) :
    W.A.UniformField W.ρ ∧ W.A.Longitudinal W.ρ ∧
    BM3 (W.A.F W.ρ) ∧ LinearBounds (traceF (W.A.F W.ρ)) ∧
    (EqualAxes (W.A.F W.ρ) →
      (∀ u, u = axis ∨ u = north → LinearBounds (fun ν => W.A.F W.ρ ν u)) ∧
      BM4 (W.A.F W.ρ)) :=
  ⟨Z.homogeneous.uniformField,Z.optical⟩

end CylinderZ
