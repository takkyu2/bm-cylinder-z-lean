module

public import Mathlib

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

/-- Quantitative fractional-filling phase obstruction. Here x, y, w are the images
of the unit ground vector under the adjoints at cuts 0, m, and m + 1, respectively. -/
theorem two_widths {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Ω x y w : H) (z : ℂ) (m : ℕ) (η : ℝ) (hη : 0 < η)
    (hn : ‖Ω‖ = 1) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (hf : η ≤ ‖1 - z‖)
    (hy : ⟪Ω,y⟫_ℂ = ⟪Ω,x⟫_ℂ) (hw : ⟪Ω,w⟫_ℂ = ⟪Ω,x⟫_ℂ) :
    let e := ‖y - z^m • x‖
    let b := (e + ‖w - z^(m+1) • x‖) / η
    ‖⟪Ω,x⟫_ℂ‖ ≤ b ∧
    |‖⟪x,y⟫_ℂ - ⟪x,Ω⟫_ℂ * ⟪Ω,y⟫_ℂ‖ - 1| ≤ e + b^2 := by
  intro e b
  have hp (a : H) (k : ℕ) (ha : ⟪Ω,a⟫_ℂ = ⟪Ω,x⟫_ℂ) :
      ‖(1 - z^k) * ⟪Ω,x⟫_ℂ‖ ≤ ‖a - z^k • x‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) Ω (a - z^k • x)
    rwa [inner_sub_right, inner_smul_right, ha, ← one_sub_mul, hn, one_mul] at h
  have hb : ‖⟪Ω,x⟫_ℂ‖ ≤ b := by
    unfold b e
    apply (le_div_iff₀ hη).mpr
    have h := (norm_sub_le ((1 - z^(m+1)) * ⟪Ω,x⟫_ℂ) ((1 - z^m) * ⟪Ω,x⟫_ℂ)).trans
      (add_le_add (hp w _ hw) (hp y _ hy))
    rw [← sub_mul, show 1-z^(m+1) - (1-z^m) = z^m*(1-z) by ring,
        norm_mul, norm_mul, norm_pow, hz, one_pow, one_mul, add_comm] at h
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hf (norm_nonneg _)).trans h
  refine ⟨hb, ?_⟩
  have he : ‖⟪x,y⟫_ℂ - z^m‖ ≤ e := by
    have h := norm_inner_le_norm (𝕜 := ℂ) x (y - z^m • x)
    simpa [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hx, e] using h
  have ha : ‖⟪x,Ω⟫_ℂ * ⟪Ω,y⟫_ℂ‖ ≤ b^2 := by
    rw [norm_mul, norm_inner_symm, hy, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hb _
  have h := abs_norm_sub_norm_le (⟪x,y⟫_ℂ - ⟪x,Ω⟫_ℂ * ⟪Ω,y⟫_ℂ) (z^m)
  rw [norm_pow, hz, one_pow, sub_right_comm] at h
  exact h.trans ((norm_sub_le ..).trans (add_le_add he ha))

end CylinderZ
