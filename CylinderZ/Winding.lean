module

public import CylinderZ.Ends

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


namespace Sheet
variable {L R : ℕ} {J : ℝ} {A : Sheet H L R J} {j k u y : ℤ}
variable {ρ T M ε : ℝ} {r b m : ℕ}

lemma blend_norm (ho : A.K.Orbit (A.blend ρ r m))
    (hi : inside L (2*r+R)) (hr : 0 < r)
    (hh : ∀ x : Site, ‖A.K.blur T 6 (A.panel ρ x r) A.K.Ω‖ ≤ ε) :
    ‖A.K.blur T 6 (A.blend ρ r m) A.K.Ω‖ ≤ (volumeW r)⁻¹ * ((m:ℝ)*((L:ℝ)*ε)) := by
  rw [ho.vac,blend,smul_apply,← Complex.coe_smul,map_smul,Complex.coe_smul,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr (volume_pos hr)).le]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr (volume_pos hr)).le
  simp only [sum_apply,map_sum]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _j ∈ intervalZ m, ∑ _y ∈ Finset.range L, ε := by
      apply Finset.sum_le_sum
      intro j _
      refine (norm_sum_le ..).trans (Finset.sum_le_sum fun y _ => ?_)
      rw [← (A.panel_orbit ρ (j,y) hi).vac]
      exact hh _
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,intervalZ_card,Finset.card_range]

lemma wind_bound {l a : ℝ} (hl : 0 < l) (hL : 0 < L) (hr : l*L ≤ r)
    (hm : (m:ℝ) ≤ a*L) (ha : 0 ≤ a) (he : 0 ≤ ε) :
    (volumeW r)⁻¹ * ((m:ℝ)*((L:ℝ)*ε)) ≤ a/l^2 * ε := by
  have hh : 0 < (r:ℝ) := lt_of_lt_of_le (by positivity) hr
  have hv := volume_lower (by exact_mod_cast hh : 0 < r)
  rw [inv_mul_le_iff₀ (lt_of_lt_of_le (by positivity) hv)]
  refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (L:ℝ)*ε)).trans ?_
  have h : (l*L)^2 ≤ volumeW r := (pow_le_pow_left₀ (by positivity) hr 2).trans hv
  exact le_trans (le_of_eq (show a*L*((L:ℝ)*ε) = (l*L)^2*(a/l^2*ε) by field_simp))
    (mul_le_mul_of_nonneg_right h (by positivity))

/-- Norm bound for the exact circumferential winding average. -/
lemma Collar.winding (h : A.Collar r b (6*T) M) (P : A.Wrap) (hr : 0 < r)
    {l a : ℝ} (hl : 0 < l) (hr' : l*L ≤ r)
    (hm : (m:ℝ) ≤ a*L) (ha : 0 ≤ a) (he : 0 ≤ ε)
    (hh : ∀ x : Site, ‖A.K.blur T 6 (A.panel ρ x r) A.K.Ω‖ ≤ ε) :
    ‖A.K.blur T 6 (A.blend ρ r m) A.K.Ω‖ ≤ a/l^2 * ε := by
  have ho := P.blend_orbit h.thick hr (h.cut P).1 (h.edge hr).1 ρ m
  refine (blend_norm ho (h.room.mono (by omega)) hr hh).trans ?_
  exact wind_bound hl (by have := h.thick; omega) hr' hm ha he

end Sheet

end CylinderZ
