module

public import CylinderZ.FourthPanel

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

/-- Uniform fourth-moment bound for six compact time averages of bounded area-normalized density profiles. -/
theorem filtered_fourth (W : World) (Z : Control W) (a c : ℝ) (ha : 0 ≤ a) (hc : 0 < c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop, ∀ (D : Finset Site) (f : Site → ℝ),
      ∑ x ∈ D, |f x| ≤ a*(W.L i:ℝ)^2 →
      let A := W.B i
      let Y := A.K.blur (c*W.L i) 6 (∑ x ∈ D, f x • A.density W.ρ x)
      (A.K.ev (Y^4)).re ≤ B := by
  obtain ⟨C,hC,h⟩ := Z.compress_all
  refine ⟨Energy.fourth (a*C) (8/c) ^ 2,sq_nonneg _,?_⟩
  filter_upwards [W.large W.R] with i hi D f hf
  let A := W.B i
  let X := ∑ x ∈ D, f x • A.density W.ρ x
  have hs : star X = X := by simp only [X,star_sum,star_smul,star_trivial,A.density_self]
  have ho : A.K.Orbit X := by
    unfold X
    clear hf hs
    induction D using Finset.induction_on with
    | empty => simp [Energy.Orbit,Energy.τ]; exact continuous_const
    | @insert x D hx ih =>
      rw [Finset.sum_insert hx]
      have hi' : inside (W.L i) (0+W.R) := by simpa using hi
      exact ((A.orbit hi' (A.density_mem W.ρ (self_box x 0))).scale _).add ih
  have hsoft : A.K.Soft X (W.L i:ℝ)⁻¹ ((W.L i:ℝ)^2*(a*C)) := by
    intro s ht
    simp only [X,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]
    refine (norm_sum_le ..).trans ?_
    calc
      _ ≤ ∑ x ∈ D, |f x| * (C*s^2) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (h i x s ht) (abs_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact (mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ C*s^2)).trans_eq (by ring)
  have hp := W.Lpos i
  let Y := A.K.blur (c*W.L i) 6 X
  have hb : ‖Y (Y A.K.Ω)‖ ≤ Energy.fourth (a*C) (8/c) := by
    refine (hsoft.square ho (inv_pos.mpr hp) (mul_pos hc hp)
      (by positivity : 0 ≤ 8/c) (by positivity) (by field_simp; norm_num)).trans_eq ?_
    rw [Energy.fourth_scale]
    field_simp
  have hy : star Y = Y := ho.blur_star hs _ _
  have he : Y^4 = star (Y*Y) * (Y*Y) := by
    rw [star_mul,hy,← sq,← sq,← pow_mul]
  change (A.K.ev (Y^4)).re ≤ _
  rw [he,ev_norm_sq,mul_apply_eq_comp]
  exact pow_le_pow_left₀ (norm_nonneg _) hb 2

end CylinderZ
