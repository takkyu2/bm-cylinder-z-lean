module

public import CylinderZ.Localize

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

lemma poly_exp_zero {c : ℝ} (hc : 0 < c) (a b : ℝ) (n : ℕ) :
    Tendsto (fun x : ℝ => a*x^n * Real.exp (b-c*x)) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (tendsto_id.atTop_mul_const hc)).const_mul (a * Real.exp b / c^n)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards with x
  simp only [Function.comp_apply,id_eq,Real.exp_sub,Real.exp_neg,mul_pow,mul_comm x c]
  field_simp

lemma radius_zero {c : ℝ} (hc : 0 < c) (a b : ℝ) (n : ℕ) :
    Tendsto (fun x : ℕ => a*(x:ℝ)^n * Real.exp (b-c*(x:ℝ))) atTop (𝓝 0) :=
  (poly_exp_zero hc a b n).comp tendsto_natCast_atTop_atTop

namespace Sheet

lemma err_zero (R k : ℕ) (M t : ℝ) : Tendsto (fun r => err R k r M t) atTop (𝓝 0) := by
  let b := velocity R M * t + (k+2*R:ℕ)
  have h := (radius_zero zero_lt_one (8*M^2*t) b 2).add
    ((radius_zero zero_lt_one (8*M^2*t*(4*R+1)) b 1).add
      (radius_zero zero_lt_one (2*M^2*t*(4*R+1)^2) b 0))
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards with r
  unfold b err
  push_cast
  ring_nf

end Sheet

end CylinderZ
