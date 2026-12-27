module

public import CylinderZ.Panel
public import CylinderZ.Variance
public import CylinderZ.Moments

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Sheet

variable {R : ℕ} {J ρ T C : ℝ} {x y : Site} {A : Sheet H 0 R J}
variable {f : ℝ → ℝ} {r : ℕ} {l₀ M B s ε : ℝ}

lemma panel_vector (A : Sheet H 0 R J) (ρ : ℝ) (x : Site) (r : ℕ) :
    A.panel ρ x r A.K.Ω = ∑ z ∈ tile r, weight r z • A.v ρ (x+z) := by
  simp only [panel,sum_apply,smul_apply,v]

lemma Stationary.tile (hs : A.Stationary ρ f) (x : Site) (r : ℕ) :
    A.K.form (liftR f) (A.panel ρ x r A.K.Ω) =
      CylinderZ.quad (A.corr ρ f 0) (CylinderZ.tile r) (weight r) := by
  rw [A.panel_vector,Energy.form,map_sum,sum_inner,Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [inner_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Complex.coe_smul,← Complex.coe_smul,map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,Complex.re_ofReal_mul,Complex.re_ofReal_mul,mul_assoc]
  exact congrArg (fun a => weight r y * (weight r z * a))
    (by simpa [corr] using hs (x+y) (x+z))

lemma Low.panel_low (hl : A.Low ρ C) (hc : 0 ≤ C) (hr : 0 < r) (ht : (r:ℝ) ≤ T)
    (he : 0 < ε) (x : Site) :
    ‖A.K.P (ε/T) (A.panel ρ x r A.K.Ω)‖ ≤ 25*C*ε^2 := by
  have hp : 0 < T := lt_of_lt_of_le (by positivity) ht
  have hs : 0 < ε/T := by positivity
  rw [A.panel_vector,map_sum]
  simp_rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
  refine (weighted_norm fun z _ => hl (x+z) _ hs).trans ?_
  have hh : volumeW r ≤ 25*T^2 := (volume_upper hr).trans (by gcongr)
  exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ C*(ε/T)^2)).trans_eq (by field_simp)

def indicatorZ (A : Sheet H 0 R J) (ρ T : ℝ) :=
  T * (A.slope ρ (ward T) axis + A.slope ρ (ward T) north)

lemma Uniform.indicator_nonneg (hu : A.Uniform ρ) (ht : 0 < T) : 0 ≤ A.indicatorZ ρ T :=
  mul_nonneg ht.le (add_nonneg (hu.positive ht _) (hu.positive ht _))

lemma energy_panel (hu : A.Uniform ρ)
    (hm : 1 ≤ M) (ht : M ≤ T) (hl : 0 < l₀) (hr : l₀*T ≤ r)
    (hf : ∀ t : ℝ, 1 ≤ t → massZ 4 (A.corr ρ (lamp t) 0) ≤ B*t^4/t^3) (x : Site) :
    T*A.K.form (liftR (lamp (T/M))) (A.panel ρ x r A.K.Ω) ≤
      (82944 * (9^6*M^2)) * A.indicatorZ ρ T + (22000000*B/l₀^2)/M := by
  have h1 := zero_lt_one.trans_le hm
  have h2 := h1.trans_le ht
  have hp := one_le_div h1 |>.mpr ht
  have h3 : 0 < T/M := div_pos h2 h1
  have hr' : 0 < (r:ℝ) := lt_of_lt_of_le (by positivity) hr
  have hreg := hu.reg_lamp h3
  rw [hreg.stationary.tile]
  refine (mul_le_mul_of_nonneg_left (hreg.window (fun _ => lamp_nonneg _) (by exact_mod_cast hr')) h2.le).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add (hu.lamp_le h2 hm axis) (hu.lamp_le h2 hm north))
      (by norm_num : (0:ℝ) ≤ 82944)) h2.le).trans_eq ?_
    rw [indicatorZ]
    ring
  · have le1 : 22000000/(r:ℝ)^2 ≤ 22000000/(l₀*T)^2 := by gcongr
    refine (mul_le_mul_of_nonneg_left (mul_le_mul le1 (hf _ hp)
      (tsum_nonneg (fun z => mul_nonneg (pow_nonneg (size_pos z).le _) (abs_nonneg _)))
      (by positivity)) h2.le).trans_eq ?_
    field_simp

end Sheet

end CylinderZ
