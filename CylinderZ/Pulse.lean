module

public import CylinderZ.Time
public import CylinderZ.Levels

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

/-- The resolvent, and the same resolvent stopped at one time constant. -/
def denom (T x : ℝ) := (1 : ℂ) - T * (Complex.I * x)
def res (T x : ℝ) := (denom T x)⁻¹
def pulse (T x : ℝ) := res T x * ((mass : ℂ)⁻¹ * (1 - (decay : ℂ) * wave T x))

variable {T s x t : ℝ}

lemma denom_ne (T x : ℝ) : denom T x ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [denom] at this

lemma denom_sq (T x : ℝ) : ‖denom T x‖^2 = 1+(T*x)^2 := by
  rw [Complex.sq_norm]
  simp [denom, Complex.normSq_apply,sq,mul_assoc]

lemma res_sq (T x : ℝ) : ‖res T x‖^2 = (1+(T*x)^2)⁻¹ := by
  rw [res,norm_inv,inv_pow,denom_sq]

lemma res_small (T x : ℝ) : ‖res T x‖ ≤ 1 := by
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [res_sq,one_pow]
  exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (T*x)])

lemma tres (T : ℝ) : Test (res T) :=
  ⟨(show Measurable (res T) by unfold res denom; fun_prop),1,fun x _ => res_small T x⟩

lemma pulse_eq (T x : ℝ) :
    denom T x * pulse T x = (mass : ℂ)⁻¹ * (1 - (decay : ℂ)*wave T x) := by
  rw [pulse,res,← mul_assoc,mul_inv_cancel₀ (denom_ne T x),one_mul]

lemma pulse_bound (T x : ℝ) : 1 ≤ (1+(T*x)^2)*‖pulse T x‖^2 ∧
    (1+(T*x)^2)*‖pulse T x‖^2 ≤ 9 := by
  have ha : ‖(decay:ℂ)*wave T x‖ = decay := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg decay_pos.le,norm_wave,mul_one]
  have hu := norm_sub_le (1:ℂ) ((decay:ℂ)*wave T x)
  have hl := norm_sub_norm_le (1:ℂ) ((decay:ℂ)*wave T x)
  rw [norm_one,ha] at hu hl
  rw [← denom_sq,← mul_pow,← norm_mul,pulse_eq,norm_mul,norm_inv,
    Complex.norm_real, Real.norm_of_nonneg mass_pos.le]
  have hlo : 1 ≤ mass⁻¹ * ‖(1:ℂ) - decay*wave T x‖ := by
    rw [← div_eq_inv_mul,le_div_iff₀ mass_pos,one_mul]
    exact hl
  have hhi : mass⁻¹ * ‖(1:ℂ) - decay*wave T x‖ ≤ 3 := by
    rw [inv_mul_le_iff₀ mass_pos]
    unfold mass
    linarith [decay_half]
  constructor <;> nlinarith

lemma pulse_small (T x : ℝ) : ‖pulse T x‖ ≤ 3 := by
  nlinarith [(pulse_bound T x).2, mul_nonneg (sq_nonneg (T*x)) (sq_nonneg ‖pulse T x‖)]

lemma pulse_fall (T x : ℝ) : T*x*‖pulse T x‖ ≤ 3 := by
  have h : (T*x*‖pulse T x‖)^2 ≤ 9 := by
    rw [mul_pow (T*x)]
    nlinarith [(pulse_bound T x).2, sq_nonneg ‖pulse T x‖]
  nlinarith

lemma tpulse (T : ℝ) : Test (pulse T) := by
  refine ⟨?_,3,fun x _ => pulse_small T x⟩
  exact (tres T).1.mul (measurable_const.mul
    (measurable_const.sub (measurable_const.mul (twave T).1)))

lemma pulse_ratio (h : 0 ≤ s) (ht : s ≤ T) (x : ℝ) :
    ‖pulse T x‖^2 ≤ 9 * ‖pulse s x‖^2 := by
  have hst : (s*x)^2 ≤ (T*x)^2 := by
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h ht _) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+(s*x)^2)
  nlinarith only [(pulse_bound T x).2,(pulse_bound s x).1,
    mul_le_mul_of_nonneg_right hst (sq_nonneg ‖pulse T x‖)]

lemma pulse_low (hx : (T*x)^2 ≤ 1) : 1 ≤ 2 * ‖pulse T x‖^2 := by
  exact (pulse_bound T x).1.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

lemma re_res (T x : ℝ) : (res T x).re = (1+(T*x)^2)⁻¹ := by
  rw [res, Complex.inv_re,← Complex.sq_norm,denom_sq]
  simp [denom]

lemma res_star (T x : ℝ) : conj (res T x) = res (-T) x := by
  simp [res,denom]

lemma res_add (T x : ℝ) : res T x + res (-T) x = ((2 * (1+(T*x)^2)⁻¹ : ℝ) : ℂ) := by
  rw [← res_star,Complex.add_conj, re_res]

end CylinderZ
