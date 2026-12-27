module

public import CylinderZ.Comparison

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {r t T M E : ℝ}

lemma ward_nonneg (T : ℝ) (he : 0 ≤ E) : 0 ≤ ward T E := by unfold ward; positivity
lemma lamp_nonneg (T : ℝ) (he : 0 ≤ E) : 0 ≤ lamp T E := by unfold lamp; positivity

lemma ward_anti (hr : 0 ≤ r) (ht : r ≤ t) (he : 0 ≤ E) :
    ward t E ≤ ward r E := by
  unfold ward
  gcongr

lemma ward_scale (h : 1 ≤ M) (T : ℝ) (he : 0 ≤ E) :
    ward (T/M) E ≤ M^2 * ward T E := by
  have hm : 0 < M := by linarith
  unfold ward
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [mul_right_comm (M^2) (2*E),mul_comm _ (2*E)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_add,← mul_pow,mul_one,← mul_assoc, mul_div_cancel₀ _ hm.ne']
  nlinarith

lemma lamp_dom (T : ℝ) (he : 0 ≤ E) : lamp T E ≤ 9^6 * ward T E := by
  have hp : (1+(T*E)^2) * (‖pulse T E‖^2)^6 ≤ 9^6 := by
    refine le_trans (b:=(1+(T*E)^2)^6 * (‖pulse T E‖^2)^6) ?_ ?_
    · exact mul_le_mul_of_nonneg_right
        (le_self_pow₀ (by nlinarith [sq_nonneg (T*E)]) (by norm_num)) (by positivity)
    · rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (pulse_bound ..).2 _
  unfold lamp ward
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2*E) using 1 <;> ring

lemma ward_split (ht : 0 < T) (he : 0 ≤ E) :
    ward T E ≤ 64*lamp (T/4) E + (1/3)*ward (T/2) E := by
  rcases le_total (T*E) 4 with h|h
  · have hp := pulse_low (T:=T/4) (x:=E)
      (pow_le_one₀ (by positivity) (by linarith) : (T/4*E)^2 ≤ 1)
    have hh := one_le_pow₀ (n:=6) hp
    rw [mul_pow] at hh
    apply le_add_of_le_of_nonneg _ (mul_nonneg (by norm_num) (ward_nonneg _ he))
    refine le_trans (b:=2*E)
      (div_le_self (by positivity) (by nlinarith [sq_nonneg (T*E)])) ?_
    unfold lamp
    convert mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*E) using 1 <;> ring
  apply le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (lamp_nonneg _ he))
  have hh : 3*(1+(T/2*E)^2) ≤ 1+(T*E)^2 := by nlinarith [sq_le_sq₀ (by norm_num) (by positivity) |>.mpr h]
  unfold ward
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  convert mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (1/3)*(2*E)) using 1
  ring

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Sheet

variable {R : ℕ} {J ρ T C : ℝ} {x y : Site} {A : Sheet H 0 R J}
variable {s M : ℝ}

lemma Uniform.positive (hu : A.Uniform ρ) (ht : 0 < T) (u : Direction) :
    0 ≤ A.slope ρ (CylinderZ.ward T) u :=
  (hu.reg_ward ht).nonneg (fun _ => ward_nonneg _) u

lemma Uniform.anti (hu : A.Uniform ρ) (hs : 0 < s) (ht : s ≤ T) (u : Direction) :
    A.slope ρ (CylinderZ.ward T) u ≤ A.slope ρ (CylinderZ.ward s) u :=
  (hu.reg_ward (hs.trans_le ht)).mono (hu.reg_ward hs) (fun _ => ward_anti hs.le ht) u

lemma Uniform.lamp_le (hu : A.Uniform ρ) (ht : 0 < T) (h : 1 ≤ M) (u : Direction) :
    A.slope ρ (CylinderZ.lamp (T/M)) u ≤ 9^6*M^2*A.slope ρ (CylinderZ.ward T) u := by
  have hm : 0 < M := by linarith
  apply (hu.reg_lamp (by positivity)).scale (hu.reg_ward ht)
  intro E he
  exact (lamp_dom _ he).trans ((mul_le_mul_of_nonneg_left
    (ward_scale h T he) (by norm_num : (0:ℝ) ≤ 9^6)).trans_eq (mul_assoc ..).symm)

lemma Uniform.recur (hu : A.Uniform ρ) (ht : 0 < T) (u : Direction) :
    A.slope ρ (CylinderZ.ward T) u ≤ 64*A.slope ρ (CylinderZ.lamp (T/4)) u +
      (1/3)*A.slope ρ (CylinderZ.ward (T/2)) u :=
  (hu.reg_ward ht).order (hu.reg_lamp (by positivity)) (hu.reg_ward (by positivity))
    (fun _ => ward_split ht) _

end Sheet

end CylinderZ
