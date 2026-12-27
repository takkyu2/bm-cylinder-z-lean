module

public import CylinderZ.Line
public import CylinderZ.Harmonic

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

def tile (r : ℕ) := box 0 (2*r)
def weight (r : ℕ) (x : Site) := line r x.1 * line r x.2
def volumeW (r : ℕ) := ∑ x ∈ tile r, weight r x

variable {r : ℕ}

lemma weight_nonneg (r : ℕ) (x : Site) : 0 ≤ weight r x :=
  mul_nonneg (bump_nonneg _) (bump_nonneg _)

lemma weight_le (r : ℕ) (x : Site) : weight r x ≤ 1 :=
  (mul_le_of_le_one_left (bump_nonneg _) (bump_le _)).trans (bump_le _)

lemma weight_off (hr : 0 < r) {x : Site} (hx : x ∉ tile r) : weight r x = 0 := by
  have hh := line_short hr
  unfold weight
  rw [tile,box, Finset.mem_product] at hx
  by_cases h : x.1 ∈ cols 0 (2*r)
  · rw [hh _ (fun h' => hx ⟨h,h'⟩),mul_zero]
  rw [hh _ h,zero_mul]

lemma volume_line (r : ℕ) : volumeW r = lineMass r ^ 2 := by
  rw [volumeW,tile,box,Finset.sum_product,lineMass,sq,Finset.sum_mul]
  simp only [weight,Finset.mul_sum,Prod.fst_zero,Prod.snd_zero]

lemma volume_lower (hr : 0 < r) : (r:ℝ)^2 ≤ volumeW r := by
  rw [volume_line]
  exact pow_le_pow_left₀ (by positivity) (line_lower hr) _

lemma volume_pos (hr : 0 < r) : 0 < volumeW r := lt_of_lt_of_le (by positivity) (volume_lower hr)

lemma volume_upper (hr : 0 < r) : volumeW r ≤ 25*(r:ℝ)^2 := by
  rw [volume_line]
  exact (pow_le_pow_left₀ ((Nat.cast_nonneg _).trans (line_lower hr)) (line_upper hr) 2).trans_eq
    (by ring)

lemma tile_size (hr : 0 < r) : ((tile r).card:ℝ) ≤ 25*(r:ℝ)^2 := by
  rw [tile,box_card_real]
  push_cast
  rw [show 25*(r:ℝ)^2 = (5*r:ℝ)^2 by ring]
  gcongr
  linarith [r_one hr]

lemma auto_product (hr : 0 < r) (z : Site) :
    auto (tile r) (weight r) z = ac (line r) z.1 * ac (line r) z.2 := by
  have he (x : Site) : (if x+z ∈ tile r then weight r x * weight r (x+z) else 0) =
      weight r x * weight r (x+z) := by
    split
    · rfl
    · rw [weight_off hr (by assumption : x+z ∉ tile r),mul_zero]
  simp_rw [auto,he]
  rw [(line_short hr).sum,(line_short hr).sum,tile,box,Finset.sum_product,Finset.sum_mul]
  simp only [Prod.fst_zero,Prod.snd_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [weight,Prod.fst_add,Prod.snd_add]
  ring

def gradient (r : ℕ) := ac (line r) 0 * ac (diff (line r)) 0
lemma gradient_nonneg (r : ℕ) : 0 ≤ gradient r := mul_nonneg (ac_nonneg _) (ac_nonneg _)

lemma gradient_le (hr : 0 < r) : gradient r ≤ 82944 := by
  exact (mul_le_mul (line_ac hr) (diff_ac hr) (ac_nonneg _) (by positivity)).trans_eq
    (by field_simp; norm_num)

lemma coord_one (z : Site) : |(z.1:ℝ)| ≤ size z := by
  simpa [dotZ,axis] using dotZ_le axis z
lemma coord_two (z : Site) : |(z.2:ℝ)| ≤ size z := by
  simpa [dotZ,north] using dotZ_le north z

lemma line_second (hr : 0 < r) {z : ℤ} {s : ℝ} (hz : |(z:ℝ)| ≤ s) :
    |ac (line r) z - ac (line r) 0| ≤ 4608/(r:ℝ)*s^2 := by
  refine ((line_short hr).second z).trans ?_
  rw [show 4608/(r:ℝ)*s^2 = 9216/r*s^2/2 by ring,← sq_abs (z:ℝ)]
  exact div_le_div_of_nonneg_right (mul_le_mul (diff_ac hr) (pow_le_pow_left₀
    (abs_nonneg _) hz 2) (sq_nonneg _) (by positivity)) (by norm_num)

lemma line_fourth (hr : 0 < r) {z : ℤ} {s : ℝ} (hz : |(z:ℝ)| ≤ s) :
    |ac (line r) z - ac (line r) 0 + ac (diff (line r)) 0 * (z:ℝ)^2/2| ≤
      9216/(r:ℝ)^3*s^4 := by
  refine ((line_short hr).fourth z).trans ?_
  rw [show 9216/(r:ℝ)^3*s^4 = 36864/(r:ℝ)^3*s^4/4 by ring,← (show |(z:ℝ)|^4 = (z:ℝ)^4 by rw [← abs_pow,abs_of_nonneg (by positivity)])]
  exact div_le_div_of_nonneg_right (mul_le_mul (dd_ac hr) (pow_le_pow_left₀
    (abs_nonneg _) hz 4) (by positivity) (by positivity)) (by norm_num)

end CylinderZ
