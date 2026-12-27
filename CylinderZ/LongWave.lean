module

public import CylinderZ.Harmonic

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

def taylor (p z : ℝ) := -z^2/2 * Real.sinc (p*z/2)^2

lemma taylor_bound (p z : ℝ) : |taylor p z| ≤ z^2 := by
  rw [taylor,abs_mul,abs_div,abs_neg,abs_of_nonneg (sq_nonneg _),
    abs_of_pos (by norm_num : (0:ℝ) < 2),abs_pow]
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _)
    (Real.abs_sinc_le_one _))).trans (by nlinarith [sq_nonneg z])

lemma taylor_zero (z : ℝ) : Tendsto (fun p => taylor p z) (𝓝[≠] 0) (𝓝 (-z^2/2)) := by
  have hc : Continuous (fun p => taylor p z) :=
    continuous_const.mul ((Real.continuous_sinc.comp (by fun_prop : Continuous (fun p : ℝ => p*z/2))).pow 2)
  simpa [taylor] using hc.continuousWithinAt (x:=0) (s:={0}ᶜ) |>.tendsto

lemma taylor_eq {p : ℝ} (hp : p ≠ 0) (z : ℝ) :
    (Real.cos (p*z)-1)/p^2 = taylor p z := by
  by_cases hz : z = 0
  · simp [taylor,hz]
  have h : p*z/2 ≠ 0 := by positivity
  have he := Real.cos_two_mul (p*z/2)
  rw [show 2*(p*z/2) = p*z by ring] at he
  have he' : Real.cos (p*z)-1 = -2*Real.sin (p*z/2)^2 := by
    linarith [Real.sin_sq_add_cos_sq (p*z/2)]
  rw [taylor,Real.sinc_of_ne_zero h,he']
  field_simp

def mag (u : Direction) := (|u.1|+|u.2|)^2

lemma dot_sq (u : Direction) (x : Site) : (dotZ u x)^2 ≤ mag u * size x^2 := by
  rw [mag,← mul_pow]
  exact sq_le_sq.mpr ((dotZ_le u x).trans (le_abs_self _))

variable {D : Site → ℝ}

lemma Rapid.moment_sum (h : Rapid D) (u : Direction) :
    Summable (fun z => -(dotZ u z)^2/2 * D z) := by
  refine h.weight 2 (C:=mag u) ?_
  intro z
  rw [abs_div,abs_neg,abs_of_nonneg (sq_nonneg _),abs_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith [dot_sq u z,sq_nonneg (dotZ u z)]

lemma Rapid.moment_bound (h : Rapid D) (u : Direction) :
    |moment D u| ≤ mag u * massZ 2 D := by
  rw [moment,← Real.norm_eq_abs,massZ,← tsum_mul_left]
  apply (norm_tsum_le_tsum_norm (h.moment_sum u).norm).trans
  apply (h.moment_sum u).norm.tsum_le_tsum _ ((h 2).mul_left _)
  intro z
  rw [Real.norm_eq_abs,abs_mul,abs_div,abs_neg,abs_of_nonneg (sq_nonneg _),
    abs_of_pos (by norm_num : (0:ℝ)<2),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [dot_sq u z,sq_nonneg (dotZ u z)]) (abs_nonneg _)

lemma Rapid.origin (h : Rapid D) (hz : ∑' z, D z = 0) (u : Direction) :
    Tendsto (fun p => fourier D u p / p^2) (𝓝[≠] 0) (𝓝 (moment D u)) := by
  have hc : Tendsto (fun p => ∑' z, taylor p (dotZ u z) * D z) (𝓝[≠] 0) (𝓝 (moment D u)) := by
    apply tendsto_tsum_of_dominated_convergence ((h 2).mul_left (mag u))
    · exact fun z => (taylor_zero _).mul_const _
    apply Eventually.of_forall
    intro p z
    rw [Real.norm_eq_abs,abs_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((taylor_bound ..).trans (dot_sq _ _)) (abs_nonneg _)
  apply hc.congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp' : p ≠ 0 := hp
  rw [fourier,← sub_zero (∑' z, Real.cos (p * dotZ u z)*D z),← hz,
    ← (h.cos_sum u p).tsum_sub h.summable,← tsum_div_const]
  apply tsum_congr
  intro z
  rw [← taylor_eq hp']
  ring

end CylinderZ
