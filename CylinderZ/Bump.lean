module

public import CylinderZ.Geometry

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

def bump (x : ℝ) := max (1-x^2) 0 ^ 2

lemma bump_nonneg (x : ℝ) : 0 ≤ bump x := sq_nonneg _
lemma bump_le (x : ℝ) : bump x ≤ 1 := by
  exact pow_le_one₀ (le_max_right ..) (max_le (sub_le_self _ (sq_nonneg _)) zero_le_one)

lemma bump_of_large {x : ℝ} (hx : 1 ≤ |x|) : bump x = 0 := by
  have h : 1-x^2 ≤ 0 := by nlinarith [sq_abs x]
  simp [bump,max_eq_right h]

lemma bump_of_small {x : ℝ} (hx : |x| ≤ 1) : bump x = (1-x^2)^2 := by
  have h : 0 ≤ 1-x^2 := by nlinarith [sq_abs x,abs_nonneg x]
  rw [bump,max_eq_left h]

lemma bump_mid {x : ℝ} (hx : |x| ≤ 1/2) : 1/2 ≤ bump x := by
  have h : x^2 ≤ 1/4 := by nlinarith [sq_abs x,abs_nonneg x]
  rw [bump_of_small (by linarith : |x| ≤ 1)]
  nlinarith [sq_nonneg (x^2-1/4)]

lemma bump_edge {x h : ℝ} (hh : 0 ≤ h) (hx : 1-2*h ≤ |x|) : bump x ≤ 16*h^2 := by
  have h1 : max (1-x^2) 0 ≤ 4*h := by
    apply max_le _ (by linarith)
    nlinarith [sq_nonneg (1-|x|),sq_abs x]
  exact (pow_le_pow_left₀ (le_max_right ..) h1 2).trans_eq (by ring)

lemma bump_regular (x : ℝ) {h : ℝ} (hh : 0 ≤ h) (hl : h ≤ 1) :
    |bump (x+h)-bump x| ≤ 32*h ∧
    |bump (x+h)-2*bump x+bump (x-h)| ≤ 64*h^2 := by
  rcases le_total (|x|+h) 1 with hx|hx
  · have h1 : |x+h| ≤ 1 := (abs_add_le ..).trans (by rwa [abs_of_nonneg hh])
    have h2 : |x-h| ≤ 1 := (abs_sub ..).trans (by rwa [abs_of_nonneg hh])
    have h0 : |x| ≤ 1 := by linarith
    rw [bump_of_small h1,bump_of_small h0,bump_of_small h2]
    constructor
    · rw [sq_sub_sq, show 1-(x+h)^2 - (1-x^2) = -h*(2*x+h) by ring,
        abs_mul,abs_mul,abs_neg,abs_of_nonneg hh]
      have ha : |2*x+h| ≤ 3 := by rw [abs_le]; rw [abs_le] at h0; constructor <;> linarith
      have hb : |1-(x+h)^2+(1-x^2)| ≤ 2 := by
        rw [abs_le]
        constructor <;> nlinarith [sq_abs x,sq_abs (x+h),abs_nonneg x,abs_nonneg (x+h)]
      rw [mul_comm]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left ha hh) hb (abs_nonneg _)
        (by positivity)).trans (show h*3*2 ≤ 32*h by linarith)
    · rw [show (1-(x+h)^2)^2-2*(1-x^2)^2+(1-(x-h)^2)^2 =
        (12*x^2+2*h^2-4)*h^2 by ring,abs_mul,abs_of_nonneg (sq_nonneg h)]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [abs_le]
      constructor <;> nlinarith [sq_abs x,abs_nonneg x]
  have hx' := bump_edge hh (by linarith : 1-2*h ≤ |x|)
  have h1 := bump_edge hh (show 1-2*h ≤ |x+h| by
    have hh' := abs_sub (x+h) h
    rw [add_sub_cancel_right,abs_of_nonneg hh] at hh'
    linarith)
  have h2 := bump_edge hh (show 1-2*h ≤ |x-h| by
    have hh' := abs_add_le (x-h) h
    rw [sub_add_cancel,abs_of_nonneg hh] at hh'
    linarith)
  rw [abs_le,abs_le]
  constructor <;> constructor <;> nlinarith [bump_nonneg x,bump_nonneg (x+h),bump_nonneg (x-h)]

end CylinderZ
