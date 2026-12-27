module

public import CylinderZ.Difference

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

def Short (f : ℤ → ℝ) (r : ℕ) := ∀ i : ℤ, i ∉ cols 0 r → f i = 0
def ac (f : ℤ → ℝ) (j : ℤ) := ∑' i : ℤ, f i * f (i+j)

variable {r : ℕ} {f : ℤ → ℝ}

lemma Short.step (h : Short f r) : Short (diff f) (r+1) := by
  intro i hi
  simp only [in_cols,sub_zero] at hi
  rw [diff,h (i+1) (by rw [in_cols]; omega),h i (by rw [in_cols]; omega),sub_zero]

lemma Short.summable (h : Short f r) (g : ℤ → ℝ) :
    Summable (fun i => f i*g i) :=
  summable_of_ne_finset_zero (s:=cols 0 r) (fun i hi => by rw [h i hi,zero_mul])

lemma Short.sum (h : Short f r) (j : ℤ) :
    ac f j = ∑ i ∈ cols 0 r, f i * f (i+j) :=
  tsum_eq_sum (s:=cols 0 r) (fun i hi => by rw [h i hi,zero_mul])

lemma Short.shift (h : Short f r) (j : ℤ) :
    Summable (fun i => f (i+j)*f (i+j)) := by
  have h' := h.summable f
  exact (Equiv.addRight j).summable_iff.mpr h'

lemma ac_shift (f : ℤ → ℝ) (j t : ℤ) :
    ac f j = ∑' i : ℤ, f (i+t) * f (i+t+j) :=
  ((Equiv.addRight t).tsum_eq (fun i => f i * f (i+j))).symm

lemma ac_even (f : ℤ → ℝ) (j : ℤ) : ac f (-j) = ac f j := by
  rw [ac_shift f (-j) j]
  exact tsum_congr fun i => by rw [add_neg_cancel_right,mul_comm]

lemma ac_nonneg (f : ℤ → ℝ) : 0 ≤ ac f 0 := by
  apply tsum_nonneg
  intro i
  rw [add_zero]
  exact mul_self_nonneg _

lemma Short.abs_ac (h : Short f r) (j : ℤ) : |ac f j| ≤ ac f 0 := by
  let g := fun i => f i * f (i+j)
  have hg : Summable g := h.summable _
  have hs := h.summable f
  have ht := h.shift j
  have hh : ∑' i, 2*|g i| ≤ ∑' i, (f i*f i + f (i+j)*f (i+j)) := by
    apply (hg.abs.mul_left _).tsum_le_tsum _ (hs.add ht)
    intro i
    unfold g
    rw [abs_mul]
    nlinarith [sq_nonneg (|f i|-|f (i+j)|),sq_abs (f i),sq_abs (f (i+j))]
  have e1 : ac f 0 = ∑' i, f i*f i := by simp only [ac,add_zero]
  have e2 : ac f 0 = ∑' i, f (i+j)*f (i+j) := by rw [ac_shift f 0 j]; simp
  rw [tsum_mul_left,hs.tsum_add ht,← e1,← e2] at hh
  have hd := norm_tsum_le_tsum_norm hg.norm
  simp only [Real.norm_eq_abs] at hd
  exact hd.trans (by linarith)

lemma Short.dd_ac (h : Short f r) (j : ℤ) : dd (ac f) j = -ac (diff f) j := by
  have hh (a b : ℤ) : Summable (fun i => f (i+a)*f (i+a+b)) :=
    (Equiv.addRight a).summable_iff.mpr (h.summable (fun i => f (i+b)))
  have he : ac (diff f) j = (ac f j - ac f (j-1)) - (ac f (j+1) - ac f j) := by
    nth_rw 1 [ac_shift f j 1]
    rw [ac_shift f (j-1) 1]
    rw [← (hh 1 j).tsum_sub (hh 1 (j-1))]
    unfold ac
    rw [← (h.summable (fun i => f (i+(j+1)))).tsum_sub (h.summable (fun i => f (i+j)))]
    rw [← ((hh 1 j).sub (hh 1 (j-1))).tsum_sub
      ((h.summable (fun i => f (i+(j+1)))).sub (h.summable (fun i => f (i+j))))]
    apply tsum_congr
    intro i
    unfold diff
    rw [show i+1+(j-1) = i+j by omega,show i+1+j = i+j+1 by omega,← add_assoc i j 1]
    ring
  rw [he,dd]
  ring

lemma Short.second (h : Short f r) (j : ℤ) :
    |ac f j - ac f 0| ≤ ac (diff f) 0 * (j:ℝ)^2/2 := by
  apply quad_diff (ac_even f)
  intro i _
  rw [h.dd_ac,abs_neg]
  exact h.step.abs_ac _

lemma Short.fourth (h : Short f r) (j : ℤ) :
    |ac f j - ac f 0 + ac (diff f) 0 * (j:ℝ)^2/2| ≤ ac (diff (diff f)) 0*(j:ℝ)^4/4 := by
  apply fourth_diff (ac_even f) _ (ac_nonneg _)
  intro i
  rw [h.dd_ac,neg_add_eq_sub,abs_sub_comm]
  exact h.step.second _

end CylinderZ
