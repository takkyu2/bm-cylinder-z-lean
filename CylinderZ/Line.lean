module

public import CylinderZ.Sequence
public import CylinderZ.Bump

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

def line (r : ℕ) (i : ℤ) := bump ((i:ℝ)/(2*r))
def lineMass (r : ℕ) := ∑ i ∈ cols 0 (2*r), line r i

variable {r : ℕ}

lemma r_one (hr : 0 < r) : 1 ≤ (r:ℝ) := by exact_mod_cast hr

lemma line_short (hr : 0 < r) : Short (line r) (2*r) := by
  intro i hi
  rw [in_cols,sub_zero,not_le] at hi
  apply bump_of_large
  rw [abs_div,abs_of_pos (by positivity : 0 < 2*(r:ℝ)),le_div_iff₀ (by positivity),
    one_mul,← nat_abs_cast]
  exact_mod_cast hi.le

lemma line_mid (hr : 0 < r) {i : ℤ} (hi : i ∈ cols 0 r) : 1/2 ≤ line r i := by
  apply bump_mid
  rw [in_cols,sub_zero] at hi
  rw [abs_div, abs_of_pos (by positivity : 0 < 2*(r:ℝ)),← nat_abs_cast,
    div_le_iff₀ (by positivity)]
  linarith [show (i.natAbs : ℝ) ≤ r by exact_mod_cast hi]

lemma line_lower (hr : 0 < r) : (r:ℝ) ≤ lineMass r := by
  calc
    _ ≤ ∑ _i ∈ cols 0 r, (1/2:ℝ) := by
      rw [Finset.sum_const,nsmul_eq_mul,cols_card]
      push_cast
      linarith
    _ ≤ ∑ i ∈ cols 0 r, line r i := Finset.sum_le_sum fun _ => line_mid hr
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun i hi =>
      in_cols.mpr ((in_cols.mp hi).trans (by omega))) (fun _ _ _ => bump_nonneg _)

lemma line_upper (hr : 0 < r) : lineMass r ≤ 5*(r:ℝ) := by
  refine le_trans (b:=∑ _i ∈ cols 0 (2*r), (1:ℝ))
    (Finset.sum_le_sum (fun _ _ => bump_le _)) ?_
  rw [Finset.sum_const,nsmul_eq_mul,cols_card]
  push_cast
  linarith [r_one hr]

lemma line_diff (hr : 0 < r) (i : ℤ) :
    |diff (line r) i| ≤ 32/(r:ℝ) ∧ |dd (line r) i| ≤ 64/(r:ℝ)^2 := by
  have h1 := r_one hr
  have hp : 0 < (r:ℝ) := by positivity
  have hh := bump_regular ((i:ℝ)/(2*r)) (by positivity : 0 ≤ 1/(2*(r:ℝ)))
    (by rw [div_le_iff₀ (by positivity)]; linarith)
  unfold diff dd line
  push_cast
  rw [add_div,sub_div]
  refine ⟨hh.1.trans ?_,hh.2.trans ?_⟩
  · field_simp; norm_num
  · field_simp; norm_num

lemma Short.bound {k : ℕ} {f : ℤ → ℝ} (hs : Short f k)
    (hr : 0 < r) (hk : k ≤ 2*r+2) {c : ℝ} (hc : ∀ j, |f j| ≤ c) :
    ac f 0 ≤ 9*(r:ℝ)*c^2 := by
  rw [hs.sum]
  refine le_trans (b:=∑ _i ∈ cols 0 k, c^2) (Finset.sum_le_sum ?_) ?_
  · intro j _
    rw [add_zero,← sq,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hc j) _
  rw [Finset.sum_const,nsmul_eq_mul,cols_card]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hk' : 2*k+1 ≤ 9*r := by omega
  exact_mod_cast hk'

lemma line_ac (hr : 0 < r) : ac (line r) 0 ≤ 9*(r:ℝ) := by
  have h := (line_short hr).bound hr (by omega) (c:=1) (fun j => by
    unfold line
    rw [abs_of_nonneg (bump_nonneg _)]
    exact bump_le _)
  simpa using h

lemma diff_ac (hr : 0 < r) : ac (diff (line r)) 0 ≤ 9216/(r:ℝ) := by
  refine ((line_short hr).step.bound hr (by omega) (fun j => (line_diff hr j).1)).trans_eq ?_
  field_simp
  norm_num

lemma dd_ac (hr : 0 < r) : ac (diff (diff (line r))) 0 ≤ 36864/(r:ℝ)^3 := by
  refine ((line_short hr).step.step.bound hr (by omega) (c:=64/(r:ℝ)^2)
    (fun j => by rw [central]; exact (line_diff hr _).2)).trans_eq ?_
  field_simp
  norm_num

end CylinderZ
