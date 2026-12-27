module

public import CylinderZ.Radial
public import CylinderZ.Separation

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

namespace Sheet

variable {R k r d : ℕ} {t M T : ℝ}

def width (R : ℕ) (M : ℝ) := 4*(velocity R M+1)
def cost (R k : ℕ) (M : ℝ) := (4*(R:ℝ)+3)^2*(2*M^2 * Real.exp (k + 2*(R:ℝ) + 1))

lemma width_one (R : ℕ) (hm : 0 < M) : 1 ≤ width R M := by
  unfold width; linarith [velocity_pos R hm]
lemma width_pos (R : ℕ) (hm : 0 < M) : 0 < width R M :=
  zero_lt_one.trans_le (width_one R hm)

lemma cost_pos (R k : ℕ) (hm : 0 < M) : 0 < cost R k M := by unfold cost; positivity

lemma err_radial (hm : 0 < M) (ht : 0 ≤ t) (hr : r ≤ d) (hd : d ≤ 2*r+1)
    (hs : width R M * t ≤ d) :
    err R k r M t ≤ cost R k M * radial 3 (1/4) d := by
  have ht' : t ≤ d+1 := by
    have h := mul_le_mul_of_nonneg_right (width_one R hm) ht
    linarith
  have hx : 2*(((r+R+R:ℕ):ℝ))+1 ≤ (4*(R:ℝ)+3)*(d+1) := by
    have hh : (r:ℝ) ≤ d := by exact_mod_cast hr
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) d,Nat.cast_nonneg (α:=ℝ) R]
  have he : velocity R M*t - ((r:ℝ) - (k+2*R:ℕ)) ≤
      k + 2*(R:ℝ) + 1 + -(1/4:ℝ)*d := by
    have hh : (d:ℝ) ≤ 2*r+1 := by exact_mod_cast hd
    unfold width at hs
    push_cast
    linarith
  refine le_trans (b:=((4*(R:ℝ)+3)*(d+1))^2 *
    (2*M^2 * Real.exp (k + 2*(R:ℝ) + 1 + -(1/4:ℝ)*d)) * (d+1)) ?_ ?_
  · unfold err
    gcongr
  · unfold cost radial
    rw [Real.exp_add]
    exact le_of_eq (by ring)

def rate (R : ℕ) (M T : ℝ) := (width R M*T)⁻¹
def steps (R : ℕ) (M T : ℝ) (d : ℕ) := ⌊rate R M T*d⌋₊

lemma rate_pos (R : ℕ) (hm : 0 < M) (ht : 0 < T) : 0 < rate R M T :=
  inv_pos.mpr (mul_pos (width_pos R hm) ht)

lemma steps_time (R : ℕ) (hm : 0 < M) (ht : 0 < T) (d : ℕ) :
    width R M * (steps R M T d * T) ≤ d := by
  rw [mul_comm (steps R M T d:ℝ) T,← mul_assoc]
  have h := Nat.floor_le (mul_nonneg (rate_pos R hm ht).le (Nat.cast_nonneg (α:=ℝ) d))
  exact (le_inv_mul_iff₀ (mul_pos (width_pos R hm) ht)).mp h

lemma decay_steps (R : ℕ) (M T : ℝ) (d : ℕ) :
    decay ^ steps R M T d ≤ Real.exp 1 * radial 0 (rate R M T) d := by
  rw [decay,← Real.exp_nat_mul,radial,pow_zero,one_mul,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  unfold steps
  linarith [Nat.lt_floor_add_one (rate R M T*d)]

end Sheet

end CylinderZ
