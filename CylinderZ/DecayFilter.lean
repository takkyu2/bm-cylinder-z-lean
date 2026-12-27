module

public import CylinderZ.Low

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Energy

variable (K : Energy H) {s r t T : ℝ} {f g : ℝ → ℂ}


lemma spectral_decay {v : H} {C M : ℝ} (hc : 0 ≤ C)
    (hl : ∀ s : ℝ, 0 < s → ‖K.P s v‖ ≤ C*s^2) (ht : 0 < T)
    (hf : Test f) (hm : 0 ≤ M)
    (h1 : ∀ x, 0 ≤ x → ‖f x‖ ≤ M)
    (h2 : ∀ x, 0 ≤ x → (T*x)^3 * ‖f x‖ ≤ M) :
    ‖K.q f v‖ ≤ 8*M*C*T⁻¹^2 := by
  let r := T⁻¹
  have hr : 0 < r := inv_pos.mpr ht
  change _ ≤ 8*M*C*r^2
  rw [show 8*M*C*r^2 = 4*M*C*r^2 + 4*M*C*r^2 by ring]
  apply double_exhaust (K.exhaustive (K.q f v)) hr (by positivity)
  · rw [← mul_apply_eq_comp,(K.commute (tgate _) hf).eq,mul_apply_eq_comp]
    exact ((K.q f).le_opNorm _).trans ((mul_le_mul (K.bound hf h1)
      (hl (2*r) (by positivity)) (norm_nonneg _) hm).trans_eq (by ring))
  intro a ha
  have hap : 0 < a := by linarith
  rw [← sub_apply, ← mul_apply_eq_comp]
  rw [← K.sub (tgate _) (tgate _), ← K.mul ((tgate _).sub (tgate _)) hf]
  have hu : ∀ x, 0 ≤ x → ‖(gate (2*a) x - gate a x)*f x‖ ≤
      (M/(T*a)^3)*‖gate (2*a) x‖ := by
    intro x hx
    unfold gate
    split_ifs with h h' h'
    · simp
      positivity
    · rw [sub_zero,one_mul,norm_one,mul_one,le_div_iff₀ (by positivity),mul_comm]
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (le_of_not_ge h') ht.le) _) (norm_nonneg _)).trans (h2 x hx)
    · linarith
    · simp
  refine (K.dom_norm (((tgate _).sub (tgate _)).mul hf) (tgate _) (by positivity) hu v).trans
    ((mul_le_mul_of_nonneg_left (hl (2*a) (by positivity)) (by positivity)).trans_eq ?_)
  unfold r
  field_simp
  ring

end Energy

end CylinderZ
