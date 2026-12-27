module

public import CylinderZ.Link

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Energy

variable (K : Energy H) {s r t T : ℝ} {f g : ℝ → ℂ}


def form (K : Energy H) (f : ℝ → ℂ) (v : H) := (⟪v,K.q f v⟫_ℂ).re

lemma form_add (hf : Test f) (hg : Test g) (v : H) :
    K.form (fun x => f x + g x) v = K.form f v + K.form g v := by
  simp only [form,K.add hf hg,add_apply,inner_add_right,Complex.add_re]

lemma form_sub (hf : Test f) (hg : Test g) (v : H) :
    K.form (fun x => f x - g x) v = K.form f v - K.form g v := by
  simp only [form,K.sub hf hg,sub_apply,inner_sub_right,Complex.sub_re]

lemma form_scale (a : ℝ) (hf : Test f) (v : H) :
    K.form (fun x => (a:ℂ)*f x) v = a * K.form f v := by
  rw [form,form,K.smul _ hf,smul_apply,inner_smul_right,Complex.re_ofReal_mul]

lemma form_square (hf : Test f) (v : H) :
    K.form (fun x => conj (f x) * f x) v = ‖K.q f v‖^2 := by
  rw [form,K.mul hf.adj hf,K.adj hf,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  exact (show ((‖K.q f v‖:ℂ)^2).re = ‖K.q f v‖^2 by
    rw [← Complex.ofReal_pow, Complex.ofReal_re])

lemma dom_norm (hf : Test f) (hg : Test g) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ E, 0 ≤ E → ‖f E‖ ≤ a * ‖g E‖) (v : H) :
    ‖K.q f v‖ ≤ a * ‖K.q g v‖ := by
  have hp := K.positive ((((ctest ((a^2:ℝ):ℂ)).mul (hg.adj.mul hg))).sub (hf.adj.mul hf))
    (by
      intro E he
      simp only [Complex.conj_mul',← Complex.ofReal_pow,← Complex.ofReal_mul,
        ← Complex.ofReal_sub,Complex.ofReal_re,Complex.ofReal_im]
      have h' := pow_le_pow_left₀ (norm_nonneg _) (h E he) 2
      rw [mul_pow] at h'
      exact ⟨sub_nonneg.mpr h',trivial⟩) v
  change 0 ≤ K.form _ v at hp
  rw [K.form_sub ((ctest _).mul (hg.adj.mul hg)) (hf.adj.mul hf),
    K.form_scale _ (hg.adj.mul hg),K.form_square hf,K.form_square hg] at hp
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ a * ‖K.q g v‖)).mp
  rw [mul_pow]
  exact sub_nonneg.mp hp

lemma low_pulse (hs : 0 < s) (v : H) :
    ‖K.P s v‖ ≤ 8 * ‖K.q (fun E => pulse s⁻¹ E ^ 6) v‖ := by
  apply K.dom_norm (tgate _) ((tpulse _).pow _) (by norm_num)
  intro E he
  unfold gate
  split_ifs with h
  · rw [norm_one,norm_pow]
    have he' : s⁻¹*E ≤ 1 := (inv_mul_le_iff₀ hs).mpr (by simpa)
    have hu := pulse_low (pow_le_one₀ (by positivity) he' : (s⁻¹*E)^2 ≤ 1)
    have hpow := one_le_pow₀ hu (n:=3)
    rw [mul_pow,← pow_mul] at hpow
    norm_num at hpow
    exact hpow
  · rw [norm_zero]
    positivity

end Energy

end CylinderZ
