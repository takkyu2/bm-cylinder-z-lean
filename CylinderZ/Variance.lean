module

public import CylinderZ.Weigh

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {α S T : ℝ}

lemma pulse_split (ha : 0 < α) (hs : 0 < S) (ht : S ≤ T) (E : ℝ) (he : 0 ≤ E) :
    ‖pulse T E ^ 6‖^2 ≤ 9^6 * ‖gate α E‖^2 + (9^6/α)*lamp S E := by
  rw [norm_pow,← pow_mul,Nat.mul_comm, pow_mul]
  unfold gate
  split_ifs with h
  · rw [norm_one,one_pow,mul_one]
    apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) (lamp_nonneg _ he))
    exact pow_le_pow_left₀ (sq_nonneg _) (by nlinarith [pulse_small T E,norm_nonneg (pulse T E)]) _
  rw [norm_zero,zero_pow (by decide),mul_zero,zero_add]
  have hh := pow_le_pow_left₀ (sq_nonneg _) (pulse_ratio hs.le ht E) 6
  rw [mul_pow] at hh
  apply hh.trans
  rw [lamp,← mul_assoc,div_mul_eq_mul_div]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [le_div_iff₀ ha]
  linarith

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Energy

variable (K : Energy H)

lemma variance (v : H) (ha : 0 < α) (hs : 0 < S) (ht : S ≤ T) :
    ‖K.q (fun E => pulse T E ^ 6) v‖^2 ≤
      9^6*‖K.P α v‖^2 + (9^6/α)*K.form (liftR (lamp S)) v := by
  let f := fun E => pulse T E ^ 6
  have hf : Test f := (tpulse _).pow _
  have hg := (tgate α).adj.mul (tgate α)
  have hu := ((ctest ((9^6:ℝ):ℂ)).mul hg).add
    ((ctest ((9^6/α:ℝ):ℂ)).mul (tlamp hs))
  have hp := K.positive (hu.sub (hf.adj.mul hf)) (by
    intro E he
    simp only [f,Complex.conj_mul',liftR,← Complex.ofReal_pow,← Complex.ofReal_mul,
      ← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨sub_nonneg.mpr (pulse_split ha hs ht _ he),trivial⟩) v
  change 0 ≤ K.form _ v at hp
  rw [K.form_sub hu (hf.adj.mul hf),K.form_add ((ctest _).mul hg) ((ctest _).mul (tlamp hs)),
    K.form_scale _ hg,K.form_scale _ (tlamp hs),K.form_square hf,K.form_square (tgate α)] at hp
  exact sub_nonneg.mp hp

end Energy

end CylinderZ
