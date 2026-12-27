module

public import CylinderZ.Signal
public import CylinderZ.Statement

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {D D' : (ℝ → ℂ) → ℝ} {M N T c : ℝ} {f g : ℝ → ℂ}

lemma res_step (T x : ℝ) :
    res T x = (mass:ℂ)*pulse T x + (decay:ℂ)*(res T x * wave T x) := by
  have h : (mass:ℂ) ≠ 0 := by exact_mod_cast mass_pos.ne'
  unfold pulse
  field_simp
  ring

lemma res_diff (T x : ℝ) :
    res T x - res (-T) x = (T:ℂ) * (Complex.I * liftR (ward T) x) := by
  have h := res_add T x
  have ha : denom T x * res T x = 1 := mul_inv_cancel₀ (denom_ne _ _)
  have hb : denom (-T) x * res (-T) x = 1 := mul_inv_cancel₀ (denom_ne _ _)
  unfold denom at ha hb
  simp only [Complex.ofReal_neg] at hb
  rw [liftR,ward,div_eq_mul_inv]
  push_cast at h ⊢
  linear_combination ha - hb + (T:ℂ) * Complex.I * x * h

lemma tward {T : ℝ} (ht : 0 < T) : Test (liftR (ward T)) := by
  refine ⟨by unfold liftR ward; fun_prop,2/T,?_⟩
  intro x _
  have hh := norm_sub_le (res T x) (res (-T) x)
  rw [res_diff,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_of_nonneg ht.le] at hh
  rw [le_div_iff₀ ht,mul_comm]
  linarith [res_small T x, res_small (-T) x]

namespace Signal

lemma geom (hd : Signal D M) (hc : 0 ≤ c) {r : ℝ}
    (h : ∀ t, |t| ≤ r → |D (wave t)| ≤ c) (T : ℝ) (n : ℕ) (s : ℝ)
    (hs : |s| + n*|T| ≤ r) :
    |D (fun x => res T x * wave s x)| ≤ c + decay^n*M := by
  induction n generalizing s with
  | zero =>
    rw [pow_zero,one_mul]
    apply (hd.small ((tres T).mul (twave s)) ?_).trans (le_add_of_nonneg_left hc)
    intro x _
    simpa using res_small T x
  | succ n ih =>
    push_cast at hs
    have ht : |s| + |T| ≤ r := by nlinarith [abs_nonneg T]
    have h1 : |D (fun x => pulse T x * wave s x)| ≤ c := by
      simpa using ((Tube.start h).step hd T).2 s (by simpa)
    have h2 := ih (T+s) (by linarith [abs_add_le T s])
    have he : (fun x => res T x * wave s x) =
        (fun x => (mass:ℂ)*(pulse T x * wave s x) +
          (decay:ℂ)*(res T x * wave (T+s) x)) := by
      ext1 x
      rw [wave_add]
      linear_combination wave s x * res_step T x
    have hm := mass_pos.le
    have hp := decay_pos.le
    have h3 := (tpulse T).mul (twave s)
    have h4 := (tres T).mul (twave (T+s))
    rw [he,hd.add ((ctest _).mul h3) ((ctest _).mul h4),hd.scale mass h3,hd.scale decay h4]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hm,abs_of_nonneg hp]
    exact (add_le_add (mul_le_mul_of_nonneg_left h1 hm)
      (mul_le_mul_of_nonneg_left h2 hp)).trans_eq (by unfold mass; ring)

lemma ward_bound (hd : Signal D M) (hc : 0 ≤ c) (ht : 0 < T)
    (n : ℕ) (h : ∀ t, |t| ≤ n*T → |D (wave t)| ≤ c) :
    T * |D (fun x => Complex.I * liftR (ward T) x)| ≤ 2*(c + decay^n*M) := by
  have h1 := hd.geom hc h T n 0 (by simp [abs_of_pos ht])
  have h2 := hd.geom hc h (-T) n 0 (by simp [abs_of_pos ht])
  simp only [wave_zero,mul_one] at h1 h2
  nth_rw 1 [← abs_of_pos ht]
  rw [← abs_mul,← hd.scale T ((ctest _).mul (tward ht))]
  simp_rw [← res_diff]
  rw [hd.minus (tres _) (tres _)]
  exact (abs_sub ..).trans (by linarith)

end Signal

end CylinderZ
