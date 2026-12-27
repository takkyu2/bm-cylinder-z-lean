module

public import CylinderZ.Resolvent

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {D D' : (ℝ → ℂ) → ℝ} {M N T c : ℝ} {f g : ℝ → ℂ}

def lamp (T E : ℝ) := 2*E*(‖pulse T E‖^2)^6

lemma pulse_star (T x : ℝ) : conj (pulse T x) = pulse (-T) x := by
  simp [pulse,wave_star,res_star]

def word (T : ℝ) (k : ℕ) (x : ℝ) := (pulse (-T) x)^6 * (pulse T x)^k
lemma tword (T : ℝ) (k : ℕ) : Test (word T k) :=
  ((tpulse _).pow 6).mul ((tpulse _).pow _)

lemma lamp_id (T x : ℝ) :
    (T:ℂ) * (Complex.I * liftR (lamp T) x) =
    ((2:ℝ):ℂ) * (word T 6 x - ((mass⁻¹:ℝ):ℂ) *
      (word T 5 x - (decay:ℂ)*(word T 5 x * wave T x))) := by
  have he : ((‖pulse T x‖:ℂ)^2) = pulse (-T) x * pulse T x := by
    rw [← pulse_star,Complex.conj_mul']
  have hp := pulse_eq T x
  unfold denom at hp
  unfold word liftR lamp
  push_cast
  rw [he]
  linear_combination -2 * pulse (-T) x ^ 6 * pulse T x ^ 5 * hp

lemma tlamp (ht : 0 < T) : Test (liftR (lamp T)) := by
  have hb := ((ctest ((2:ℝ):ℂ)).mul ((tword T 6).sub
    ((ctest ((mass⁻¹:ℝ):ℂ)).mul ((tword T 5).sub ((ctest (decay:ℂ)).mul
      ((tword T 5).mul (twave T)))))))
  obtain ⟨C,_,h⟩ := hb.bnd
  refine ⟨by unfold liftR lamp pulse res denom wave; fun_prop,C/T,?_⟩
  intro x hx
  specialize h x hx
  rw [← lamp_id,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_of_nonneg ht.le] at h
  rw [le_div_iff₀ ht,mul_comm]
  exact h

namespace Signal

lemma lamp_est (hd : Signal D M) (ht : 0 < T)
    (h1 : |D (word T 6)| ≤ c) (h2 : |D (word T 5)| ≤ c)
    (h3 : |D (fun x => word T 5 x * wave T x)| ≤ c) :
    T * |D (fun x => Complex.I * liftR (lamp T) x)| ≤ 10*c := by
  have hf := (tword T 5).mul (twave T)
  have hg := (tword T 5).sub ((ctest (decay:ℂ)).mul hf)
  have hh := (tword T 6).sub ((ctest ((mass⁻¹:ℝ):ℂ)).mul hg)
  nth_rw 1 [← abs_of_pos ht]
  rw [← abs_mul,← hd.scale T ((ctest _).mul (tlamp ht))]
  simp_rw [lamp_id]
  rw [hd.scale 2 hh,hd.minus (tword T 6) ((ctest _).mul hg),hd.scale _ hg,
    hd.minus (tword T 5) ((ctest _).mul hf),hd.scale decay hf]
  have hc := (abs_nonneg _).trans h1
  have hi : mass⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ mass_pos]; linarith [mass_half]
  have hb : |D (word T 5) - decay * D (fun x => word T 5 x * wave T x)| ≤ 2*c := by
    apply (abs_sub ..).trans
    rw [abs_mul,abs_of_pos decay_pos,two_mul]
    exact add_le_add h2 ((mul_le_of_le_one_left (abs_nonneg _) (by linarith [decay_half])).trans h3)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (mul_le_mul_of_nonneg_left (abs_sub ..) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [abs_mul,abs_of_pos (inv_pos.mpr mass_pos)]
  linarith [mul_le_mul hi hb (abs_nonneg _) (by norm_num)]

lemma lamp_bound (hd : Signal D M) (ht : 0 < T)
    (h : ∀ t, |t| ≤ 12*T → |D (wave t)| ≤ c) :
    T * |D (fun x => Complex.I * liftR (lamp T) x)| ≤ 10*c := by
  have hh (n : ℕ) : Tube D c (12*T) (6*T+n*T) (word T n) := by
    simpa [abs_of_pos ht] using! (((Tube.start h).power hd (-T) 6).power hd T n)
  apply hd.lamp_est ht
  · exact (hh 6).finish (by norm_num; linarith)
  · exact (hh 5).finish (by norm_num; linarith)
  · exact (hh 5).2 T (by rw [abs_of_pos ht]; norm_num; linarith)

end Signal


lemma Signal.ward_zero (hd : Signal D M) (ht : 0 < T)
    (h : ∀ t, D (wave t) = 0) :
    D (fun x => Complex.I * liftR (ward T) x) = 0 := by
  have htend := (tendsto_pow_atTop_nhds_zero_of_lt_one decay_pos.le
    (by linarith [decay_half])).mul_const M
  have hh : T * |D (fun x => Complex.I * liftR (ward T) x)| ≤ 0 := by
    have hh' := htend.const_mul 2
    rw [zero_mul,mul_zero] at hh'
    apply ge_of_tendsto hh' (Eventually.of_forall _)
    intro n
    simpa only [zero_add] using hd.ward_bound le_rfl ht n (fun t _ => by simp [h])
  exact abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right hh ht)

lemma Signal.lamp_zero (hd : Signal D M) (ht : 0 < T)
    (h : ∀ t, D (wave t) = 0) :
    D (fun x => Complex.I * liftR (lamp T) x) = 0 := by
  have hh := hd.lamp_bound (c:=0) ht (fun t _ => by simp [h])
  rw [mul_zero] at hh
  exact abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right hh ht)

end CylinderZ
