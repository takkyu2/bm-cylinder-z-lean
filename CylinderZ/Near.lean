module

public import CylinderZ.Lamp

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Sheet

variable {R : ℕ} {J ρ T C : ℝ} {x y : Site} {A : Sheet H 0 R J}

def signalAt (A : Sheet H 0 R J) (ρ : ℝ) (x y : Site) :=
  A.K.signal (A.v ρ x) (A.v ρ y)

lemma signalAt_ok (A : Sheet H 0 R J) (ρ : ℝ) (x y : Site) :
    Signal (A.signalAt ρ x y) (‖A.v ρ x‖*‖A.v ρ y‖) :=
  (A.site_orbit ρ y).as_signal _

lemma signal_corr (A : Sheet H 0 R J) (ρ : ℝ) (x y : Site) {f : ℝ → ℝ}
    (hf : Test (liftR f)) :
    A.signalAt ρ x y (fun E => Complex.I * liftR f E) = A.corr ρ f x y :=
  A.K.signal_I _ _ hf

def Stationary (A : Sheet H 0 R J) (ρ : ℝ) (f : ℝ → ℝ) :=
  ∀ x y, A.corr ρ f x y = A.corr ρ f 0 (y-x)

lemma Uniform.ward (h : A.Uniform ρ) (ht : 0 < T) : A.Stationary ρ (ward T) := by
  intro x y
  rw [← A.signal_corr _ _ _ (tward ht),← A.signal_corr _ _ _ (tward ht)]
  apply sub_eq_zero.mp
  exact ((A.signalAt_ok ρ x y).sub (A.signalAt_ok ρ 0 (y-x))).ward_zero ht
    fun t => sub_eq_zero.mpr (congrArg Complex.im (h x y t))

lemma Uniform.lamp (h : A.Uniform ρ) (ht : 0 < T) : A.Stationary ρ (lamp T) := by
  intro x y
  rw [← A.signal_corr _ _ _ (tlamp ht),← A.signal_corr _ _ _ (tlamp ht)]
  apply sub_eq_zero.mp
  exact ((A.signalAt_ok ρ x y).sub (A.signalAt_ok ρ 0 (y-x))).lamp_zero ht
    fun t => sub_eq_zero.mpr (congrArg Complex.im (h x y t))

def localC (C : ℝ) := 8*3^6*C

lemma Low.decay (hl : A.Low ρ C) (hc : 0 ≤ C) (ht : 0 < T)
    (x : Site) (n : ℕ) (hn : 3 ≤ n) (hn' : n ≤ 6) :
    ‖A.K.q (fun E => pulse T E ^ n) (A.v ρ x)‖ ≤ localC C*T⁻¹^2 := by
  refine A.K.spectral_decay hc (hl x) ht ((tpulse _).pow n) (by norm_num : (0:ℝ) ≤ 3^6) ?_ ?_
  · intro E _
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (pulse_small T E) _).trans
      (pow_le_pow_right₀ (by norm_num) hn')
  · intro E hE
    rw [norm_pow,← Nat.add_sub_of_le hn,pow_add,← mul_assoc,← mul_pow]
    have he : (T*E*‖pulse T E‖)^3 ≤ 3^3 :=
      pow_le_pow_left₀ (by positivity) (pulse_fall T E) _
    refine (mul_le_mul he (pow_le_pow_left₀ (norm_nonneg _) (pulse_small T E) _)
      (by positivity) (by norm_num)).trans ?_
    rw [← pow_add,Nat.add_sub_of_le hn]
    exact pow_le_pow_right₀ (by norm_num) hn'

lemma Low.left_right (hl : A.Low ρ C) (hc : 0 ≤ C) (ht : 0 < T)
    (x y : Site) (n : ℕ) (hn : 3 ≤ n) (hn' : n ≤ 6) (t : ℝ) :
    |A.signalAt ρ x y (fun E => word T n E * wave t E)| ≤ (localC C*T⁻¹^2)^2 := by
  let f := fun E => pulse T E ^ 6
  let g := fun E => pulse T E ^ n
  have hf : Test f := (tpulse _).pow _
  have hg : Test g := (tpulse _).pow _
  have he : (fun E => word T n E * wave t E) =
      (fun E => conj (f E) * (wave t E * g E)) := by
    ext1 E
    simp only [word,f,g,map_pow,pulse_star]
    ring
  rw [he,signalAt,Energy.signal,A.K.mul hf.adj ((twave t).mul hg),
    A.K.mul (twave t) hg,A.K.adj hf,mul_apply_eq_comp,mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  have hu : ‖A.K.q (wave t)‖ ≤ 1 := A.K.bound (twave _) (fun _ _ => (norm_wave ..).le)
  rw [sq (localC C*T⁻¹^2)]
  apply (Complex.abs_im_le_norm _).trans
  apply (norm_inner_le_norm ..).trans
  refine mul_le_mul (hl.decay hc ht x 6 (by decide) le_rfl) ?_
    (norm_nonneg _) (by unfold localC; positivity)
  exact ((A.K.q (wave t)).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hu).trans (hl.decay hc ht y n hn hn'))

lemma Low.lamp_near (hl : A.Low ρ C) (hc : 0 ≤ C) (ht : 0 < T) (x y : Site) :
    |A.corr ρ (lamp T) x y| ≤ 10*localC C^2/T^5 := by
  have hh (n : ℕ) (hn : 3 ≤ n) (hn' : n ≤ 6) :
      |A.signalAt ρ x y (word T n)| ≤ (localC C*T⁻¹^2)^2 := by
    simpa only [wave_zero,mul_one] using! hl.left_right hc ht x y n hn hn' 0
  rw [← A.signal_corr _ _ _ (tlamp ht)]
  apply le_of_mul_le_mul_left _ ht
  exact ((A.signalAt_ok ρ x y).lamp_est ht (hh 6 (by decide) le_rfl)
    (hh 5 (by decide) (by decide)) (hl.left_right hc ht x y 5 (by decide) (by decide) T)).trans_eq
      (by field_simp)

end Sheet

end CylinderZ
