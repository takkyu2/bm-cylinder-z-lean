module

public import CylinderZ.Corners

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {r a b C M T : ℝ}

/-- Telescope before removing the upper spectral cutoff. -/
lemma double_exhaust {V : Type*} [NormedAddCommGroup V] {f : ℝ → V} {v : V}
    (h : Tendsto f atTop (𝓝 v)) (hr : 0 < r) (hm : 0 ≤ M) (h0 : ‖f (2*r)‖ ≤ C)
    (hs : ∀ a, 2*r ≤ a → ‖f (2*a) - f a‖ ≤ M * (r/a)) :
    ‖v‖ ≤ C + M := by
  have hi (j : ℕ) : 2*r ≤ 2^j * (2*r) := by
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hx (j : ℕ) : ‖f (2^j*(2*r))‖ ≤ C + M - 2*M*(r / (2^j*(2*r))) := by
    induction j with
    | zero =>
      rw [pow_zero, one_mul, show r/(2*r) = 1/2 by field_simp]
      linarith
    | succ j ih =>
      rw [pow_succ',mul_assoc (2:ℝ)]
      generalize he : 2^j*(2*r) = u at *
      have ha := hi j
      rw [he] at ha
      have hu : 0 < u := by linarith
      rw [show r/(2*u) = (r/u)/2 by ring]
      exact (norm_le_norm_sub_add _ (f u)).trans ((add_le_add (hs u ha) ih).trans_eq (by ring))
  have h2 : Tendsto (fun j : ℕ => (2:ℝ)^j*(2*r)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const (by positivity)
  exact le_of_tendsto ((h.comp h2).norm) (Eventually.of_forall fun j =>
    (hx j).trans (sub_le_self _ (by positivity)))

lemma decay_six (ht : 0 < T) (hr : 0 < r) (ha : r ≤ a) (_hm : 0 ≤ M)
    (h : 8 ≤ M*T*r) (k : ℕ) (hk : k ≤ 5) :
    (8/(T*a))^6 * a^k ≤ M^6*r^k*(r/a) := by
  have hap := hr.trans_le ha
  have he : 8/(T*a) ≤ M*(r/a) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hap]
    calc
      _ ≤ (M*T*r)*a := mul_le_mul_of_nonneg_right h hap.le
      _ = _ := by ring
  calc
    _ ≤ (M*(r/a))^6 * a^k :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he _) (by positivity)
    _ ≤ (M^6 * (r/a)^(k+1)) * a^k := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_of_le_one (by positivity : 0 ≤ r/a) ((div_le_one hap).mpr ha) (by omega)
    _ = _ := by rw [pow_succ (r/a), div_pow]; field_simp

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Energy

variable {K : Energy H} {X : Op H}

/-- The large-s extension of a two-sided low-energy compression bound. -/
def Soft (K : Energy H) (X : Op H) (r C : ℝ) :=
  ∀ s, r ≤ s → ‖K.P s * X * K.P s‖ ≤ C*s^2

lemma enlarge {s₀ : ℝ} {J : ℝ} (hs : 0 < s₀) (hj : 0 ≤ J) (hb : ‖X‖ ≤ J)
    (h : ∀ s, r ≤ s → s ≤ s₀ → ‖K.P s * X * K.P s‖ ≤ C*s^2) :
    K.Soft X r (max C (J/s₀^2)) := by
  intro s hr
  rcases le_total s s₀ with h'|h'
  · exact (h s hr h').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  calc
    _ ≤ ‖X‖ := (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (K.P_bound s)).trans
      ((norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) (K.P_bound s))))
    _ ≤ J := hb
    _ = (J/s₀^2)*s₀^2 := by field_simp
    _ ≤ _ := mul_le_mul (le_max_right ..) (pow_le_pow_left₀ hs.le h' _) (sq_nonneg _)
      (le_max_of_le_right (by positivity))

lemma Soft.up (h : K.Soft X r C) (ha : r ≤ a) : K.Soft X a C :=
  fun b hb => h b (ha.trans hb)

lemma Soft.pair (h : K.Soft X r C) (ha : r ≤ a) :
    ‖K.P a * X * K.P r‖ ≤ C*a^2 := by
  rw [show K.P a * X * K.P r = (K.P a * X * K.P a) * K.P r by
    rw [mul_assoc _ (K.P a), K.mul_P ha]]
  exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (K.P_bound _)).trans (h a ha))

lemma Soft.below (h : K.Soft X r C) (hx : K.Orbit X) (hr : 0 < r)
    (ht : 0 < T) (n : ℕ) :
    ‖K.P (2*r) * K.blur T n X * K.P r‖ ≤ 4*C*r^2 := by
  rw [hx.corner (K.P_one _) (K.P_one _)]
  exact (K.blur_norm ht.le ..).trans ((h.pair (by linarith : r ≤ 2*r)).trans_eq (by ring))

lemma Soft.above (h : K.Soft X r C) (hx : K.Orbit X) (hr : 0 < r)
    (ht : 0 < T) (ha : 2*r ≤ a) :
    ‖K.row a (2*a) * K.blur T 6 X * K.P r‖ ≤ (8/(T*a))^6 * (4*C*a^2) := by
  have hap : 0 < a := by linarith
  have hb : a ≤ 2*a := by linarith
  refine (hx.gap ht hap hb hr.le ha 6).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [show K.row a (2*a)*X*K.P r = K.row a (2*a)*(K.P (2*a)*X*K.P r) by
    rw [← mul_assoc,← mul_assoc,K.row_P hb]]
  exact (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (K.row_bound ..)).trans
    ((h.pair (by linarith : r ≤ 2*a)).trans_eq (by ring)))

def apron (C M : ℝ) := 4*C + 4*C*M^6

lemma apron_nonneg (hc : 0 ≤ C) (M : ℝ) : 0 ≤ apron C M := by unfold apron; positivity

lemma Soft.column (h : K.Soft X r C) (hx : K.Orbit X) (hr : 0 < r)
    (ht : 0 < T) (hm : 0 ≤ M) (hc : 0 ≤ C) (hg : 8 ≤ M*T*r) :
    ‖K.blur T 6 X * K.P r‖ ≤ apron C M*r^2 := by
  rw [apron, add_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [add_mul]
  let Y := K.blur T 6 X
  apply double_exhaust (f:=fun s => K.P s ((Y*K.P r) v)) (K.exhaustive _) hr (by positivity)
  · rw [← mul_apply_eq_comp,← mul_assoc]
    exact ((K.P (2*r)*Y*K.P r).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (h.below hx hr ht 6) (norm_nonneg _))
  intro a ha
  rw [← sub_apply,← mul_apply_eq_comp,← mul_assoc]
  change ‖(K.row a (2*a)*Y*K.P r) v‖ ≤ _
  refine ((K.row a (2*a)*Y*K.P r).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right (h.above hx hr ht ha) (norm_nonneg _)).trans ?_)
  have he := decay_six ht hr (by linarith : r ≤ a) hm hg 2 (by decide)
  convert mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 4*C*‖v‖) using 1 <;> ring

end Energy

end CylinderZ
