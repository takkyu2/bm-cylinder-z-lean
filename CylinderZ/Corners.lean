module

public import CylinderZ.Blur

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Energy

variable (K : Energy H) {s r t T : ℝ} {f g : ℝ → ℂ}


lemma P_one (s : ℝ) (t : ℝ) : Commute (K.P s) (K.U t) := (K.UP t s).symm

lemma P_cont_tau (a b : ℝ) (X : Op H) (t : ℝ) :
    HasDerivAt (fun u => K.τ u (K.P a * X * K.P b))
      (Complex.I • (K.D a * K.τ t (K.P a * X * K.P b) -
        K.τ t (K.P a * X * K.P b) * K.D b)) t := by
  have hn : HasDerivAt (fun u => K.U (-u) * K.P b)
      (-(Complex.I • (K.U (-t) * K.D b))) t := by
    simpa only [Function.comp_def,neg_one_smul] using!
      (K.hasDeriv_U_P b (-t)).scomp t (hasDerivAt_id' t).neg
  have h := ((K.hasDeriv_U_P a t).mul_const X).fun_mul hn
  have eq (u : ℝ) : K.τ u (K.P a * X * K.P b) =
      K.U u * K.P a * X * (K.U (-u) * K.P b) := by
    simp only [τ, K.U_star, mul_assoc, K.UP (-u) b]
  simp_rw [eq]
  convert h using 1
  simp only [mul_assoc, smul_mul_assoc, mul_smul_comm, mul_neg, smul_add, smul_neg,sub_eq_add_neg,
    K.PD (le_refl b)]
  rw [← mul_assoc (K.D a) (K.U t),K.DU, mul_assoc,← mul_assoc (K.D a) (K.P a),K.DP (le_refl a)]

lemma buffered {X : Op H} {a b : ℝ} (ha : K.P a * X = X) (hb : X * K.P b = X) (t : ℝ) :
    HasDerivAt (fun u => K.τ u X)
      (Complex.I • (K.D a * K.τ t X - K.τ t X * K.D b)) t := by
  simpa only [ha,hb] using K.P_cont_tau a b X t

lemma block_damp {X : Op H} {a b : ℝ} (ha : K.P a * X = X) (hb : X * K.P b = X)
    (ht : 0 < T) :
    ‖K.D a * damp T (fun u => K.τ u X) - damp T (fun u => K.τ u X) * K.D b‖ ≤ 4/T * ‖X‖ := by
  let F := fun u => K.τ u X
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun t =>
    (K.buffered ha hb t).continuousAt
  have hd : Continuous (fun t => K.D a * F t - F t * K.D b) := by fun_prop
  have h := damp_deriv T (K.buffered ha hb) (show Continuous (fun t => Complex.I •
    (K.D a * F t - F t * K.D b)) by fun_prop)
  change T • damp T (fun t => Complex.I • (K.D a * F t - F t * K.D b)) - damp T F = _ at h
  rw [← damp_scale Complex.I hd,
      damp_sub (f:=fun t => K.D a * F t) (g:=fun t => F t * K.D b) T (by fun_prop) (by fun_prop),
      ← damp_left (K.D a) hc,← damp_right (K.D b) hc,K.τ_zero,sub_eq_iff_eq_add] at h
  have hb' := norm_add_le (mass⁻¹ • (decay • K.τ T X - X)) (damp T F)
  rw [← h,norm_smul, Real.norm_of_nonneg ht.le,norm_smul, Complex.norm_I,one_mul,
    norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr mass_pos.le)] at hb'
  have hx := norm_sub_le (decay • K.τ T X) X
  rw [norm_smul,Real.norm_of_nonneg decay_pos.le,K.τ_norm] at hx
  have he : mass⁻¹ * ‖decay • K.τ T X - X‖ ≤ 3*‖X‖ := by
    rw [inv_mul_le_iff₀ mass_pos]
    unfold mass
    nlinarith only [hx, mul_le_mul_of_nonneg_right decay_half (norm_nonneg X)]
  have hd := damp_norm (f:=F) ht.le (C:=‖X‖) (fun t _ => (K.τ_norm t X).le)
  rw [div_mul_eq_mul_div,le_div_iff₀ ht,mul_comm _ T]
  exact hb'.trans (by linarith)

def row (a b : ℝ) := K.P b - K.P a

lemma row_comm (a b t : ℝ) : Commute (K.row a b) (K.U t) :=
  (K.P_one b t).sub_left (K.P_one a t)

lemma row_bound (a b : ℝ) : ‖K.row a b‖ ≤ 1 := by
  unfold row P
  rw [← K.sub (tgate b) (tgate a)]
  refine K.bound ((tgate b).sub (tgate a)) fun x _ => ?_
  unfold gate
  split <;> split <;> simp

lemma P_row {a b : ℝ} (h : a ≤ b) : K.P b * K.row a b = K.row a b := by
  rw [row,mul_sub,K.P_mul le_rfl,K.mul_P h]

lemma row_P {a b : ℝ} (h : a ≤ b) : K.row a b * K.P b = K.row a b := by
  rw [row,sub_mul,K.P_mul le_rfl,K.P_mul h]

lemma row_row {a b : ℝ} (h : a ≤ b) : K.row a b * K.row a b = K.row a b := by
  simp only [row,sub_mul,mul_sub,K.P_mul h,K.mul_P h,K.P_mul (le_refl a),K.P_mul (le_refl b),sub_self,sub_zero]

lemma row_D {a b : ℝ} (ha : 0 < a) (h : a ≤ b) (X : Op H)
    (hx : K.row a b * X = X) : a * ‖X‖ ≤ ‖K.D b * X‖ := by
  let g (x : ℝ) := if x ≤ a then (0 : ℂ) else (a:ℂ)/x
  have hg : ∀ x, 0 ≤ x → ‖g x‖ ≤ 1 := by
    intro x hx'
    unfold g
    split
    · simp
    next h' =>
      have hax := lt_of_not_ge h'
      rw [norm_div,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg ha.le,
        Real.norm_of_nonneg hx',div_le_one (ha.trans hax)]
      exact hax.le
  have ht : Test g := ⟨Measurable.ite measurableSet_Iic measurable_const (measurable_const.div Complex.continuous_ofReal.measurable),1,hg⟩
  have he : K.q g * K.D b = a • K.row a b := by
    unfold D row P
    rw [← K.mul ht (tcut _), ← K.sub (tgate b) (tgate a),
      ← K.smulR _ ((tgate b).sub (tgate a))]
    apply K.same (ht.mul (tcut _)) ((ctest _).mul ((tgate b).sub (tgate a)))
    intro x _
    by_cases he : x ≤ a
    · simp [gate,cutE,g,he,he.trans h]
    · have hne : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha.trans (not_le.mp he)).ne'
      simp [gate,cutE,g,he,div_mul_cancel₀ _ hne]
  calc
    _ = ‖(K.q g * K.D b) * X‖ := by
      rw [he,smul_mul_assoc,hx,norm_smul,Real.norm_of_nonneg ha.le]
    _ ≤ _ := by
      rw [mul_assoc]
      exact (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) (K.bound ht hg))

end Energy

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Energy

variable {K : Energy H} {X : Op H} {a b T r : ℝ}

lemma Orbit.compress (hx : K.Orbit X) {A B : Op H}
    (ha : ∀ t, Commute A (K.U t)) (hb : ∀ t, Commute B (K.U t)) :
    K.Orbit (A * X * B) := by
  have eq (t : ℝ) : K.τ t (A*X*B) = A * K.τ t X * B := by
    simp only [τ, K.U_star, ← mul_assoc, (ha t).eq, mul_assoc _ (K.U (-t)) B, ← (hb (-t)).eq]
  unfold Orbit
  simp_rw [eq]
  have hc : Continuous (fun t => K.τ t X) := hx
  fun_prop

lemma Orbit.gap_step (hx : K.Orbit X) (ht : 0 < T) (ha : 0 < a) (hab : a ≤ b)
    (hr : 0 ≤ r) (hr' : 2*r ≤ a) :
    ‖K.row a b * K.blur T 1 X * K.P r‖ ≤ (8/(T*a)) * ‖K.row a b * X * K.P r‖ := by
  let Y := K.row a b * X * K.P r
  let Z := K.row a b * K.blur T 1 X * K.P r
  have hl : K.P b * Y = Y := by simp only [Y,← mul_assoc, K.P_row hab]
  have hu : Y * K.P r = Y := by rw [show Y = _ from rfl, mul_assoc _ (K.P r),K.P_mul le_rfl]
  have hb : K.row a b * Z = Z := by simp only [Z,← mul_assoc, K.row_row hab]
  have he : Z = damp T (fun u => K.τ u Y) := by
    have hY : K.Orbit Y := hx.compress (K.row_comm a b) (K.P_one r)
    unfold Z
    rw [hx.corner (K.row_comm a b) (K.P_one r), hY.step, blur_zero]
  have h1 : a*‖Z‖ ≤ 4/T * ‖Y‖ + ‖Z‖ * r := by
    refine (K.row_D ha hab Z hb).trans ((norm_le_norm_sub_add _ (Z*K.D r)).trans
      (add_le_add ?_ ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (K.D_bound hr) (norm_nonneg _)))))
    rw [he]
    exact K.block_damp hl hu ht
  change ‖Z‖ ≤ 8 / (T*a) * ‖Y‖
  rw [show 8/(T*a) * ‖Y‖ = (2*(4/T * ‖Y‖))/a by ring,le_div_iff₀ ha]
  nlinarith only [h1,mul_le_mul_of_nonneg_left hr' (norm_nonneg Z)]

lemma Orbit.gap (hx : K.Orbit X) (ht : 0 < T) (ha : 0 < a) (hab : a ≤ b)
    (hr : 0 ≤ r) (hr' : 2*r ≤ a) (n : ℕ) :
    ‖K.row a b * K.blur T n X * K.P r‖ ≤ (8/(T*a))^n * ‖K.row a b * X * K.P r‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := (hx.iter T n).gap_step ht ha hab hr hr'
    have eq : K.blur T 1 (K.blur T n X) = K.blur T (n+1) X := by
      rw [(hx.iter T n).step,blur_zero,hx.step]
    rw [eq] at h
    rw [pow_succ', mul_assoc (8/(T*a))]
    exact h.trans (mul_le_mul_of_nonneg_left ih (by positivity))

end Energy

end CylinderZ
