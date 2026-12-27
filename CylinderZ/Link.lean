module

public import CylinderZ.Pulse
public import CylinderZ.Blur

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Energy

variable (K : Energy H) {s r t T : ℝ} {f g : ℝ → ℂ}


lemma res_op (s T : ℝ) :
    K.P s * K.q (res T) - T • (Complex.I • (K.D s * K.q (res T))) = K.P s := by
  unfold P D
  rw [← K.mul (tgate s) (tres T),← K.mul (tcut s) (tres T),
    ← K.smul _ ((tcut s).mul (tres T)),← K.smulR _ ((ctest _).mul ((tcut s).mul (tres T))),
    ← K.sub ((tgate s).mul (tres T)) ((ctest _).mul ((ctest _).mul ((tcut s).mul (tres T))))]
  apply congrArg K.q
  funext x
  rw [cutE, res]
  field_simp [denom_ne T x]
  unfold denom
  ring

lemma pulse_op (T : ℝ) :
    K.q (pulse T) = (mass⁻¹ : ℝ) • ((1 - decay • K.U T) * K.q (res T)) := by
  unfold U
  simp only [← K.smulR decay (twave T), ← K.q_one, ← K.sub (ctest 1) ((ctest _).mul (twave T)),
    ← K.mul ((ctest 1).sub ((ctest _).mul (twave T))) (tres T),
    ← K.smulR _ (((ctest 1).sub ((ctest _).mul (twave T))).mul (tres T))]
  apply congrArg K.q
  funext x
  simp only [pulse,Complex.ofReal_inv]
  ring

lemma cont_U_P (s : ℝ) : Continuous (fun t => K.U t * K.P s) :=
  continuous_iff_continuousAt.mpr fun t => (K.hasDeriv_U_P s t).continuousAt

lemma damp_U_P (s T : ℝ) :
    damp T (fun t => K.U t * K.P s) = K.q (pulse T) * K.P s := by
  let R := K.q (res T)
  let F (t : ℝ) := K.U t * K.P s * R
  let D (t : ℝ) := (Complex.I • (K.U t * K.D s)) * R
  have hd (t : ℝ) : HasDerivAt F (D t) t := (K.hasDeriv_U_P s t).mul_const R
  have hc : Continuous D := by
    have he : D = fun t => Complex.I • ((K.U t * K.P s) * K.D s) * R := by
      funext t
      simp only [D,mul_assoc,K.PD (le_refl s), smul_mul_assoc]
    rw [he]
    exact ((continuous_const (y:=Complex.I)).smul ((K.cont_U_P s).mul continuous_const)).mul continuous_const
  have hcF : Continuous F := (K.cont_U_P s).mul continuous_const
  have he (t : ℝ) : F t - T • D t = K.U t * K.P s := by
    have h := congrArg (fun B => K.U t * B) (K.res_op s T)
    simpa only [mul_sub, mul_smul_comm, mul_assoc,smul_mul_assoc,F,D,R] using h
  have h := damp_deriv T hd hc
  have ht : damp T (fun t => K.U t * K.P s) = damp T F - T • damp T D := by
    rw [show (fun t => K.U t * K.P s) = fun t => F t - T • D t from funext fun t => (he t).symm,
      damp_sub (g:=fun t => T • D t) _ hcF (by fun_prop)]
    have hs := damp_map T (T • ContinuousLinearMap.id ℝ (Op H)) hc
    rw [show T • damp T D = damp T (fun t => T • D t) from hs]
  rw [ht,← neg_sub,h, K.pulse_op]
  have hr : K.P s * R = R * K.P s := (K.commute (tgate _) (tres _)).eq
  simp only [F, K.U_zero, one_mul, ← smul_neg, neg_sub, mul_assoc,hr,
    smul_mul_assoc,sub_mul, R]

variable {K : Energy H}

lemma Orbit.single {X : Op H} (hx : K.Orbit X) (T : ℝ) :
    damp T (fun t => K.τ t X) K.Ω = K.q (pulse T) (X K.Ω) := by
  let L := (ContinuousLinearMap.apply ℂ H K.Ω).restrictScalars ℝ
  have hh := damp_map T L hx
  change damp T (fun t => K.τ t X) K.Ω = damp T (fun t => K.τ t X K.Ω) at hh
  rw [hh]
  have eq (s : ℝ) : K.P s (damp T (fun t => K.τ t X K.Ω)) =
      K.P s (K.q (pulse T) (X K.Ω)) := by
    have hc : Continuous (fun t => K.τ t X K.Ω) := L.continuous.comp hx
    have he := damp_map T ((K.P s).restrictScalars ℝ) hc
    change K.P s (damp T (fun t => K.τ t X K.Ω)) =
      damp T (fun t => K.P s (K.τ t X K.Ω)) at he
    rw [he,← mul_apply_eq_comp,(show K.P s * K.q (pulse T) = K.q (pulse T) * K.P s from (K.commute (tgate s) (tpulse T)).eq),← K.damp_U_P]
    have h1 := damp_map T ((ContinuousLinearMap.apply ℂ H (X K.Ω)).restrictScalars ℝ)
      (K.cont_U_P s)
    change damp T (fun t => K.U t * K.P s) (X K.Ω) =
      damp T (fun t => (K.U t * K.P s) (X K.Ω)) at h1
    rw [h1]
    simp only [K.τ_Ω,K.UP, mul_apply_eq_comp]
  exact tendsto_nhds_unique (K.exhaustive _) ((K.exhaustive (K.q (pulse T) (X K.Ω))).congr (fun s => (eq s).symm))

lemma Orbit.vac {X : Op H} (hx : K.Orbit X) (T : ℝ) (n : ℕ) :
    K.blur T n X K.Ω = K.q (fun x => pulse T x ^ n) (X K.Ω) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hx.step, (hx.iter T n).single, ih,← mul_apply_eq_comp,
      ← K.mul (tpulse T) ((tpulse T).pow n)]
    simp only [pow_succ']

end Energy

end CylinderZ
