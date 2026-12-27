module

public import CylinderZ.Separation

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

def param (ν E : ℝ) := 2*E/(E^2+ν^2)

variable {ν : ℝ}
lemma ward_identity (hν : 0 < ν) (E : ℝ) :
    ward ν⁻¹ E = 2*E-E*(param ν E * E) := by
  unfold ward param
  field_simp
  ring

lemma tparam (hν : 0 < ν) : Test (liftR (param ν)) := by
  have he : liftR (param ν) =
      (fun E => ((ν⁻¹^2:ℝ):ℂ) * liftR (ward ν⁻¹) E) := by
    ext1 E
    rw [liftR,liftR,← Complex.ofReal_mul]
    congr 1
    unfold ward param
    field_simp
    ring
  rw [he]
  exact (ctest _).mul (tward (inv_pos.mpr hν))

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Energy

variable (K : Energy H) {s r t T : ℝ} {f g : ℝ → ℂ}


lemma ward_cut (hν : 0 < ν) (s : ℝ) :
    K.q (liftR (ward ν⁻¹)) * K.P s = (2:ℂ) • K.D s -
      K.D s * (K.q (liftR (param ν)) * K.D s) := by
  have hp := tparam hν
  unfold P D
  rw [← K.mul (tward (inv_pos.mpr hν)) (tgate _),← K.mul hp (tcut _),
    ← K.mul (tcut _) (hp.mul (tcut _)),← K.smul _ (tcut _),
    ← K.sub ((ctest _).mul (tcut _)) ((tcut _).mul (hp.mul (tcut _)))]
  apply congrArg K.q
  funext E
  simp only [cutE,liftR,ward_identity hν,gate]
  split_ifs <;> push_cast <;> ring

lemma deriv_on_vac {X Y : Op H}
    (hd : HasDerivAt (fun t => K.τ t X) (Complex.I • Y) 0) (s : ℝ) :
    K.P s (Y K.Ω) = K.D s (X K.Ω) := by
  let L := (K.P s).comp (ContinuousLinearMap.apply ℂ H K.Ω)
  have h1 := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  have h2 := ((ContinuousLinearMap.apply ℂ H (X K.Ω)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (K.hasDeriv_U_P s 0)
  change HasDerivAt (fun t => K.P s (K.τ t X K.Ω)) (K.P s ((Complex.I • Y) K.Ω)) 0 at h1
  change HasDerivAt (fun t => (K.U t * K.P s) (X K.Ω))
    ((Complex.I • (K.U 0 * K.D s)) (X K.Ω)) 0 at h2
  simp only [K.τ_Ω,smul_apply,map_smul] at h1
  simp only [K.UP,K.U_zero,one_mul,mul_apply_eq_comp,smul_apply] at h2
  exact (smul_right_injective H Complex.I_ne_zero) (h1.unique h2)

lemma ward_form (v w : H) (hν : 0 < ν) (h : ∀ s, K.P s w = K.D s v) :
    2*(⟪v,w⟫_ℂ).re - K.form (liftR (param ν)) w = K.form (liftR (ward ν⁻¹)) v := by
  let P := K.q (liftR (param ν))
  let Q := K.q (liftR (ward ν⁻¹))
  have hw : Tendsto (fun s => K.P s w) atTop (𝓝 w) := K.exhaustive w
  have hv : Tendsto (fun s => K.P s v) atTop (𝓝 v) := K.exhaustive v
  have take {g : ℝ → ℂ} {v : ℂ} (h : Tendsto g atTop (𝓝 v)) :
      Tendsto (fun x => (g x).re) atTop (𝓝 v.re) :=
    (Complex.continuous_re.tendsto _).comp h
  have h1 := ((take ((tendsto_const_nhds (x:=v)).inner (𝕜:=ℂ) hw)).const_mul (2:ℝ)).sub
    (take (hw.inner (𝕜:=ℂ) ((P.continuous.tendsto _).comp hw)))
  have h2 := take ((tendsto_const_nhds (x:=v)).inner (𝕜:=ℂ)
    ((Q.continuous.tendsto _).comp hv))
  apply tendsto_nhds_unique h1 (h2.congr _)
  intro s
  change (⟪v,Q (K.P s v)⟫_ℂ).re =
    2*(⟪v,K.P s w⟫_ℂ).re - (⟪K.P s w,P (K.P s w)⟫_ℂ).re
  unfold Q P
  rw [h,← mul_apply_eq_comp,K.ward_cut hν,sub_apply,smul_apply,
    mul_apply_eq_comp,mul_apply_eq_comp,inner_sub_right,inner_smul_right,Complex.sub_re,
    two_mul,Complex.add_re,two_mul]
  have he : ∀ u : H, ⟪v,K.D s u⟫_ℂ = ⟪K.D s v,u⟫_ℂ := by
    intro u
    nth_rw 1 [← K.D_star s]
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  rw [he (K.q _ _)]

end Energy

end CylinderZ
