module

public import CylinderZ.Comparison
public import CylinderZ.Ward

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {X Y : Op H} {ν : ℝ}

lemma bracket_skew (hx : star X = X) (hy : star Y = Y) :
    star (bracket X Y) = -bracket X Y := by
  rw [bracket,star_sub,star_mul,star_mul,hx,hy,neg_sub]

lemma bracket_smul (X Y : Op H) (c : ℂ) : bracket X (c • Y) = c • bracket X Y := by
  rw [bracket,bracket,smul_sub,smul_mul_assoc,mul_smul_comm]

lemma smul_bracket (X Y : Op H) (c : ℂ) : bracket (c • X) Y = c • bracket X Y := by
  rw [bracket,bracket,smul_sub,smul_mul_assoc,mul_smul_comm]

lemma ev_double (K : Energy H) (hx : star X = X) (hy : star Y = Y) :
    (K.ev (bracket (Complex.I • Y) (bracket X ((-Complex.I) • Y)))).re =
    2*(⟪Y K.Ω,bracket X Y K.Ω⟫_ℂ).re := by
  have he := ev_pair K (bracket X Y) Y
  rw [bracket_skew hx hy,neg_mul,Energy.ev,neg_apply,inner_neg_right] at he
  rw [bracket_smul,smul_bracket,bracket_smul,smul_smul,mul_neg,
    Complex.I_mul_I,neg_neg,one_smul]
  change (K.ev (Y * bracket X Y - bracket X Y * Y)).re = _
  rw [Energy.ev,sub_apply,inner_sub_right,sub_eq_add_neg,he,Complex.add_re]
  rw [← Energy.ev,ev_herm K Y _ hy,← Complex.conj_re ⟪bracket X Y K.Ω,_⟫_ℂ,inner_conj_symm]
  ring

lemma Energy.phase_form (K : Energy H) (f : ℝ → ℂ) (w : H) :
    K.form f ((-Complex.I) • w) = K.form f w := by
  rw [form,form,map_smul,inner_smul_left,inner_smul_right,map_neg,
    Complex.conj_I,neg_neg,← mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_mul]

lemma Energy.shift_form (K : Energy H) {f : ℝ → ℝ} (hf : Test (liftR f)) (hz : f 0 = 0)
    (v : H) (z : ℂ) : K.form (liftR f) (v-z • K.Ω) = K.form (liftR f) v := by
  have he := K.vacuum hf
  simp only [liftR,hz,Complex.ofReal_zero,zero_smul] at he
  have ha : ⟪K.Ω,K.q (liftR f) v⟫_ℂ = 0 := by
    rw [← K.selfAdj hf (by simp [liftR]),ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right,he,inner_zero_left]
  rw [form,form,map_sub,map_smul,he,smul_zero,sub_zero,inner_sub_left,inner_smul_left,
    ha,mul_zero,sub_zero]

namespace Sheet
variable {R : ℕ} {J ρ : ℝ} (A : Sheet H 0 R J)

lemma source_mem (n : ℕ) (f : Site → ℝ) : A.source n f ∈ A.loc 0 n :=
  (A.loc 0 n).sum_mem fun _ hx => scalar_mem _ (A.charge_mem hx) _

lemma source_self (n : ℕ) (f : Site → ℝ) : star (A.source n f) = A.source n f := by
  simp only [source,star_sum,star_smul,star_trivial,A.nself]

lemma vector_source (ρ : ℝ) (n : ℕ) (f : Site → ℝ) :
    A.vector ρ (box 0 n) f = A.source n f A.K.Ω -
      ((∑ x ∈ box 0 n, ((f x:ℂ) * ρ))) • A.K.Ω := by
  simp only [source,vector,v,density,sub_apply,smul_apply,one_apply_eq_self,smul_sub,
    sum_apply, Finset.sum_sub_distrib,Finset.sum_smul]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by rw [← Complex.coe_smul,smul_smul]

lemma kubo_form (ρ : ℝ) (hν : 0 < ν) (n : ℕ) (f : Site → ℝ) :
    A.kubo ν n f = A.K.form (liftR (ward ν⁻¹)) (A.vector ρ (box 0 n) f) := by
  let X := A.block 0 (n+R)
  let Y := A.source n f
  have hd : HasDerivAt (fun t => A.K.τ t Y) (Complex.I • bracket X Y) 0 := by
    rw [← smul_bracket]
    exact A.generate 0 n (.inl rfl) Y (A.source_mem _ _)
  rw [A.vector_source,A.K.shift_form (tward (inv_pos.mpr hν)) (by simp [ward])]
  change (A.K.ev (bracket (Complex.I • Y) (bracket X ((-Complex.I) • Y)))).re -
    A.K.form (liftR (param ν)) (bracket X ((-Complex.I) • Y) A.K.Ω) = _
  rw [ev_double A.K (A.block_self 0 (n+R)) (A.source_self n f),
    bracket_smul,smul_apply,A.K.phase_form]
  exact A.K.ward_form _ _ hν (A.K.deriv_on_vac hd)

variable {A} in
lemma probe_limit (hu : A.Uniform ρ) (hν : 0 < ν) (u : Direction) (p : ℝ) :
    Tendsto (A.probe ν u p) atTop
      (𝓝 (fourier (A.corr ρ (ward ν⁻¹) 0) u p / p^2)) := by
  have hf := hu.reg_ward (inv_pos.mpr hν)
  apply ((hf.rapid.bulk u p).div_const (p^2)).congr'
  filter_upwards with n
  simp only [probe,A.kubo_form ρ hν,hf.stationary.quad,harmonic]

variable {A} in
theorem Uniform.longitudinal (hu : A.Uniform ρ) : A.Longitudinal ρ := by
  intro ν hν u
  have hf := hu.reg_ward (inv_pos.mpr hν)
  exact ⟨_,fun p _ => probe_limit hu hν u p,hf.rapid.origin hf.zero u⟩

end Sheet

end CylinderZ
