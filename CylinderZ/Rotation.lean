module

public import CylinderZ.Separation

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {X Y U : Op H} {t : ℝ}

lemma unit_vec (hu : U ∈ unitary (Op H)) (v : H) : ‖U v‖ = ‖v‖ := by
  have he : ⟪U v,U v⟫_ℂ = ⟪v,v⟫_ℂ := by
    have h : star U * U = 1 := hu.1
    calc
      _ = ⟪v,(star U * U) v⟫_ℂ := by
        rw [mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right]
      _ = _ := by rw [h,one_apply_eq_self]
  have hh := congrArg Complex.re he
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at hh
  change ((↑‖U v‖:ℂ)^2).re = ((↑‖v‖:ℂ)^2).re at hh
  rw [← Complex.ofReal_pow,← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_re] at hh
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh

lemma rot_eval (X : Op H) (v : H) (t : ℝ) :
    HasDerivAt (fun s => rot X s v) (Complex.I • rot X t (X v)) t := by
  have h := ((ContinuousLinearMap.apply ℂ H v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const (Complex.I • X) t)
  change HasDerivAt (fun s => rot X s v) ((rot X t * (Complex.I • X)) v) t at h
  rwa [mul_apply_eq_comp,smul_apply,map_smul] at h

lemma rot_eval_cont (X : Op H) (v : H) : Continuous (fun t => rot X t v) :=
  continuous_iff_continuousAt.mpr fun t => (rot_eval X v t).continuousAt

lemma step_vec {f g : ℝ → H} {C : ℝ} (hf : ∀ s, HasDerivAt f (g s) s)
    (hg : Continuous g) (ht : 0 ≤ t) (hd : ∀ s ∈ Icc 0 t, ‖g s‖ ≤ C) :
    ‖f t - f 0‖ ≤ C*t := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hf s)
      (hg.intervalIntegrable 0 t)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=t) (f:=g) (C:=C) (by
      rw [uIoc_of_le ht]
      exact fun s hs => hd s ⟨hs.1.le,hs.2⟩)
  simpa [abs_of_nonneg ht] using hb

lemma rot_vanish (hx : star X = X) (ht : 0 ≤ t) (v : H) :
    ‖rot X t v - v‖ ≤ ‖X v‖ * t := by
  have h := step_vec (rot_eval X v) (continuous_const.smul (rot_eval_cont X (X v))) ht
    (C:=‖X v‖) (by
      intro s _
      rw [norm_smul,Complex.norm_I,one_mul,unit_vec (rot_mem hx _)])
  simpa using h

lemma rot_recover (hx : star X = X) (ht : 0 ≤ t) (v : H) :
    ‖X v‖ * t ≤ ‖rot X t v - v‖ + ‖X (X v)‖ * t^2 := by
  let f := fun s : ℝ => rot X s v - s • (Complex.I • X v)
  let g := fun s => Complex.I • (rot X s (X v) - X v)
  have hd (s : ℝ) : HasDerivAt f (g s) s := by
    simpa only [f,g,smul_sub,one_smul] using!
      (rot_eval X v s).sub ((hasDerivAt_id' s).smul_const (Complex.I • X v))
  have hc : Continuous g := continuous_const.smul ((rot_eval_cont X _).sub continuous_const)
  have hh := step_vec hd hc ht (C:=‖X (X v)‖ * t) (by
    intro s hs
    rw [show g s = _ from rfl,norm_smul,Complex.norm_I,one_mul]
    exact (rot_vanish hx hs.1 _).trans (mul_le_mul_of_nonneg_left hs.2 (norm_nonneg _)))
  have he : f t - f 0 = rot X t v - v - t • (Complex.I • X v) := by
    simp [f,sub_right_comm]
  rw [he, mul_assoc,← sq] at hh
  have hn := (abs_norm_sub_norm_le ..).trans hh
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ht,Complex.norm_I,one_mul] at hn
  linarith [(abs_le.mp hn).1]


def meter (X : Op H) (t : ℝ) := (1/2:ℝ) • (rot X t - 1)

lemma meter_norm (X : Op H) (v : H) (t : ℝ) :
    ‖meter X t v‖ = (1/2)*‖rot X t v - v‖ := by
  rw [meter,smul_apply,sub_apply,one_apply_eq_self,norm_smul,Real.norm_of_nonneg (by norm_num)]

lemma meter_le (hx : star X = X) (t : ℝ) : ‖meter X t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [meter_norm,one_mul]
  have h := norm_sub_le (rot X t v) v
  rw [unit_vec (rot_mem hx t)] at h
  linarith

lemma meter_low (K : Energy H) (hx : star X = X) (ht : 0 ≤ t) :
    ‖meter X t K.Ω‖ ≤ (1/2) * ((‖Y K.Ω‖+‖Y-X‖) * t) := by
  rw [meter_norm]
  have h := (abs_norm_sub_norm_le _ _).trans
    (show ‖Y K.Ω-X K.Ω‖ ≤ ‖Y-X‖ by rw [← sub_apply]; exact norm_Ω _ _)
  exact mul_le_mul_of_nonneg_left ((rot_vanish hx ht K.Ω).trans
    (mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp h).1]) ht)) (by norm_num)

lemma meter_high (K : Energy H) (hx : star X = X) (hy : star Y = Y) (ht : 0 ≤ t) :
    ‖Y K.Ω‖ * t ≤ 2*‖meter X t K.Ω‖ + ‖Y-X‖*t + ‖Y (Y K.Ω)‖ * t^2 := by
  have hd := (norm_Ω K _).trans (rot_bound hy hx ht)
  rw [sub_apply] at hd
  have he := norm_sub_le_norm_sub_add_norm_sub (rot Y t K.Ω) (rot X t K.Ω) K.Ω
  rw [meter_norm]
  linarith [rot_recover hy ht K.Ω]

lemma meter_mem {S : StarSubalgebra ℂ (Op H)} [FiniteDimensional ℂ S]
    (h : X ∈ S) (t : ℝ) : meter X t ∈ S :=
  scalar_mem _ (S.sub_mem (rot_mem_loc h _) S.one_mem) _

lemma map_meter {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {S : StarSubalgebra ℂ (Op H)} [FiniteDimensional ℂ S]
    (φ : S →⋆ₐ[ℂ] Op V) (X : S) (t : ℝ) :
    φ ⟨_,meter_mem X.property t⟩ = meter (φ X) t := by
  have he : (⟨_,meter_mem X.property t⟩ : S) =
      (1/2:ℝ) • (NormedSpace.exp (t • (Complex.I • X)) - 1) := by
    apply Subtype.ext
    change meter X t = S.subtype ((1/2:ℝ) • (NormedSpace.exp (t • (Complex.I • X)) - 1))
    rw [alg_smulR,map_sub,map_one,alg_exp,alg_smulR,map_smul]
    rfl
  rw [he,alg_smulR,map_sub,map_one,alg_exp,alg_smulR,map_smul]
  rfl

namespace Sheet

variable {L R r k : ℕ} {x y z : Site} {J : ℝ} (A : Sheet H L R J)

lemma finite_self {X : Op H} (hx : star X = X) (x : Site) (r : ℕ) (T : ℝ) (n : ℕ) :
    star (A.finiteTime x r T n X) = A.finiteTime x r T n X := by
  have hh := roll_map T n (starL ℝ : Op H ≃L[ℝ] Op H).toContinuousLinearMap
    (evo_cont (A.G x r) X) 0
  change star (A.finiteTime x r T n X) = roll T n (fun t => star (evolve (A.G x r) X t)) 0 at hh
  simp only [evolve_self (A.G_skew x r) hx] at hh
  exact hh
end Sheet


/-- The same bounded test gives a one-sided comparison of second moments.
The fourth moment is needed only in the receiving representation. -/
lemma transfer_test {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (K : Energy H) (Q : Energy V) {B D : Op V} {u ε C : ℝ}
    (hx : star X = X) (hb : star B = B) (hd : star D = D)
    (hu : 0 < u) (he : 0 < ε) (ht : 0 < t) (hc : C*t ≤ ε/2)
    (h1 : ‖Y K.Ω‖ ≤ Real.sqrt u/t)
    (h2 : ‖Y-X‖ ≤ Real.sqrt u/t) (h3 : ‖D-B‖ ≤ ε/4)
    (h4 : ‖D (D Q.Ω)‖ ≤ C)
    (h5 : ‖meter X t K.Ω‖^2 ≤ u → ‖meter B t Q.Ω‖^2 ≤ (ε*t/8)^2) :
    ‖D Q.Ω‖ ≤ ε := by
  have hlo : ‖meter X t K.Ω‖ ≤ Real.sqrt u := by
    refine (meter_low (Y:=Y) K hx ht.le).trans ?_
    linarith [(le_div_iff₀ ht).mp h1,(le_div_iff₀ ht).mp h2]
  have hl := h5 ((pow_le_pow_left₀ (norm_nonneg _) hlo 2).trans_eq (Real.sq_sqrt hu.le))
  have hm := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ε*t/8)).mp hl
  have hh := meter_high Q hb hd ht.le
  apply le_of_mul_le_mul_right _ ht
  linarith [mul_le_mul_of_nonneg_right h3 ht.le, mul_le_mul_of_nonneg_right h4 (sq_nonneg t),
    mul_le_mul_of_nonneg_right hc ht.le]

end CylinderZ
