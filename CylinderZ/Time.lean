module

public import CylinderZ.Statement

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

/- A positive finite time filter. We retain the exponential on [0,1],
   so its Fourier transform has no real zeros. -/
lemma decay_pos : 0 < decay := Real.exp_pos _
lemma decay_half : decay ≤ 1/2 := by
  unfold decay; linarith [Real.exp_neg_one_lt_d9]
lemma mass_half : 1/2 ≤ mass := by unfold mass; linarith [decay_half]
lemma mass_pos : 0 < mass := by linarith [mass_half]
lemma mass_le : mass ≤ 1 := sub_le_self _ decay_pos.le

lemma mass_eq : ∫ t in (0:ℝ)..1, Real.exp (-t) = mass := by
  have h (t : ℝ) : HasDerivAt (fun x : ℝ => -Real.exp (-x)) (Real.exp (-t)) t := by
    simpa using! (hasDerivAt_id' t).neg.exp.neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    ((by fun_prop : Continuous (fun x : ℝ => Real.exp (-x))).intervalIntegrable _ _)]
  simp [mass, decay,sub_eq_add_neg, add_comm]

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
variable {T C : ℝ} {f g : ℝ → V}

omit [CompleteSpace V] in
lemma damp_int (T : ℝ) (h : Continuous f) :
    IntervalIntegrable (fun t => Real.exp (-t) • f (t*T)) volume 0 1 :=
  (by fun_prop : Continuous _).intervalIntegrable _ _

lemma damp_map (T : ℝ) (L : V →L[ℝ] W) (h : Continuous f) :
    L (damp T f) = damp T (fun t => L (f t)) := by
  rw [damp,damp,map_smul,← L.intervalIntegral_comp_comm (damp_int T h)]
  simp only [map_smul]

omit [CompleteSpace V] in
lemma damp_sub (T : ℝ) (hf : Continuous f) (hg : Continuous g) :
    damp T (fun t => f t - g t) = damp T f - damp T g := by
  simp only [damp,smul_sub,intervalIntegral.integral_sub (damp_int T hf) (damp_int T hg)]

omit [CompleteSpace V] in
lemma damp_add (T : ℝ) (hf : Continuous f) (hg : Continuous g) :
    damp T (fun t => f t + g t) = damp T f + damp T g := by
  simp only [damp,smul_add,intervalIntegral.integral_add (damp_int T hf) (damp_int T hg)]

@[simp] lemma damp_const (T : ℝ) (v : V) : damp T (fun _ => v) = v := by
  rw [damp,intervalIntegral.integral_smul_const,mass_eq,inv_smul_smul₀ mass_pos.ne']

omit [CompleteSpace V] in
lemma damp_norm (ht : 0 ≤ T) (h : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ C) : ‖damp T f‖ ≤ C := by
  rw [damp,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr mass_pos.le),
    inv_mul_le_iff₀ mass_pos,← mass_eq,← intervalIntegral.integral_mul_const]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (ae_of_all _ (fun t ht' => ?_)) ((by fun_prop : Continuous (fun x : ℝ => Real.exp (-x) * C)).intervalIntegrable _ _)
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (h _ ⟨mul_nonneg ht'.1.le ht,
    mul_le_of_le_one_left ht ht'.2⟩) (Real.exp_pos _).le

omit [CompleteSpace V] in
lemma damp_parameter {X : Type*} [TopologicalSpace X] (T : ℝ) {F : X → ℝ → V}
    (hf : Continuous (Function.uncurry F)) : Continuous (fun x => damp T (F x)) := by
  unfold damp
  apply continuous_const.smul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun x t => Real.exp (-t) • F x (t*T)) _ continuous_const
  exact (Real.continuous_exp.comp continuous_snd.neg).smul (hf.comp
    (continuous_fst.prodMk (continuous_snd.mul continuous_const)))

/-- Integration by parts in operator norm on a bounded energy block. -/
lemma damp_deriv {f' : ℝ → V} (T : ℝ)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hc : Continuous f') :
    T • damp T f' - damp T f = mass⁻¹ • (decay • f T - f 0) := by
  have hf := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  let F (t : ℝ) := Real.exp (-t) • f (t*T)
  let D (t : ℝ) := T • (Real.exp (-t) • f' (t*T)) - F t
  have h (t : ℝ) : HasDerivAt F (D t) t := by
    have ha : HasDerivAt (fun x : ℝ => x*T) T t := by simpa using (hasDerivAt_id' t).mul_const T
    have he : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id' t).neg.exp
    have h1 := he.smul ((hd (t*T)).scomp t ha)
    simpa only [F,D,Pi.smul_def,Function.comp_def,neg_smul,smul_comm (Real.exp _) T,
      sub_eq_add_neg] using! h1
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (fun t _ => h t) ((by unfold D F; fun_prop : Continuous D).intervalIntegrable _ _)
  unfold D F at hh
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous (fun y => T • Real.exp (-y) • f' (y * T))).intervalIntegrable _ _) (damp_int T hf),
    intervalIntegral.integral_smul,one_mul,neg_zero,Real.exp_zero,one_smul,zero_mul] at hh
  rw [damp,damp,smul_comm T mass⁻¹,← smul_sub,hh,decay]

omit [CompleteSpace V] in
lemma roll_cont (T : ℝ) (n : ℕ) (hf : Continuous f) : Continuous (roll T n f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    simp only [roll]
    exact damp_parameter T (F:=fun t s => roll T n f (t+s))
      (ih.comp (continuous_fst.add continuous_snd))

lemma roll_map (T : ℝ) (n : ℕ) (L : V →L[ℝ] W) (hf : Continuous f) (t : ℝ) :
    L (roll T n f t) = roll T n (fun s => L (f s)) t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [roll]
    rw [damp_map (f:=fun s => roll T n f (t+s)) T L (by have := roll_cont T n hf; fun_prop)]
    simp_rw [ih]

omit [CompleteSpace V] in
lemma roll_sub (T : ℝ) (n : ℕ) (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    roll T n (fun s => f s - g s) t = roll T n f t - roll T n g t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [roll, ih]
    exact damp_sub T ((roll_cont T n hf).comp (continuous_const.add continuous_id'))
      ((roll_cont T n hg).comp (continuous_const.add continuous_id'))

omit [CompleteSpace V] in
lemma roll_add (T : ℝ) (n : ℕ) (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    roll T n (fun s => f s + g s) t = roll T n f t + roll T n g t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [roll, ih]
    exact damp_add T ((roll_cont T n hf).comp (continuous_const.add continuous_id'))
      ((roll_cont T n hg).comp (continuous_const.add continuous_id'))

@[simp] lemma roll_const (T : ℝ) (n : ℕ) (v : V) (t : ℝ) :
    roll T n (fun _ => v) t = v := by
  induction n generalizing t <;> simp_all [roll]

omit [CompleteSpace V] in
lemma roll_norm (ht : 0 ≤ T) (n : ℕ) (t : ℝ)
    (h : ∀ u ∈ Icc t (t+n*T), ‖f u‖ ≤ C) : ‖roll T n f t‖ ≤ C := by
  induction n generalizing t with
  | zero => exact h t ⟨le_rfl,by simp⟩
  | succ n ih =>
    rw [roll]
    refine damp_norm ht fun s hs => ih _ ?_
    intro u hu
    push_cast at h
    exact h u ⟨by linarith [hs.1,hu.1],by linarith [hs.2,hu.2]⟩

end CylinderZ
