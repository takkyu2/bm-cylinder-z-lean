module

public import CylinderZ.BoxCharge

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

lemma radial_limit {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Tendsto (fun r : ℕ => ((box 0 r).card:ℝ) * radial k b r) atTop (𝓝 0) := by
  have hh := ((radial_sum hb (k+2)).tendsto_atTop_zero).const_mul 4
  rw [mul_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
  · exact fun _ => mul_nonneg (by positivity) (radial_pos ..).le
  intro r
  simp only [box_card_real]
  calc
    _ ≤ (2*((r:ℝ)+1))^2 * radial k b r := by gcongr <;> first | linarith | exact (radial_pos ..).le
    _ = _ := by unfold radial; rw [pow_add]; ring

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Sheet

variable {R : ℕ} {J ρ T C : ℝ} {x y : Site} {A : Sheet H 0 R J}
variable {f : ℝ → ℝ}

lemma tail_limit (R k : ℕ) {M : ℝ} (hm : 0 < M) (ht : 0 < T) :
    Tendsto (fun r : ℕ => ((box 0 r).card:ℝ) * tail R k M T r) atTop (𝓝 0) := by
  have h := (((radial_limit (by norm_num : (0:ℝ)<1/4) 3).const_mul (M * cost R k M)).add
    ((radial_limit (rate_pos R hm ht) 0).const_mul (Real.exp 1*(M*M)))).const_mul (10/T)
  simp only [mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards with x
  unfold tail
  ring

lemma corr_symm (A : Sheet H 0 R J) (ρ : ℝ) (hf : Test (liftR f)) (x y : Site) :
    A.corr ρ f x y = A.corr ρ f y x := by
  have h := A.K.selfAdj hf (fun E _ => by simp [liftR])
  rw [corr,corr,← Complex.conj_re ⟪A.v ρ y,_⟫_ℂ,inner_conj_symm]
  rw [← h,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint,h]

lemma corr_rapid (A : Sheet H 0 R J) (ρ : ℝ) (ht : 0 < T) (hf : Fenced T f) :
    Rapid (A.corr ρ f 0) := by
  let M := J+|ρ|
  have hm : J ≤ M := le_add_of_nonneg_right (abs_nonneg _)
  have hp := A.jpos.trans_le hm
  let s := box 0 (cutoff R 0 M T)
  let g := fun x => if x ∈ s then |A.corr ρ f 0 x| else 0
  have hg : Rapid g := Rapid.compact s (fun x hx => ite_eq_right hx)
  refine (hg.add (tail_rapid R 0 hp ht)).dom ?_
  intro x
  by_cases hx : x ∈ s
  · rw [show g x = _ from ite_eq_left hx]
    exact le_add_of_nonneg_right (tail_pos _ _ hp ht _).le
  rw [show g x = 0 from ite_eq_right hx,zero_add]
  have hd : cutoff R 0 M T ≤ distZ 0 x := by
    rw [distZ_comm]
    exact (lt_of_not_ge fun h => hx (in_box.mpr h)).le
  have ha := spatial_tail (A.density_mem ρ (self_box 0 0)) (A.density_self ..)
    (A.density_bound _ _) (A.density_mem ρ (self_box x 0)) (A.density_self ..)
    (A.density_bound _ _) hm ht hf hd
  rw [distZ_comm] at ha
  exact ha

lemma row_estimate (hu : A.Uniform ρ) (ht : 0 < T) (hf : Fenced T f)
    {r : ℕ} (hr : cutoff R 0 (J+|ρ|) T ≤ r) :
    |∑ x ∈ box 0 r, A.corr ρ f 0 x| ≤ (box 0 r).card * tail R 0 (J+|ρ|) T r := by
  let M := J+|ρ|
  have hm : J ≤ M := le_add_of_nonneg_right (abs_nonneg _)
  have hp := A.jpos.trans_le hm
  have he : (∑ x ∈ box 0 r, A.corr ρ f 0 x) =
      A.K.mixed (A.total ρ r A.K.Ω) (A.v ρ 0) (liftR f) := by
    simp_rw [A.corr_symm ρ hf.1 0]
    rw [Energy.mixed,A.total_v,sum_inner,Complex.re_sum]
    rfl
  rw [he,← A.K.signal_I _ _ hf.1]
  apply signal_tail hf hp ht hr ((A.site_orbit ρ 0).as_signal _) (by positivity)
  · rw [← mul_assoc]
    exact mul_le_mul ((norm_Ω _ _).trans (A.total_bound ..))
      ((norm_Ω A.K _).trans (A.density_bound ..)) (norm_nonneg _) (by positivity)
  intro t hh
  exact im_total hu (by unfold cutoff at hr; omega) t
    ((mul_le_mul_of_nonneg_left hh (width_pos R hp).le).trans (steps_time R hp ht _))

/-- The row is exactly neutral after removing the charge box.
No interchange of the energy and spatial limits is needed. -/
lemma row_zero (hu : A.Uniform ρ) (ht : 0 < T) (hf : Fenced T f) :
    ∑' x, A.corr ρ f 0 x = 0 := by
  have h := (((A.corr_rapid ρ ht hf).summable.hasSum).comp tendsto_box).abs
  have hh := tail_limit R 0 (add_pos_of_pos_of_nonneg A.jpos (abs_nonneg ρ)) ht
  apply abs_nonpos_iff.mp
  exact le_of_tendsto_of_tendsto h hh
    ((eventually_ge_atTop (cutoff R 0 (J+|ρ|) T)).mono fun _ hr => row_estimate hu ht hf hr)

end Sheet

end CylinderZ
