module

public import CylinderZ.BandTime

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [CompleteSpace V']
  {f g : ℝ → V} {s t c : ℝ}

def accum (f : ℝ → V) (s : ℝ) := ∫ u in (0:ℝ)..s, f u

lemma accum_map (L : V →L[ℝ] V') (hf : Continuous f) (s : ℝ) :
    L (accum f s) = accum (fun u => L (f u)) s :=
  (L.intervalIntegral_comp_comm (hf.intervalIntegrable 0 s)).symm

lemma accum_cont (hf : Continuous f) : Continuous (accum f) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  exact (intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable 0 s) hf.stronglyMeasurable.stronglyMeasurableAtFilter
    hf.continuousAt).continuousAt

omit [CompleteSpace V] in
lemma accum_bound (hf : Continuous f) (hg : Continuous g)
    (hs : s ∈ Icc 0 t) (hc : 0 ≤ c) (h : ∀ u ∈ Icc 0 t, ‖f u-g u‖ ≤ c) :
    ‖accum f s-accum g s‖ ≤ c*t := by
  rw [accum,accum,← intervalIntegral.integral_sub
    (hf.intervalIntegrable ..) (hg.intervalIntegrable ..)]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=s) (f:=fun u => f u - g u) (C:=c) (by
      rw [uIoc_of_le hs.1]
      exact fun u hu => h u ⟨hu.1.le,hu.2.trans hs.2⟩)
  rw [sub_zero,abs_of_nonneg hs.1] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hs.2 hc)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


lemma accum_mem {S : StarSubalgebra ℂ (Op H)} [FiniteDimensional ℂ S]
    {f : ℝ → Op H} (hf : Continuous f) (h : ∀ t, f t ∈ S) (s : ℝ) : accum f s ∈ S := by
  let g (s : ℝ) : S := ⟨f s,h s⟩
  have hg : Continuous g := hf.subtype_mk _
  have he : ↑(accum g s) = accum f s := accum_map (liftLin S.subtype) hg s
  rw [← he]
  exact Subtype.property _

lemma accum_self {f : ℝ → Op H} (hf : Continuous f) (h : ∀ t, star (f t) = f t) (s : ℝ) :
    star (accum f s) = accum f s := by
  have he : star (accum f s) = accum (fun t => star (f t)) s :=
    accum_map (starL ℝ : Op H ≃L[ℝ] Op H).toContinuousLinearMap hf s
  simpa only [h] using he

lemma roll_self {f : ℝ → Op H} (hf : Continuous f) (h : ∀ t, star (f t) = f t)
    (T : ℝ) (n : ℕ) (s : ℝ) : star (roll T n f s) = roll T n f s := by
  have he : star (roll T n f s) = roll T n (fun t => star (f t)) s :=
    roll_map T n (starL ℝ : Op H ≃L[ℝ] Op H).toContinuousLinearMap hf s
  simpa only [h] using he

namespace Sheet
variable {L R : ℕ} {J : ℝ} {A : Sheet H L R J}

def Wrap.delta (P : A.Wrap) (m : ℕ) : Op H →L[ℝ] Op H :=
  ContinuousLinearMap.id ℝ _ - realMap (P.move m)

lemma Wrap.delta_eq (P : A.Wrap) (m : ℕ) (X : Op H) :
    P.delta m X = X - P.move m X := rfl

lemma Wrap.delta_bound (P : A.Wrap) (m : ℕ) (X : Op H) :
    ‖P.delta m X‖ ≤ 2*‖X‖ :=
  (norm_sub_le X (P.move m X)).trans_eq (by rw [StarAlgEquiv.norm_map,two_mul])

lemma Wrap.delta_time (P : A.Wrap) (m : ℕ) (X : Op H) (s : ℝ) :
    A.K.τ s (P.delta m X) = P.delta m (A.K.τ s X) := by
  rw [P.delta_eq,← A.K.shift_eq,map_sub,A.K.shift_eq,A.K.shift_eq,← P.time,P.delta_eq]

end Sheet

end CylinderZ
