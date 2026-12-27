module

public import CylinderZ.LongWave

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {f g h : ℝ → ℝ} {a b : ℝ}

lemma Energy.form_compare (K : Energy H)
    (hf : Test (liftR f)) (hg : Test (liftR g)) (hh : Test (liftR h))
    (he : ∀ E, 0 ≤ E → f E ≤ a*g E + b*h E) (v : H) :
    K.form (liftR f) v ≤ a*K.form (liftR g) v + b*K.form (liftR h) v := by
  have ht := ((ctest (a:ℂ)).mul hg).add ((ctest (b:ℂ)).mul hh)
  have hp := K.positive (ht.sub hf) (by
    intro E hE
    simp only [liftR,← Complex.ofReal_mul,← Complex.ofReal_add,← Complex.ofReal_sub,
      Complex.ofReal_re,Complex.ofReal_im]
    exact ⟨sub_nonneg.mpr (he _ hE),trivial⟩) v
  change 0 ≤ K.form _ v at hp
  rw [K.form_sub ht hf,K.form_add ((ctest _).mul hg) ((ctest _).mul hh),
    K.form_scale _ hg,K.form_scale _ hh] at hp
  exact sub_nonneg.mp hp

namespace Sheet

variable {R : ℕ} {J ρ T : ℝ} {A : Sheet H 0 R J}

/-- Derived properties needed to pass a comparison of energy multipliers
through the area and wavelength limits. -/
structure Regular (A : Sheet H 0 R J) (ρ : ℝ) (f : ℝ → ℝ) : Prop where
  test : Test (liftR f)
  stationary : A.Stationary ρ f
  rapid : Rapid (A.corr ρ f 0)
  zero : ∑' z, A.corr ρ f 0 z = 0

lemma Uniform.reg_ward (hu : A.Uniform ρ) (ht : 0 < T) : A.Regular ρ (CylinderZ.ward T) :=
  ⟨tward ht,hu.ward ht,A.corr_rapid ρ ht (fence_ward ht),row_zero hu ht (fence_ward ht)⟩

lemma Uniform.reg_lamp (hu : A.Uniform ρ) (ht : 0 < T) : A.Regular ρ (CylinderZ.lamp T) :=
  ⟨tlamp ht,hu.lamp ht,A.corr_rapid ρ ht (fence_lamp ht),row_zero hu ht (fence_lamp ht)⟩

def slope (A : Sheet H 0 R J) (ρ : ℝ) (f : ℝ → ℝ) := moment (A.corr ρ f 0)

lemma Regular.order (hf : A.Regular ρ f) (hg : A.Regular ρ g) (hh : A.Regular ρ h)
    (he : ∀ E, 0 ≤ E → f E ≤ a*g E + b*h E) (u : Direction) :
    A.slope ρ f u ≤ a*A.slope ρ g u + b*A.slope ρ h u := by
  have hq (S : Finset Site) (w : Site → ℝ) :
      quad (A.corr ρ f 0) S w ≤ a * quad (A.corr ρ g 0) S w + b * quad (A.corr ρ h 0) S w := by
    rw [← hf.stationary.quad,← hg.stationary.quad,← hh.stationary.quad]
    exact A.K.form_compare hf.test hg.test hh.test he _
  refine le_of_tendsto_of_tendsto (hf.rapid.origin hf.zero u)
    (((hg.rapid.origin hg.zero u).const_mul a).add ((hh.rapid.origin hh.zero u).const_mul b))
    (Eventually.of_forall fun p => ?_)
  simp only [← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine le_of_tendsto_of_tendsto (hf.rapid.bulk u p)
    (((hg.rapid.bulk u p).const_mul a).add ((hh.rapid.bulk u p).const_mul b))
    (Eventually.of_forall fun n => ?_)
  simp only [harmonic,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (area_pos _).le
  rw [mul_add,mul_add,add_add_add_comm]
  exact add_le_add (hq ..) (hq ..)

lemma Regular.scale (hf : A.Regular ρ f) (hg : A.Regular ρ g)
    (he : ∀ E, 0 ≤ E → f E ≤ a*g E) (u : Direction) :
    A.slope ρ f u ≤ a*A.slope ρ g u := by
  simpa using hf.order (b:=0) (a:=a) hg hg (by simpa) u

lemma Regular.mono (hf : A.Regular ρ f) (hg : A.Regular ρ g)
    (he : ∀ E, 0 ≤ E → f E ≤ g E) (u : Direction) :
    A.slope ρ f u ≤ A.slope ρ g u := by
  simpa using hf.scale (a:=1) hg (by simpa) u

lemma Regular.nonneg (hf : A.Regular ρ f)
    (he : ∀ E, 0 ≤ E → 0 ≤ f E) (u : Direction) :
    0 ≤ A.slope ρ f u := by
  have h := hf.scale (a:=2) hf (by intro E hE; linarith [he E hE]) u
  linarith

end Sheet

end CylinderZ
