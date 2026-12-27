module

public import CylinderZ.Entry

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

def curvature (u : Direction) (B : (Site → ℝ) → ℝ) :=
  B (dotZ u) - (B (fun x => dotZ u x ^ 2 + 1) - B (fun x => dotZ u x ^ 2 - 1))/4

lemma curvature_sum {ι : Type*} (u : Direction) (s : Finset ι) (B : ι → (Site → ℝ) → ℝ) :
    curvature u (fun f => ∑ z ∈ s, B z f) = ∑ z ∈ s, curvature u (B z) := by
  simp only [curvature,← Finset.sum_sub_distrib,Finset.sum_div]

lemma curvature_pair (u : Direction) (D : Finset Site) (b : Site → Site → ℝ) :
    curvature u (fun f => ∑ x ∈ D, ∑ y ∈ D, f x*f y*b x y) =
      ∑ x ∈ D, ∑ y ∈ D, -(dotZ u (y-x))^2/2 * b x y := by
  simp only [curvature,← Finset.sum_sub_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [dotZ_sub]
  ring

def finiteMoment (D : Site → ℝ) (u : Direction) (n : ℕ) :=
  ∑ x ∈ box 0 n, ∑ y ∈ box 0 n, -(dotZ u (y-x))^2/2 * D (y-x)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Sheet

variable {R : ℕ} {J ρ T C : ℝ} {x y : Site} {A : Sheet H 0 R J}
variable {ν : ℝ} {z w : Site} {X Y : Op H} {S D : Finset Site}

lemma source_curvature (A : Sheet H 0 R J) (ν : ℝ) (u : Direction) (n : ℕ) :
    curvature u (A.kubo ν n) =
    ∑ z ∈ box 0 (n+R), ∑ w ∈ box 0 (n+R), A.blockMoment ν u (box 0 n) z w := by
  have e : A.kubo ν n = fun f => ∑ z ∈ box 0 (n+R), ∑ w ∈ box 0 (n+R),
      A.coupling ν z w (A.source n f) (A.source n f) :=
    funext fun f => (A.coupling_source ν n f).symm
  rw [e]
  simp only [curvature_sum]
  simp only [source,A.coupling_expand,curvature_pair,blockMoment]

lemma density_curvature (hu : A.Uniform ρ) (hν : 0 < ν) (u : Direction) (n : ℕ) :
    curvature u (A.kubo ν n) = finiteMoment (A.corr ρ (ward ν⁻¹) 0) u n := by
  have hf := hu.reg_ward (inv_pos.mpr hν)
  have e : A.kubo ν n = quad (A.corr ρ (ward ν⁻¹) 0) (box 0 n) :=
    funext fun f => (A.kubo_form ρ hν n f).trans (hf.stationary.quad _ _)
  rw [e]
  exact curvature_pair u (box 0 n) (fun x y => A.corr ρ (ward ν⁻¹) 0 (y-x))

end Sheet

end CylinderZ
