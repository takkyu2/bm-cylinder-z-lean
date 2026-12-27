module

public import CylinderZ.Curvature

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

lemma finiteMoment_eq (D : Site → ℝ) (u : Direction) (n : ℕ) :
    finiteMoment D u n / (box 0 n).card =
    ∑' z, overlap n z * (-(dotZ u z)^2/2 * D z) := by
  simpa [finiteMoment,harmonic,quad] using
    harmonic_eq (fun z => -(dotZ u z)^2/2 * D z) u 0 n

lemma Rapid.moment_bulk {D : Site → ℝ} (h : Rapid D) (u : Direction) :
    Tendsto (fun n => finiteMoment D u n / (box 0 n).card) atTop (𝓝 (moment D u)) := by
  simp_rw [finiteMoment_eq]
  apply tendsto_tsum_of_dominated_convergence (h.moment_sum u).norm
  · intro z
    simpa using (overlap_one z).mul_const (-(dotZ u z)^2/2*D z)
  apply Eventually.of_forall
  intro n z
  rw [norm_mul,Real.norm_of_nonneg (overlap_mem ..).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (overlap_mem ..).2

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Sheet

variable {R : ℕ} {J ρ T C : ℝ} {x y : Site} {A : Sheet H 0 R J}
variable {ν : ℝ} {z w : Site} {X Y : Op H} {S D : Finset Site}

def masked (A : Sheet H 0 R J) (ν : ℝ) (u : Direction) (n : ℕ) :=
  (∑ z ∈ box 0 (n+R), ∑ w ∈ box 0 (n+R), A.blockMoment ν u (box 0 n) z w) /
    (box 0 (n+R)).card

lemma Uniform.mask_limit (hu : A.Uniform ρ) (hν : 0 < ν) (u : Direction) :
    Tendsto (A.masked ν u) atTop (𝓝 (A.F ρ ν u)) := by
  have h := (((hu.reg_ward (inv_pos.mpr hν)).rapid.moment_bulk u).mul (fraction R))
  rw [mul_one] at h
  apply h.congr'
  filter_upwards with n
  rw [masked,← A.source_curvature,density_curvature hu hν]
  have h1 := area_pos n
  field_simp

end Sheet

end CylinderZ
