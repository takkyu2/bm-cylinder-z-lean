module

public import CylinderZ.Dominate
public import CylinderZ.Flat
public import CylinderZ.Perimeter

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Sheet

variable {R : ℕ} {J ρ T C : ℝ} {x y : Site} {A : Sheet H 0 R J}
variable {ν : ℝ} {z w : Site} {X Y : Op H} {S D : Finset Site}

lemma drive_error (A : Sheet H 0 R J) (hν : 0 < ν) (u : Direction) :
    Tendsto (fun n => A.peierls ν u (n+R+R) - A.masked ν u (n+R)) atTop (𝓝 0) := by
  obtain ⟨g,hg,h⟩ := A.error_majorant hν u
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (rim_zero (R+R) g)
    (fun _ => norm_nonneg _)
  intro n
  dsimp only
  rw [A.peierls_sum,masked,← sub_div,Real.norm_eq_abs,abs_div,abs_of_pos (area_pos _),
    ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib,Nat.add_assoc]
  refine div_le_div_of_nonneg_right (rim_sum hg (box_mono 0 (Nat.le_add_right ..))
    (h (box 0 (n+R))) ?_) (area_pos _).le
  intro z hz w hw
  exact sub_eq_zero.mpr (A.center_block ν u (nested hz) (nested hw)).symm

/-- Zero momentum from the actual, uniformly driven local terms.
No translation assumption on the separate currents is used. -/
theorem Uniform.uniformField (hu : A.Uniform ρ) : A.UniformField ρ := by
  intro ν hν u
  apply (tendsto_add_atTop_iff_nat (R+R)).mp
  have h := (A.drive_error hν u).add
    ((tendsto_add_atTop_iff_nat R).mpr (hu.mask_limit hν u))
  simpa only [sub_add_cancel,zero_add,Nat.add_assoc] using h

end Sheet

end CylinderZ
