module

public import CylinderZ.Entry

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

lemma centered_weight (u : Direction) (z w x y : Site) :
    -(dotZ u (y-x))^2/2 =
    dotZ u (x-z)*dotZ u (y-w) + (dotZ u x*dotZ u w - dotZ u x^2/2) +
    (dotZ u z*dotZ u y - dotZ u z*dotZ u w - dotZ u y^2/2) := by
  simp only [dotZ_sub]
  ring

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Sheet

variable {R : ℕ} {J ρ T C : ℝ} {x y : Site} {A : Sheet H 0 R J}
variable {ν : ℝ} {z w : Site} {X Y : Op H} {S D : Finset Site}

lemma neutral_fst (A : Sheet H 0 R J) (ν : ℝ) (z w : Site) (f : Site → ℝ) :
    ∑ x ∈ box z R, ∑ y ∈ box w R, f x * A.entry ν z w x y = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [← Finset.mul_sum,A.neutral_right,mul_zero]

lemma neutral_snd (A : Sheet H 0 R J) (ν : ℝ) (z w : Site) (f : Site → ℝ) :
    ∑ x ∈ box z R, ∑ y ∈ box w R, f y * A.entry ν z w x y = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [← Finset.mul_sum,A.neutral_left,mul_zero]

def drive (A : Sheet H 0 R J) (ν : ℝ) (u : Direction) (z w : Site) :=
  A.coupling ν z w (A.dipole u z) (A.dipole u w)

lemma center_block (A : Sheet H 0 R J) (ν : ℝ) (u : Direction)
    (hz : box z R ⊆ D) (hw : box w R ⊆ D) :
    A.blockMoment ν u D z w = A.drive ν u z w := by
  rw [A.moment_trim,Finset.inter_eq_left.mpr hz,Finset.inter_eq_left.mpr hw,
    drive,dipole,dipole,A.coupling_expand]
  simp only [centered_weight u z w,add_mul,Finset.sum_add_distrib]
  rw [A.neutral_fst ν z w (fun x => dotZ u x*dotZ u w - dotZ u x^2/2),
    A.neutral_snd ν z w (fun y => dotZ u z*dotZ u y - dotZ u z*dotZ u w - dotZ u y^2/2),
    add_zero,add_zero]

lemma peierls_sum (A : Sheet H 0 R J) (ν : ℝ) (u : Direction) (n : ℕ) :
    A.peierls ν u n =
      (∑ z ∈ box 0 n, ∑ w ∈ box 0 n, A.drive ν u z w) / (box 0 n).card := by
  unfold drive
  rw [A.coupling_total ν _ (A.dipole u)]
  rfl

end Sheet

end CylinderZ
