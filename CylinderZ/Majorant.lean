module

public import CylinderZ.EntryBounds

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

lemma radius_sub (w z : Site) : radius (w-z) = distZ z w := by
  rw [distZ_comm z]
  simp [radius,distZ]

lemma weight_near {z w x y : Site} {R : ℕ} (u : Direction) (hx : x ∈ box z R)
    (hy : y ∈ box w R) : |-(dotZ u (y-x))^2/2| ≤
      mag u * (2*(R:ℝ)+1)^2 * size (w-z)^2 := by
  have hd : distZ x y ≤ 2*R + distZ z w := by
    have := distZ_tri x z w
    have := distZ_tri x w y
    have hy' := in_box.mp hy
    rw [distZ_comm] at hy'
    have := in_box.mp hx
    omega
  have hi : size (y-x) ≤ (2*(R:ℝ)+1) * size (w-z) := by
    simp only [size,radius_sub]
    have hd' : (distZ x y:ℝ) ≤ 2*R + distZ z w := by exact_mod_cast hd
    nlinarith [Nat.cast_nonneg (α:=ℝ) (R*distZ z w),mul_nonneg
      (Nat.cast_nonneg (α:=ℝ) R) (Nat.cast_nonneg (α:=ℝ) (distZ z w))]
  rw [abs_div,abs_neg,abs_of_nonneg (sq_nonneg _),abs_of_pos (by norm_num : (0:ℝ) < 2),
    mul_assoc,← mul_pow]
  exact (div_le_self (sq_nonneg _) (by norm_num)).trans ((dot_sq u _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (size_pos _).le hi 2) (sq_nonneg _)))

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Sheet

variable {R : ℕ} {J ρ T C : ℝ} {x y : Site} {A : Sheet H 0 R J}
variable {ν : ℝ} {z w : Site} {X Y : Op H} {S D : Finset Site}

lemma entry_majorant (A : Sheet H 0 R J) (hν : 0 < ν) :
    ∃ g : Site → ℝ, Rapid g ∧ ∀ z w x y, x ∈ box z R → y ∈ box w R →
      |A.entry ν z w x y| ≤ |g (w-z)| := by
  let M := J + 2*J^2
  let C := 4*J^3 + 2*J^2*(‖A.K.q (liftR (param ν))‖*(2*J^2))
  have hJ := A.jpos
  have hm : J ≤ M := le_add_of_nonneg_right (by positivity)
  have hp := hJ.trans_le hm
  have ht := inv_pos.mpr hν
  let s := box 0 (cutoff R R M ν⁻¹)
  let f := fun v => if v ∈ s then C else 0
  have hf : Rapid f := Rapid.compact s (fun v h => ite_eq_right h)
  refine ⟨_,hf.add ((tail_rapid R R hp ht).scale (ν⁻¹^2)),?_⟩
  intro z w x y hx hy
  refine le_trans ?_ (le_abs_self _)
  rw [radius_sub]
  by_cases h : w-z ∈ s
  · rw [show f (w-z) = C from ite_eq_left h]
    exact (A.entry_bound ..).trans (le_add_of_nonneg_right
      (mul_nonneg (sq_nonneg _) (tail_pos _ _ hp ht _).le))
  rw [show f (w-z) = 0 from ite_eq_right h,zero_add]
  have hd : cutoff R R M ν⁻¹ ≤ distZ z w := by
    rw [← radius_sub]
    exact (lt_of_not_ge fun e => h (in_box.mpr e)).le
  exact A.entry_tail hν hm (le_add_of_nonneg_left hJ.le) hd hx hy

end Sheet

end CylinderZ
