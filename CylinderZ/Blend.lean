module

public import CylinderZ.Factor
public import CylinderZ.Panel

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


namespace Sheet
variable {L R : ℕ} {J : ℝ} {A : Sheet H L R J} {j k u y : ℤ}
variable {b m r : ℕ}

def correction (A : Sheet H L R J) (j : ℤ) :=
  if 0 ≤ j then -A.strip j.toNat else A.offset j j.natAbs

lemma Wrap.offset_boundary (P : A.Wrap) (j : ℤ) (m : ℕ) :
    A.offset j m = A.strip m + (A.correction j - P.move m (A.correction j)) := by
  unfold correction
  split_ifs with h
  · have hh := P.shift_cut m j.toNat
    rw [Int.toNat_of_nonneg h] at hh
    rw [← hh,map_neg]
    abel
  · have he := A.offset_split j m j.natAbs
    rw [show j+(j.natAbs:ℤ) = 0 by omega,A.offset_zero,add_comm j.natAbs m,
      A.offset_split j j.natAbs m] at he
    rw [P.move_offset]
    apply sub_eq_zero.mp
    calc
      _ = A.offset j m + A.offset (j+m) j.natAbs - (A.offset j j.natAbs + A.strip m) := by abel
      _ = 0 := sub_eq_zero.mpr he

lemma correction_mem (A : Sheet H L R J) (hj : j.natAbs ≤ b) :
    A.correction j ∈ A.band 0 b := by
  unfold correction
  split_ifs with h
  · apply (A.band 0 b).neg_mem
    apply (A.band 0 b).sum_mem
    intro i hi
    rw [in_intervalZ] at hi
    exact A.band_col (in_cols.mpr (by omega))
  · apply (A.band 0 b).sum_mem
    intro i hi
    rw [in_intervalZ] at hi
    exact A.band_col (in_cols.mpr (by omega))

lemma correction_self (A : Sheet H L R J) (j : ℤ) : star (A.correction j) = A.correction j := by
  unfold correction
  split <;> simp only [star_neg,A.strip_self,offset,star_sum,A.col_self]

def edge (A : Sheet H L R J) (r : ℕ) :=
  (volumeW r)⁻¹ • ∑ z ∈ tile r, weight r z • A.correction z.1

lemma edge_mem (A : Sheet H L R J) (hr : 2*r ≤ b) : A.edge r ∈ A.band 0 b := by
  apply scalar_mem
  apply (A.band 0 b).sum_mem
  intro z hz
  have h := (Finset.mem_product.mp hz).1
  simp only [Prod.fst_zero,in_cols,sub_zero] at h
  exact scalar_mem _ (A.correction_mem (h.trans hr)) _

lemma edge_self (A : Sheet H L R J) (r : ℕ) : star (A.edge r) = A.edge r := by
  simp only [edge,star_sum,star_smul,star_trivial,A.correction_self]

def basePoint (ρ : ℝ) (L m : ℕ) := ρ*L*m

def charge (A : Sheet H L R J) (ρ : ℝ) (m : ℕ) :=
  A.strip m - basePoint ρ L m • (1 : Op H)

def blend (A : Sheet H L R J) (ρ : ℝ) (r m : ℕ) :=
  (volumeW r)⁻¹ • ∑ j ∈ intervalZ m, ∑ y ∈ Finset.range L, A.panel ρ (j,y) r

lemma Wrap.cycle (P : A.Wrap) (ρ : ℝ) (z : Site) (j : ℤ) :
    ∑ y ∈ Finset.range L, A.density ρ ((j,(y:ℤ))+z) =
      A.col (j+z.1) - (ρ*L) • (1 : Op H) := by
  simp only [density,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_range]
  have he := circle_shift (f:=fun i => A.n (j+z.1,i)) (P.nper _) z.2
  have hs (y : ℕ) : (j,(y:ℤ))+z = (j+z.1,z.2+y) := by ext <;> simp [add_comm]
  simp_rw [hs]
  rw [he,← Complex.coe_smul,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,
    Complex.ofReal_mul,Complex.ofReal_natCast,mul_comm (L:ℂ)]
  rfl

lemma Wrap.segment (P : A.Wrap) (ρ : ℝ) (z : Site) (m : ℕ) :
    ∑ j ∈ intervalZ m, ∑ y ∈ Finset.range L, A.density ρ ((j,(y:ℤ))+z) =
      A.charge ρ m + (A.correction z.1 - P.move m (A.correction z.1)) := by
  simp_rw [P.cycle ρ z]
  rw [Finset.sum_sub_distrib,Finset.sum_const,intervalZ_card,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    mul_comm (m:ℝ),← offset,P.offset_boundary,charge,basePoint]
  abel

lemma Wrap.blend_eq (P : A.Wrap) (ρ : ℝ) (hr : 0 < r) (m : ℕ) :
    A.blend ρ r m = A.charge ρ m + (A.edge r - P.move m (A.edge r)) := by
  have he (j : ℤ) : (∑ y ∈ Finset.range L, A.panel ρ (j,y) r) =
      ∑ z ∈ tile r, weight r z • ∑ y ∈ Finset.range L, A.density ρ ((j,(y:ℤ))+z) := by
    simp only [panel, Finset.smul_sum]
    rw [Finset.sum_comm]
  simp_rw [blend,he]
  rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum,P.segment,smul_add,smul_sub]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_smul,← volumeW,
    smul_add,inv_smul_smul₀ (volume_pos hr).ne',smul_sub,edge,equiv_scale,map_sum]
  simp_rw [equiv_scale]

end Sheet

end CylinderZ
