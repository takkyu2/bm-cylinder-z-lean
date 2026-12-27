module

public import CylinderZ.Neutral

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

lemma segment_shift {V : Type*} [AddCommMonoid V] (f : ℤ → V) (j : ℤ) (m : ℕ) :
    ∑ k ∈ Finset.Ioc j (j+(m:ℤ)), f k = ∑ i ∈ intervalZ m, f (i+j) := by
  symm
  refine Finset.sum_bij (fun i _ => i+j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    rw [in_intervalZ] at hi
    rw [Finset.mem_Ioc]; omega
  · exact fun _ _ _ _ => add_right_cancel
  · intro i hi
    rw [Finset.mem_Ioc] at hi
    exact ⟨i-j,in_intervalZ.mpr (by omega),sub_add_cancel ..⟩

lemma segment_add {V : Type*} [AddCommMonoid V] (f : ℤ → V) (j : ℤ) (m b : ℕ) :
    ∑ i ∈ intervalZ (b+m), f (i+j) =
    ∑ i ∈ intervalZ b, f (i+j) + ∑ i ∈ intervalZ m, f (i+(j+b)) := by
  rw [← segment_shift,← segment_shift,← segment_shift,Nat.cast_add,← add_assoc]
  have hd : Disjoint (Finset.Ioc j (j+b)) (Finset.Ioc (j+b) (j+b+m)) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    rw [Finset.mem_Ioc] at hi hi'
    omega
  rw [← Finset.sum_union hd]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext i
  rw [Finset.mem_union,Finset.mem_Ioc,Finset.mem_Ioc,Finset.mem_Ioc]
  omega

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


namespace Sheet
variable {L R : ℕ} {J : ℝ} {A : Sheet H L R J} {j k u y : ℤ}
variable {m b : ℕ} {X Y : Op H}

def offset (A : Sheet H L R J) (j : ℤ) (m : ℕ) := ∑ i ∈ intervalZ m, A.col (i+j)
lemma offset_zero (A : Sheet H L R J) (m : ℕ) : A.offset 0 m = A.strip m := by
  simp [offset,strip]

lemma Wrap.move_strip (P : A.Wrap) (m b : ℕ) :
    P.move m (A.strip b) = A.offset m b := by
  simp only [strip,map_sum,P.charges,offset]

lemma Wrap.move_offset (P : A.Wrap) (m : ℕ) (j : ℤ) (b : ℕ) :
    P.move m (A.offset j b) = A.offset (j+m) b := by
  simp only [offset,map_sum,P.charges,add_assoc]

lemma offset_split (A : Sheet H L R J) (j : ℤ) (m b : ℕ) :
    A.offset j (b+m) = A.offset j b + A.offset (j+b) m :=
  segment_add A.col _ _ _

lemma strip_split (A : Sheet H L R J) (m b : ℕ) :
    A.strip (b+m) = A.strip b + A.offset b m := by
  simpa [A.offset_zero] using A.offset_split 0 m b

lemma Wrap.shift_cut (P : A.Wrap) (m b : ℕ) :
    A.strip m - A.strip b + P.move m (A.strip b) = A.offset b m := by
  have hh := A.strip_split b m
  rw [add_comm,A.strip_split m b] at hh
  rw [P.move_strip]
  apply sub_eq_zero.mp
  calc
    _ = A.strip m + A.offset m b - (A.strip b + A.offset b m) := by abel
    _ = 0 := sub_eq_zero.mpr hh.symm

lemma strip_member (A : Sheet H L R J) (b : ℕ) : A.strip b ∈ A.band 0 b := by
  apply (A.band 0 b).sum_mem
  intro j hj
  rw [in_intervalZ] at hj
  exact A.band_col (in_cols.mpr (by omega))

lemma strip_self (A : Sheet H L R J) (b : ℕ) : star (A.strip b) = A.strip b := by
  simp only [strip, star_sum,A.col_self]

lemma far_left (m : ℕ) (hx : X ∈ A.band 0 b) :
    Commute (A.offset b m) X := by
  symm
  apply commute_sum
  intro i hi
  rw [in_intervalZ] at hi
  exact (band_outside_col hx (by rw [in_cols]; omega)).symm

lemma Wrap.far_right (P : A.Wrap) (hL : 2*R < L) (hm : 2*b < m) (hx : X ∈ A.band m b) :
    Commute (A.offset b m) X := by
  have hsub : cols m b ⊆ Finset.Ioc (b:ℤ) (b+m) := by
    intro i hi
    rw [in_cols] at hi
    rw [Finset.mem_Ioc]; omega
  rw [offset,← segment_shift,← Finset.sum_sdiff hsub]
  apply Commute.add_left _ (P.band_neutral hL hx)
  symm
  apply commute_sum
  intro i hi
  exact (band_outside_col hx (Finset.mem_sdiff.mp hi).2).symm

end Sheet

end CylinderZ
