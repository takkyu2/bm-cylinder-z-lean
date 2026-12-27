module

public import CylinderZ.Band

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


namespace Sheet
variable {L R : ℕ} {J : ℝ} {A : Sheet H L R J} {j k u y : ℤ}
variable {r : ℕ} {Y : Op H}

def bandTotal (A : Sheet H L R J) (j : ℤ) (r : ℕ) :=
  ∑ k ∈ cols j r, A.col k

lemma Wrap.term_total (P : A.Wrap) (hL : 2*R < L) (j u : ℤ) :
    Commute (A.h (j,u)) (A.bandTotal j R) := by
  have h : bracket (Complex.I • A.h (j,u)) (A.bandTotal j R) = 0 := by
    rw [bandTotal,sum_bracket]
    have he := comm_zero ((A.conserve (j,u)).smul_left Complex.I)
    rw [sum_bracket,box,Finset.sum_product] at he
    refine (Finset.sum_congr rfl fun k _ => ?_).trans he
    rw [col,sum_bracket]
    exact circle_trim (f:=fun y => A.atom (j,u) (k,y)) (by
      intro y; rw [atom,P.nper]; rfl) hL _ (fun _ hy hy' => P.atom_zero hL hy hy')
  rw [bracket,smul_mul_assoc,mul_smul_comm,← smul_sub,smul_eq_zero] at h
  exact sub_eq_zero.mp (h.resolve_left Complex.I_ne_zero)

lemma Wrap.band_neutral (P : A.Wrap) (hL : 2*R < L) (hy : Y ∈ A.band j r) :
    Commute (A.bandTotal j r) Y := by
  have hs : star (A.bandTotal j r) = A.bandTotal j r := by
    simp only [bandTotal,star_sum,A.col_self]
  apply patch_comm hs _ _ hy
  · intro x _
    exact (commute_sum fun _ _ => commute_sum fun _ _ => A.separate ..).symm
  rintro ⟨k,u⟩ hk
  have hsub : cols k R ⊆ cols j r := by
    intro i hi
    exact hk (show (i,u) ∈ box (k,u) R from Finset.mem_product.mpr
      ⟨hi,in_cols.mpr (by simp)⟩)
  symm
  rw [bandTotal,← Finset.sum_sdiff hsub]
  apply Commute.add_right _ (P.term_total hL k u)
  apply commute_sum
  intro i hi
  have hi' := (Finset.mem_sdiff.mp hi).2
  rw [in_cols] at hi'
  exact commute_sum fun _ _ => A.outside_x (by dsimp; omega)

end Sheet

end CylinderZ
