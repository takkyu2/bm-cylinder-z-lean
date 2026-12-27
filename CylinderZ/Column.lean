module

public import CylinderZ.Circle

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


lemma sum_bracket {ι : Type*} (X : Op H) (S : Finset ι) (Y : ι → Op H) :
    bracket X (∑ i ∈ S, Y i) = ∑ i ∈ S, bracket X (Y i) := by
  simp [bracket,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]

lemma comm_zero {X Y : Op H} (h : Commute X Y) : bracket X Y = 0 :=
  sub_eq_zero.mpr h.eq

namespace Sheet
variable {L R : ℕ} {J : ℝ} {A : Sheet H L R J} {j k u y : ℤ}

def atom (A : Sheet H L R J) (x y : Site) := bracket (Complex.I • A.h x) (A.n y)
def flux (A : Sheet H L R J) (j k : ℤ) := bracket (Complex.I • A.slab j) (A.col k)

lemma outside_x (A : Sheet H L R J) {x y : Site}
    (h : R < (x.1-y.1).natAbs) : Commute (A.h x) (A.n y) :=
  A.outside x y (h.trans_le (le_max_left ..)) (Or.inr h)

lemma atom_far (A : Sheet H L R J) {x y : Site}
    (h : R < (x.1-y.1).natAbs) : A.atom x y = 0 :=
  comm_zero ((A.outside_x h).smul_left _)

lemma Wrap.atom_zero (P : A.Wrap) (hL : 2*R < L)
    (hu : R < (y-u).natAbs) (hh : 2*(y-u).natAbs ≤ L) :
    A.atom (j,u) (k,y) = 0 := by
  by_cases hx : R < (j-k).natAbs
  · exact A.atom_far hx
  have hd : R < distZ (j,u) (k,y) := by unfold distZ; dsimp; omega
  have hl : 2*distZ (j,u) (k,y) ≤ L := by unfold distZ; dsimp; omega
  apply comm_zero
  apply Commute.smul_left
  rcases hl.eq_or_lt with h|h
  · exact P.antipode _ _ hd h
  exact A.outside _ _ hd (.inl (.inr h))

lemma flux_far (A : Sheet H L R J) (h : R < (j-k).natAbs) :
    A.flux j k = 0 := by
  apply comm_zero
  apply Commute.smul_left
  exact commute_sum fun y _ =>
    (commute_sum (fun _ _ => (A.outside_x h).symm)).symm

lemma Wrap.column_flux (P : A.Wrap) (hL : 2*R < L) (j k : ℤ) :
    A.flux j k = ∑ u ∈ Finset.range L, ∑ y ∈ cols u R, A.atom (j,u) (k,y) := by
  rw [flux,slab,Finset.smul_sum,bracket_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [col,sum_bracket]
  exact circle_trim (f:=fun y => A.atom (j,u) (k,y)) (by
    intro y; rw [atom,P.nper]; rfl) hL _ (fun _ hy hy' => P.atom_zero hL hy hy')

lemma Wrap.row_flux (P : A.Wrap) (hL : 2*R < L) (j k : ℤ) :
    A.flux j k = ∑ y ∈ Finset.range L, ∑ u ∈ cols y R, A.atom (j,u) (k,y) := by
  rw [flux,col,sum_bracket]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [slab,Finset.smul_sum,bracket_sum]
  exact circle_trim (f:=fun u => A.atom (j,u) (k,y)) (by
    intro u; rw [atom,P.hper]; rfl) hL _ (fun u hu hu' => P.atom_zero hL (by omega) (by omega))

lemma Wrap.no_source (P : A.Wrap) (hL : 2*R < L) (j : ℤ) :
    ∑ k ∈ cols j R, A.flux j k = 0 := by
  simp_rw [P.column_flux hL]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro u _
  have he := comm_zero ((A.conserve (j,u)).smul_left Complex.I)
  rw [sum_bracket,box,Finset.sum_product] at he
  exact he

lemma Wrap.deriv_col (P : A.Wrap) (hL : 2*R < L) (k : ℤ) :
    HasDerivAt (fun t => A.K.τ t (A.col k)) (∑ j ∈ cols k R, A.flux j k) 0 := by
  have he (t : ℝ) : A.K.τ t (A.col k) =
      ∑ y ∈ Finset.range L, A.K.τ t (A.n (k,y)) := by
    rw [← A.K.shift_eq,col,map_sum]
    rfl
  simp_rw [he,P.row_flux hL]
  rw [Finset.sum_comm]
  apply HasDerivAt.fun_sum
  intro y _
  have h := A.generate (k,y) 0 (Or.inr (by simpa)) _ (A.charge_mem (self_box (k,y) 0))
  rw [zero_add,hamiltonian,Finset.smul_sum,bracket_sum,box,Finset.sum_product] at h
  exact h

lemma Wrap.move_flux (P : A.Wrap) (m : ℕ) (j k : ℤ) :
    P.move m (A.flux j k) = A.flux (j+m) (k+m) := by
  rw [flux,bracket,map_sub,map_mul,map_mul,map_smul,P.charges,P.terms]
  rfl

end Sheet

end CylinderZ
