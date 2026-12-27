module

public import CylinderZ.Column

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

def intervalZ (m : ℕ) := Finset.Ioc (0:ℤ) m

@[simp] lemma intervalZ_card (m : ℕ) : (intervalZ m).card = m := by
  rw [intervalZ,Int.card_Ioc]; omega

lemma in_intervalZ {m : ℕ} {j : ℤ} : j ∈ intervalZ m ↔ 0 < j ∧ j ≤ m := Finset.mem_Ioc

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


namespace Sheet
variable {L R : ℕ} {J : ℝ} {A : Sheet H L R J} {j k u y : ℤ}

def strip (A : Sheet H L R J) (m : ℕ) := ∑ j ∈ intervalZ m, A.col j

def cutPart (A : Sheet H L R J) (a j : ℤ) :=
  ∑ k ∈ cols j R, if a < k then A.flux j k else 0

def cut (A : Sheet H L R J) (a : ℤ) := ∑ j ∈ cols a R, A.cutPart a j

lemma Wrap.cut_cov (P : A.Wrap) (m : ℕ) :
    P.move m (A.cut 0) = A.cut m := by
  have hs := cols_shift (V:=Op H) 0 m R
  simp only [zero_add] at hs
  rw [cut,cut,map_sum,hs]
  apply Finset.sum_congr rfl
  intro j _
  rw [cutPart,cutPart,map_sum,cols_shift]
  apply Finset.sum_congr rfl
  intro k _
  simp [apply_ite (P.move m),P.move_flux]

lemma Wrap.cut_zero (P : A.Wrap) (hL : 2*R < L) {a j : ℤ} (hj : j ∉ cols a R) :
    A.cutPart a j = 0 := by
  rw [in_cols] at hj
  rcases le_total j a with h|h
  · apply Finset.sum_eq_zero
    intro k hk
    rw [in_cols] at hk
    exact ite_eq_right (by omega)
  rw [cutPart,Finset.sum_ite_of_true (fun k hk => by rw [in_cols] at hk; omega)]
  exact P.no_source hL j

lemma cut_dif (A : Sheet H L R J) (j : ℤ) (m : ℕ) :
    A.cutPart 0 j - A.cutPart m j = ∑ k ∈ intervalZ m, A.flux j k := by
  rw [cutPart,cutPart,← Finset.sum_sub_distrib]
  calc
    _ = ∑ k ∈ cols j R, if k ∈ intervalZ m then A.flux j k else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [in_intervalZ]
      split_ifs <;> first | omega | simp
    _ = _ := by
      rw [Finset.sum_ite_mem,Finset.inter_comm]
      refine Finset.sum_subset Finset.inter_subset_left ?_
      intro k hk h
      have hh : k ∉ cols j R := fun h' => h (Finset.mem_inter.mpr ⟨hk,h'⟩)
      exact A.flux_far (by rw [in_cols] at hh; omega)

lemma Wrap.cut_sum (P : A.Wrap) (hL : 2*R < L) (m : ℕ) :
    ∑ k ∈ intervalZ m, ∑ j ∈ cols k R, A.flux j k = A.cut 0 - P.move m (A.cut 0) := by
  let S := cols 0 (m+R)
  have hcut (a : ℤ) (ha : 0 ≤ a) (hb : a ≤ m) :
      A.cut a = ∑ j ∈ S, A.cutPart a j := by
    refine Finset.sum_subset ?_ fun _ _ hj => P.cut_zero hL hj
    intro j hj
    unfold S
    rw [in_cols] at hj ⊢
    omega
  rw [P.cut_cov,hcut 0 le_rfl (by omega),hcut m (by omega) le_rfl,
    ← Finset.sum_sub_distrib]
  simp_rw [A.cut_dif]
  rw [Finset.sum_comm (s:=S)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [in_intervalZ] at hk
  refine Finset.sum_subset ?_ ?_
  · intro j hj
    unfold S
    rw [in_cols] at hj ⊢
    omega
  · intro j _ hj
    exact A.flux_far (by rw [in_cols] at hj; omega)

lemma Wrap.strip_start (P : A.Wrap) (hL : 2*R < L) (m : ℕ) :
    HasDerivAt (fun t => A.K.τ t (A.strip m)) (A.cut 0 - P.move m (A.cut 0)) 0 := by
  have he (t : ℝ) : A.K.τ t (A.strip m) =
      ∑ k ∈ intervalZ m, A.K.τ t (A.col k) := by
    rw [← A.K.shift_eq,strip,map_sum]
    rfl
  simp_rw [he,← P.cut_sum hL]
  exact HasDerivAt.fun_sum (fun k _ => P.deriv_col hL k)

end Sheet

end CylinderZ
