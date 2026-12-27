module

public import CylinderZ.Match

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {V : Type*} [AddCommMonoid V]

def circle (L : ℕ) (f : ℤ → V) := ∑ y ∈ Finset.range L, f y

lemma circle_shift {L : ℕ} {f : ℤ → V} [IsCancelAdd V]
    (hp : ∀ y : ℤ, f (y+L) = f y) (a : ℤ) :
    ∑ y ∈ Finset.range L, f (a+y) = circle L f := by
  let S := fun a : ℤ => ∑ y ∈ Finset.range L, f (a+y)
  have he (b : ℤ) : S (b+1) = S b := by
    have hh : (∑ y ∈ Finset.range (L+1), f (b+y)) = S b + f b := by
      rw [Finset.sum_range_succ,hp]
    rw [Finset.sum_range_succ'] at hh
    simp only [Nat.cast_zero,add_zero] at hh
    apply add_right_cancel (b:=f b)
    rw [← hh]
    exact congrArg (· + f b) (Finset.sum_congr rfl fun i _ => by
      push_cast
      rw [show b+1+i = b+((i:ℤ)+1) by omega])
  change S a = _
  induction a using Int.induction_on with
  | zero => simp [S,circle]
  | succ k ih => rw [he,ih]
  | pred k ih =>
    have h := he (-(k:ℤ)-1)
    rw [sub_add_cancel] at h
    rw [← h,ih]

lemma circle_interval {L : ℕ} {f : ℤ → V} [IsCancelAdd V]
    (hp : ∀ y : ℤ, f (y+L) = f y) (a : ℤ) :
    circle L f = ∑ y ∈ Finset.Ico a (a+L), f y := by
  rw [← circle_shift hp a]
  refine Finset.sum_bij (fun i _ => a + i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Ico]; omega
  · intro i hi j hj he
    omega
  · intro y hy
    rw [Finset.mem_Ico] at hy
    exact ⟨(y-a).toNat,Finset.mem_range.mpr (by omega),by omega⟩

lemma circle_trim {L R : ℕ} {f : ℤ → V} [IsCancelAdd V]
    (hp : ∀ y : ℤ, f (y+L) = f y) (hL : 2*R < L) (a : ℤ)
    (hz : ∀ y, R < (y-a).natAbs → 2*(y-a).natAbs ≤ L → f y = 0) :
    circle L f = ∑ y ∈ cols a R, f y := by
  rw [circle_interval hp (a-(L/2:ℕ))]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro i hi
    rw [in_cols] at hi
    rw [Finset.mem_Ico]; omega
  · intro i hi hi'
    rw [Finset.mem_Ico] at hi
    rw [in_cols] at hi'
    exact hz i (by omega) (by omega)

lemma cols_shift (a b : ℤ) (r : ℕ) (f : ℤ → V) :
    ∑ i ∈ cols (a+b) r, f i = ∑ j ∈ cols a r, f (j+b) := by
  symm
  refine Finset.sum_bij (fun i _ => i+b) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    simpa using (show (i+b-(a+b)).natAbs ≤ r by
      rw [add_sub_add_right_eq_sub]; exact in_cols.mp hi)
  · exact fun _ _ _ _ => add_right_cancel
  · intro i hi
    exact ⟨i-b,in_cols.mpr (by have := in_cols.mp hi; omega),sub_add_cancel ..⟩

end CylinderZ
