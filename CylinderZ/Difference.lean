module

public import CylinderZ.Geometry

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

/- Real integer shifts, without a Fourier regularity assumption. -/

def diff (f : ℤ → ℝ) (j : ℤ) := f (j+1) - f j
def dd (f : ℤ → ℝ) (j : ℤ) := f (j+1) - 2*f j + f (j-1)

variable {f : ℤ → ℝ} {C : ℝ} {n : ℕ}

lemma central (f : ℤ → ℝ) (i : ℤ) : diff (diff f) i = dd f (i+1) := by
  simp only [diff,dd,add_sub_cancel_right]
  ring

lemma slope_diff (he : ∀ j, f (-j) = f j)
    (h : ∀ i : ℕ, i ≤ n → |dd f i| ≤ C) : |diff f n| ≤ (n+1/2:ℝ)*C := by
  induction n with
  | zero =>
    have hh := h 0 le_rfl
    norm_num [dd] at hh
    have he1 := he 1
    rw [diff]
    norm_num
    rw [abs_le] at hh ⊢
    constructor <;> linarith
  | succ n ih =>
    have hh := ih (fun j hj => h j (by omega))
    have hl := h (n+1) le_rfl
    rw [Nat.cast_add,Nat.cast_one,← central,diff] at hl
    rw [Nat.cast_succ,Nat.cast_succ]
    rw [abs_le] at hl hh ⊢
    constructor <;> linarith

lemma quad_diff_nat (he : ∀ j, f (-j) = f j)
    (h : ∀ i : ℕ, i < n → |dd f i| ≤ C) : |f n - f 0| ≤ C*n^2/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := ih (fun j hj => h j (by omega))
    have hl := slope_diff (n:=n) he (C:=C) (fun i hi => h i (by omega))
    rw [diff] at hl
    rw [Nat.cast_succ,Nat.cast_succ]
    rw [abs_le] at hl hh ⊢
    constructor <;> linarith

lemma nat_abs_cast (i : ℤ) : (i.natAbs:ℝ) = |(i:ℝ)| := by
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

lemma quad_diff (he : ∀ j, f (-j) = f j) (z : ℤ)
    (h : ∀ i : ℕ, i < z.natAbs → |dd f i| ≤ C) : |f z - f 0| ≤ C*(z:ℝ)^2/2 := by
  have hh := quad_diff_nat he h
  have eq : f z.natAbs = f z := by
    rw [Int.natCast_natAbs]
    rcases le_total 0 z with hz|hz
    · rw [abs_of_nonneg hz]
    · rw [abs_of_nonpos hz,he]
  rwa [eq,nat_abs_cast,sq_abs] at hh

lemma fourth_diff (he : ∀ j, f (-j) = f j) (a : ℝ) (hc : 0 ≤ C)
    (h : ∀ z : ℤ, |dd f z + a| ≤ C*(z:ℝ)^2/2) (z : ℤ) :
    |f z - f 0 + a*(z:ℝ)^2/2| ≤ C*(z:ℝ)^4/4 := by
  let g := fun i : ℤ => f i + a*(i:ℝ)^2/2
  have hg : ∀ j, g (-j) = g j := by simp [g,he]
  have hs : ∀ i : ℤ, dd g i = dd f i + a := by
    intro i
    unfold dd g
    push_cast
    ring
  have hh := quad_diff hg z (C:=C*(z:ℝ)^2/2) (by
    intro i hi
    rw [hs]
    refine (h i).trans ?_
    rw [Int.cast_natCast]
    have hx : (i:ℝ) ≤ |(z:ℝ)| := by rw [← nat_abs_cast]; exact_mod_cast hi.le
    nth_rw 1 [← sq_abs (z:ℝ)]
    gcongr)
  unfold g at hh
  simp only [Int.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    mul_zero,zero_div,add_zero] at hh
  rw [show f z - f 0 + a*(z:ℝ)^2/2 = f z + a*(z:ℝ)^2/2 - f 0 by ring]
  exact hh.trans_eq (by ring)

end CylinderZ
