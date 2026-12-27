module

public import CylinderZ.Rows

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

def quad (D : Site → ℝ) (S : Finset Site) (f : Site → ℝ) :=
  ∑ x ∈ S, ∑ y ∈ S, (f x * f y) * D (y-x)

def auto (S : Finset Site) (f : Site → ℝ) (z : Site) :=
  ∑ x ∈ S, if x+z ∈ S then f x * f (x+z) else 0

lemma sum_shift (S : Finset Site) (x : Site) (f : Site → ℝ) :
    (∑' z, if x+z ∈ S then f (x+z) else 0) = ∑ y ∈ S, f y := by
  have h := (Equiv.addLeft x).tsum_eq (fun y => if y ∈ S then f y else 0)
  rw [tsum_eq_sum (s:=S) (f:=fun y => if y ∈ S then f y else 0)
    (fun _ hy => ite_eq_right hy)] at h
  simp only [Equiv.coe_addLeft] at h
  exact h.trans (Finset.sum_congr rfl fun _ hy => ite_eq_left hy)

lemma shifted_summable (S : Finset Site) (x : Site) (f : Site → ℝ) :
    Summable (fun z => if x+z ∈ S then f z else 0) := by
  apply summable_of_ne_finset_zero (s:=S.image (fun y => y-x))
  intro z hz
  exact ite_eq_right fun h => hz (Finset.mem_image.mpr ⟨x+z,h,by abel⟩)

lemma quad_eq (D : Site → ℝ) (S : Finset Site) (f : Site → ℝ) :
    quad D S f = ∑' z, auto S f z * D z := by
  simp_rw [auto,Finset.sum_mul,ite_mul,zero_mul]
  rw [Summable.tsum_finsetSum (fun x _ => shifted_summable S x
    (fun z => f x * f (x+z) * D z))]
  apply Finset.sum_congr rfl
  intro x _
  simpa using (sum_shift S x (fun y => f x * f y * D (y-x))).symm

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Sheet

variable {R : ℕ} {J ρ T C : ℝ} {x y : Site} {A : Sheet H 0 R J}

def vector (A : Sheet H 0 R J) (ρ : ℝ) (S : Finset Site) (w : Site → ℝ) :=
  ∑ x ∈ S, w x • A.v ρ x

lemma vector_pair (A : Sheet H 0 R J) (ρ : ℝ) (S : Finset Site) (w f) :
    A.K.form (liftR f) (A.vector ρ S w) =
    ∑ x ∈ S, ∑ y ∈ S, (w x * w y) * A.corr ρ f x y := by
  rw [vector,Energy.form,map_sum,sum_inner,Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [inner_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [corr,← Complex.coe_smul,← Complex.coe_smul,map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,Complex.re_ofReal_mul,Complex.re_ofReal_mul,mul_assoc]

lemma Stationary.quad {f : ℝ → ℝ} (hf : A.Stationary ρ f) (S : Finset Site) (w) :
    A.K.form (liftR f) (A.vector ρ S w) = quad (A.corr ρ f 0) S w := by
  rw [A.vector_pair,CylinderZ.quad]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hf x y]

end Sheet

end CylinderZ
