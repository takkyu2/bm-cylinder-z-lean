module

public import CylinderZ.Kubo
public import CylinderZ.Column
public import CylinderZ.Statement

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Sheet

variable {R : ℕ} {J ρ T C : ℝ} {x y : Site} {A : Sheet H 0 R J}
variable {ν : ℝ} {z w : Site} {X Y : Op H} {S D : Finset Site}

def coupling (A : Sheet H 0 R J) (ν : ℝ) (z w : Site) (X Y : Op H) :=
  (if z = w then (A.K.ev (bracket (Complex.I • X) (A.flow w Y))).re else 0) -
    A.K.mixed (A.flow z X A.K.Ω) (A.flow w Y A.K.Ω) (liftR (param ν))

def entry (A : Sheet H 0 R J) (ν : ℝ) (z w x y : Site) :=
  A.coupling ν z w (A.n x) (A.n y)

lemma coupling_total (A : Sheet H 0 R J) (ν : ℝ) (S : Finset Site) (P : Site → Op H) :
    ∑ z ∈ S, ∑ w ∈ S, A.coupling ν z w (P z) (P w) =
      (∑ z ∈ S, (A.K.ev (A.stress z (P z))).re) -
        A.K.form (liftR (param ν)) ((∑ z ∈ S, A.flow z (P z)) A.K.Ω) := by
  simp only [coupling,Finset.sum_sub_distrib,Energy.form,sum_apply,map_sum,sum_inner,
    Complex.re_sum,Energy.mixed,inner_sum,stress]
  congr 1
  exact Finset.sum_congr rfl fun z hz => by simp [hz]
  exact Finset.sum_comm

lemma coupling_source (A : Sheet H 0 R J) (ν : ℝ) (n : ℕ) (f : Site → ℝ) :
    ∑ z ∈ box 0 (n+R), ∑ w ∈ box 0 (n+R),
      A.coupling ν z w (A.source n f) (A.source n f) = A.kubo ν n f := by
  rw [A.coupling_total ν _ (fun _ => A.source n f)]
  simp only [kubo,current,contact,block,hamiltonian,bracket_sum,sum_bracket,
    stress,flow,Energy.ev,sum_apply,inner_sum,Complex.re_sum,Energy.form]
  rfl

lemma coupling_sum_left (A : Sheet H 0 R J) (ν : ℝ) (z w : Site) (S : Finset Site)
    (P : Site → Op H) (Y : Op H) :
    A.coupling ν z w (∑ x ∈ S, P x) Y = ∑ x ∈ S, A.coupling ν z w (P x) Y := by
  by_cases h : z = w <;>
    simp only [coupling,flow,h,ite_true,ite_false,Energy.ev,Energy.mixed,
      Finset.smul_sum,sum_bracket,bracket_sum,sum_apply,sum_inner,inner_sum,
      Complex.re_sum, Finset.sum_sub_distrib,Finset.sum_const_zero]

lemma coupling_sum_right (A : Sheet H 0 R J) (ν : ℝ) (z w : Site) (S : Finset Site)
    (X : Op H) (P : Site → Op H) :
    A.coupling ν z w X (∑ y ∈ S, P y) = ∑ y ∈ S, A.coupling ν z w X (P y) := by
  by_cases h : z = w <;>
    simp only [coupling,flow,h,ite_true,ite_false,Energy.ev,Energy.mixed,
      Finset.smul_sum,sum_bracket,sum_apply,map_sum,inner_sum,Complex.re_sum,
      Finset.sum_sub_distrib,Finset.sum_const_zero]

lemma coupling_scale (A : Sheet H 0 R J) (ν : ℝ) (z w : Site) (X Y : Op H) (a b : ℝ) :
    A.coupling ν z w (a • X) (b • Y) = (a*b)*A.coupling ν z w X Y := by
  have hc (c : ℂ) (a : ℝ) (Z : Op H) : c • (a • Z) = (a:ℂ) • c • Z := by
    rw [← Complex.coe_smul,smul_comm]
  have hf (z : Site) (a : ℝ) (X : Op H) : A.flow z (a • X) = (a:ℂ) • A.flow z X := by
    rw [flow,hc,bracket_smul]; rfl
  rw [coupling,coupling,hf,hf,hc,smul_bracket,bracket_smul]
  simp only [Energy.ev,Energy.mixed,smul_apply,map_smul,inner_smul_right,
    inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul]
  split_ifs <;> ring

lemma coupling_expand (A : Sheet H 0 R J) (ν : ℝ) (z w : Site) (S D : Finset Site)
    (f g : Site → ℝ) :
    A.coupling ν z w (∑ x ∈ S, f x • A.n x) (∑ y ∈ D, g y • A.n y) =
      ∑ x ∈ S, ∑ y ∈ D, (f x*g y)*A.entry ν z w x y := by
  simp only [A.coupling_sum_left,A.coupling_sum_right,A.coupling_scale,entry]

end Sheet

end CylinderZ
