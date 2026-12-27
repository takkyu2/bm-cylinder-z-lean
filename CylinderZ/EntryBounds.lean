module

public import CylinderZ.Entry
public import CylinderZ.Collar

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Sheet

variable {R : ℕ} {J ρ T C : ℝ} {x y : Site} {A : Sheet H 0 R J}
variable {ν : ℝ} {z w : Site} {X Y : Op H} {S D : Finset Site}

variable {M : ℝ}

lemma flow_charge (A : Sheet H 0 R J) (z x : Site) :
    A.flow z (A.n x) = -A.atom z x := by
  rw [flow,atom,bracket_smul,smul_bracket,neg_smul]

lemma stress_bound (A : Sheet H 0 R J) (z x y : Site) :
    |(A.K.ev (bracket (Complex.I • A.n x) (A.flow z (A.n y)))).re| ≤ 4*J^3 := by
  have hp := A.jpos
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ..).trans ?_)
  rw [A.K.unit,one_mul]
  apply (norm_Ω _ _).trans
  rw [bracket,A.flow_charge]
  refine (norm_sub_le ..).trans ((add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans ?_)
  rw [norm_smul,Complex.norm_I,one_mul,norm_neg]
  exact (add_le_add
    (mul_le_mul (A.nbound x) (A.atom_bound z y) (norm_nonneg _) hp.le)
    (mul_le_mul (A.atom_bound z y) (A.nbound x) (norm_nonneg _) (by positivity))).trans_eq
      (by ring)

lemma entry_bound (A : Sheet H 0 R J) (ν : ℝ) (z w x y : Site) :
    |A.entry ν z w x y| ≤ 4*J^3 + 2*J^2*(‖A.K.q (liftR (param ν))‖*(2*J^2)) := by
  have hp := A.jpos
  rw [entry,coupling]
  refine (abs_sub ..).trans (add_le_add ?_ ?_)
  · split_ifs
    · exact A.stress_bound w x y
    · rw [abs_zero]; positivity
  rw [Energy.mixed]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ..).trans ?_)
  have hn (v u : Site) : ‖A.flow v (A.n u) A.K.Ω‖ ≤ 2*J^2 := by
    apply (norm_Ω ..).trans
    rw [A.flow_charge,norm_neg]
    exact A.atom_bound ..
  exact mul_le_mul (hn ..) (((A.K.q _).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hn ..) (norm_nonneg _))) (norm_nonneg _) (by positivity)

lemma param_scale (K : Energy H) (hν : 0 < ν) (v w : H) :
    K.mixed v w (liftR (param ν)) =
      ν⁻¹^2 * K.mixed v w (liftR (ward ν⁻¹)) := by
  have he : liftR (param ν) = (fun E => ((ν⁻¹^2:ℝ):ℂ) * liftR (ward ν⁻¹) E) := by
    ext1 E
    rw [liftR,liftR,← Complex.ofReal_mul]
    congr 1
    unfold ward param
    field_simp
    ring
  rw [Energy.mixed,he,K.smul _ (tward (inv_pos.mpr hν)),smul_apply,inner_smul_right,
    Complex.re_ofReal_mul]
  rfl

lemma entry_tail (A : Sheet H 0 R J) (hν : 0 < ν) (hm : J ≤ M) (hc : 2*J^2 ≤ M)
    (hd : cutoff R R M ν⁻¹ ≤ distZ z w) (hx : x ∈ box z R) (hy : y ∈ box w R) :
    |A.entry ν z w x y| ≤ ν⁻¹^2 * tail R R M ν⁻¹ (distZ z w) := by
  have hne : z ≠ w := by
    rintro rfl
    simp only [distZ_self] at hd
    unfold cutoff at hd
    omega
  have hp := inv_pos.mpr hν
  rw [entry,coupling,ite_eq_right hne,zero_sub,abs_neg,A.flow_charge,A.flow_charge,
    neg_apply,neg_apply,param_scale _ hν,abs_mul,abs_of_nonneg (sq_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [Energy.mixed,map_neg,inner_neg_right,inner_neg_left,neg_neg]
  exact spatial_tail (A.atom_mem hx) (A.atom_self ..) ((A.atom_bound ..).trans hc)
    (A.atom_mem hy) (A.atom_self ..) ((A.atom_bound ..).trans hc) hm hp (fence_ward hp) hd

end Sheet

end CylinderZ
