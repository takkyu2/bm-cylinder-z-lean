module

public import CylinderZ.Ends

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


lemma twist_norm (ρ : ℝ) (L : ℕ) : ‖twist ρ L‖ = 1 := by
  unfold twist
  exact (by simpa using Complex.norm_exp_I_mul_ofReal (2*Real.pi*ρ*L))

lemma rot_point (ρ : ℝ) (L m : ℕ) :
    rot (Sheet.basePoint ρ L m • (1 : Op H)) turn = twist ρ L ^ m • (1 : Op H) := by
  let _ : NormedAlgebra ℚ (Op H) := .restrictScalars ℚ ℂ (Op H)
  let z := (m:ℂ) * (Complex.I * (2*Real.pi*ρ*L))
  have he : turn • (Complex.I • (Sheet.basePoint ρ L m • (1 : Op H))) =
      algebraMap ℂ (Op H) z := by
    rw [Algebra.algebraMap_eq_smul_one,← Complex.coe_smul,← Complex.coe_smul,
      smul_smul,smul_smul]
    unfold z Sheet.basePoint turn
    push_cast
    congr 1
    ring
  rw [rot,he,← NormedSpace.map_exp _ (continuous_algebraMap ℂ (Op H)),
    ← Complex.exp_eq_exp_ℂ,Algebra.algebraMap_eq_smul_one,twist,← Complex.exp_nat_mul]

lemma phase_action {X : Op H} (hx : star X = X) (ρ : ℝ) (L m : ℕ) (v : H) :
    ‖rot (X + Sheet.basePoint ρ L m • (1 : Op H)) turn v - twist ρ L ^ m • v‖ ≤
      ‖X v‖*turn := by
  rw [rot_add ((Commute.one_right X).smul_right _),rot_point,
    mul_smul_comm,mul_one,smul_apply,← smul_sub,norm_smul,norm_pow,
    twist_norm,one_pow,one_mul]
  exact rot_vanish hx turn_pos.le _

namespace Sheet
variable {L R : ℕ} {J ρ T : ℝ} {A : Sheet H L R J} {b m r : ℕ} {B : Op H}

lemma charge_self (A : Sheet H L R J) (ρ : ℝ) (m : ℕ) :
    star (A.charge ρ m) = A.charge ρ m := by
  rw [charge,star_sub,A.strip_self,star_smul,star_trivial,star_one]

lemma Wrap.delta_self (P : A.Wrap) (m : ℕ) (hb : star B = B) :
    star (P.delta m B) = P.delta m B := by rw [P.delta_eq,star_sub,← map_star,hb]

lemma Wrap.twist_action (P : A.Wrap) (hL : 2*R < L) (hm : 2*b+2*R < m)
    (hb : B ∈ A.band 0 b) (hs : star B = B) (ρ : ℝ) :
    let U := rot (A.strip b + B) turn
    ‖star (P.move m U) A.K.Ω - twist ρ L ^ m • (star U A.K.Ω)‖ ≤
      ‖(A.charge ρ m + P.delta m B) A.K.Ω‖*turn := by
  let U := rot (A.strip b+B) turn
  have hu : U ∈ unitary (Op H) :=
    rot_mem (by rw [star_add,A.strip_self,hs]) _
  have hx : star (A.charge ρ m + P.delta m B) = A.charge ρ m + P.delta m B := by
    rw [star_add,A.charge_self,P.delta_self m hs]
  have h := phase_action hx ρ L m A.K.Ω
  have he : A.charge ρ m + P.delta m B + basePoint ρ L m • (1 : Op H) =
      A.strip m + (B - P.move m B) := by rw [charge,P.delta_eq]; abel
  rw [he,P.factor_ends hL hm hb hs] at h
  change ‖(U * star (P.move m U)) A.K.Ω - twist ρ L ^ m • A.K.Ω‖ ≤ _ at h
  change ‖star (P.move m U) A.K.Ω - twist ρ L ^ m • (star U A.K.Ω)‖ ≤ _
  rw [← unit_vec hu (star (P.move m U) A.K.Ω - twist ρ L ^ m • (star U A.K.Ω)),map_sub,map_smul,← mul_apply_eq_comp,
    ← mul_apply_eq_comp,hu.2,one_apply_eq_self]
  exact h

end Sheet

end CylinderZ
