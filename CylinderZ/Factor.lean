module

public import CylinderZ.Offset
public import CylinderZ.Rotation
public import CylinderZ.Phase

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


def turn := 2*Real.pi
lemma turn_pos : 0 < turn := mul_pos (by norm_num) Real.pi_pos

lemma rot_sum {ι : Type*} (f : ι → Op H) (s : Finset ι)
    (hp : ∀ i, rot (f i) turn = 1) (hc : ∀ i j, Commute (f i) (f j)) :
    rot (∑ i ∈ s, f i) turn = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rot]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,rot_add (commute_sum (fun j _ => hc i j)),hp,ih,one_mul]

def realMap (φ : Op H ≃⋆ₐ[ℂ] Op H) : Op H →L[ℝ] Op H :=
  (show Op H →L[ℂ] Op H from
    ⟨φ.toStarAlgHom.toAlgHom.toLinearMap, (StarAlgEquiv.isometry φ).continuous⟩).restrictScalars ℝ

lemma realMap_eq (φ : Op H ≃⋆ₐ[ℂ] Op H) (X : Op H) : realMap φ X = φ X := rfl

lemma equiv_scale (φ : Op H ≃⋆ₐ[ℂ] Op H) (X : Op H) (a : ℝ) :
    φ (a • X) = a • φ X := map_smul (realMap φ) a X

lemma equiv_rot (φ : Op H ≃⋆ₐ[ℂ] Op H) (X : Op H) (t : ℝ) :
    φ (rot X t) = rot (φ X) t := by
  let _ : NormedAlgebra ℚ (Op H) := .restrictScalars ℚ ℂ (Op H)
  rw [rot,NormedSpace.map_exp φ (StarAlgEquiv.isometry φ).continuous,
    equiv_scale,map_smul]
  rfl

namespace Sheet

variable {L R : ℕ} {J : ℝ} {A : Sheet H L R J} {b m : ℕ} {X B : Op H}

lemma col_integer (A : Sheet H L R J) (j : ℤ) : rot (A.col j) turn = 1 :=
  rot_sum _ _ (fun _ => A.integer _) (fun _ _ => A.separate ..)

lemma offset_integer (A : Sheet H L R J) (j : ℤ) (m : ℕ) : rot (A.offset j m) turn = 1 :=
  rot_sum _ _ (fun _ => A.col_integer _) (fun _ _ => A.col_comm ..)

lemma Wrap.into_right (P : A.Wrap) (hx : X ∈ A.band 0 b) (m : ℕ) :
    P.move m X ∈ A.band m b := by simpa using P.carries m 0 b X hx

lemma Wrap.factor (P : A.Wrap) (hL : 2*R < L) (hm : 2*b+2*R < m)
    (hx : X ∈ A.band 0 b) (hs : star X = X) :
    rot (A.offset b m + (X - P.move m X)) turn =
      rot X turn * star (P.move m (rot X turn)) := by
  have h1 := P.into_right hx m
  have h2 := band_far hx hs h1 (by omega)
  have h3 := (far_left m hx).sub_right (P.far_right hL (by omega) h1)
  have h4 : star (P.move m X) = P.move m X := by rw [← map_star,hs]
  rw [rot_add h3,A.offset_integer,one_mul,sub_eq_add_neg,rot_add h2.neg_right,
    rot_neg,equiv_rot,rot_star h4]

/-- The charge outside the left positive half can be shifted into a
full band on the right. It commutes with both ends. The positive half
itself need not commute with B. -/
lemma Wrap.factor_ends (P : A.Wrap) (hL : 2*R < L) (hm : 2*b+2*R < m)
    (hb : B ∈ A.band 0 b) (hs : star B = B) :
    rot (A.strip m + (B-P.move m B)) turn =
      let U := rot (A.strip b + B) turn
      U * star (P.move m U) := by
  rw [show A.strip m + (B-P.move m B) =
    A.offset b m + (A.strip b+B - P.move m (A.strip b+B)) by
      rw [← P.shift_cut,map_add]; abel]
  exact P.factor hL hm ((A.band 0 b).add_mem (A.strip_member b) hb)
    (by rw [star_add,A.strip_self,hs])

end Sheet

end CylinderZ
