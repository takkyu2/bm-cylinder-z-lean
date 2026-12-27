module

public import CylinderZ.Panel

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

namespace Sheet

variable {R r k : ℕ} {M t : ℝ}

def Slow (R : ℕ) (M t : ℝ) (r : ℕ) := (velocity R M + 1)*t ≤ r

def cutCost (R : ℕ) (M : ℝ) :=
  (4*(R:ℝ)+9)^2 * (2*M^2 * Real.exp (2*R))

def residue (R : ℕ) (M : ℝ) (r : ℕ) := cutCost R M * radial 3 1 r

lemma residue_nonneg (R : ℕ) (M : ℝ) (r : ℕ) : 0 ≤ residue R M r :=
  mul_nonneg (by unfold cutCost; positivity) (radial_pos ..).le

lemma Slow.error (h : Slow R M t r) (hm : 0 < M) (ht : 0 ≤ t) (hk : k ≤ 2*r) :
    err R k (4*r) M t ≤ residue R M r := by
  have ht' : t ≤ r+1 := by
    unfold Slow at h
    nlinarith [mul_nonneg (velocity_pos R hm).le ht]
  have hx : 2*(((4*r+R+R:ℕ):ℝ))+1 ≤ (4*(R:ℝ)+9)*(r+1) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) r,Nat.cast_nonneg (α:=ℝ) R]
  have he : velocity R M*t - (((4*r:ℕ):ℝ) - (k+2*R:ℕ)) ≤ 2*(R:ℝ)+ -1*(r:ℝ) := by
    have hh : (k:ℝ) ≤ 2*r := by exact_mod_cast hk
    unfold Slow at h
    push_cast
    linarith
  refine le_trans (b:=((4*(R:ℝ)+9)*(r+1))^2 *
    (2*M^2 * Real.exp (2*(R:ℝ)+ -1*(r:ℝ))) * (r+1)) ?_ ?_
  · unfold err
    gcongr
  · unfold residue cutCost radial
    rw [Real.exp_add]
    exact le_of_eq (by ring)

lemma residue_zero (R : ℕ) (M : ℝ) (k : ℕ) :
    Tendsto (fun r : ℕ => ((r:ℝ)+1)^k * residue R M r) atTop (𝓝 0) := by
  have h := ((radial_sum (by norm_num : (0:ℝ) < 1) (k+3)).tendsto_atTop_zero).const_mul (cutCost R M)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards with r
  unfold residue radial
  rw [pow_add]
  ring

def panelError (R : ℕ) (M : ℝ) (r : ℕ) := 25*((r:ℝ)+1)^2 * residue R M r
lemma panelError_zero (R : ℕ) (M : ℝ) :
    Tendsto (panelError R M) atTop (𝓝 0) := by
  unfold panelError
  simpa only [mul_zero,mul_assoc] using! (residue_zero R M 2).const_mul (25:ℝ)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {J ρ c : ℝ} {L : ℕ} (A : Sheet H L R J)

lemma panel_cut (hr : 0 < r) (hi : inside L (2*(4*r+R+R)))
    (ht : 0 ≤ c) (h : Slow R (J+|ρ|) (6*c) r) (x : Site) :
    ‖A.K.blur c 6 (A.panel ρ x r) - A.finiteTime x (4*r) c 6 (A.panel ρ x r)‖ ≤
      panelError R (J+|ρ|) r := by
  refine (A.panel_local (by omega) hi ht x ρ 6).trans ?_
  norm_num only [Nat.cast_ofNat]
  exact mul_le_mul ((volume_upper hr).trans (by gcongr; linarith))
    (h.error (add_pos_of_pos_of_nonneg A.jpos (abs_nonneg _)) (by positivity) le_rfl)
    (err_nonneg _ _ _ _ (by positivity)) (by positivity)

end Sheet

end CylinderZ
