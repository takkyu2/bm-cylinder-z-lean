module

public import CylinderZ.Mass

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Sheet

variable {R : ℕ} {J ρ T C : ℝ} {x y : Site} {A : Sheet H 0 R J}

def coneWidth (R : ℕ) (M : ℝ) := 2*(3*(R:ℝ)+1)+12*width R M

lemma coneWidth_pos (R : ℕ) {M : ℝ} (hm : 0 < M) : 0 < coneWidth R M := by
  have := width_pos R hm
  unfold coneWidth
  positivity

def coneTail (R : ℕ) (M : ℝ) (x : Site) :=
  (10 * (M * cost R 0 M)) * radial 3 (1/4) (radius x)

lemma coneTail_rapid (R : ℕ) (M : ℝ) : Rapid (coneTail R M) :=
  (Rapid.rad (by norm_num : (0:ℝ)<1/4) 3).scale _

lemma lamp_far (A : Sheet H 0 R J) (ρ : ℝ) (ht : 1 ≤ T)
    (hx : x ∉ box 0 ⌈coneWidth R (J+|ρ|)*T⌉₊) :
    |A.corr ρ (lamp T) 0 x| ≤ T⁻¹*coneTail R (J+|ρ|) x := by
  let M := J+|ρ|
  have hm : J ≤ M := le_add_of_nonneg_right (abs_nonneg _)
  have hp := A.jpos.trans_le hm
  have hw := width_pos R hp
  have ht' : 0 < T := by linarith
  rw [in_box,distZ_comm,not_le] at hx
  have hd : coneWidth R M * T ≤ distZ 0 x :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hx.le)
  unfold coneWidth at hd
  have hd' : 2*(0+3*R+1) ≤ distZ 0 x := by
    have h : 2*(0+3*(R:ℝ)+1) ≤ distZ 0 x := by
      nlinarith [mul_nonneg hw.le ht'.le, mul_le_mul_of_nonneg_left ht
        (Nat.cast_nonneg (α:=ℝ) R)]
    exact_mod_cast h
  have hs := A.signalAt_ok ρ 0 x
  rw [← A.signal_corr _ _ _ (tlamp ht'), le_inv_mul_iff₀ ht']
  unfold coneTail radius
  rw [distZ_comm, mul_assoc 10]
  apply hs.lamp_bound ht'
  intro t hh
  apply short_im (A.density_mem ρ (self_box 0 0)) (A.density_self ..)
    (A.density_bound _ _) (A.density_mem ρ (self_box x 0)) (A.density_self ..)
    (A.density_bound _ _) hm hd'
  nlinarith [mul_le_mul_of_nonneg_left hh hw.le,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) R) ht'.le]

lemma Low.moments (hl : A.Low ρ C) (hc : 0 ≤ C) (k : ℕ) (hk : 2 ≤ k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : ℝ, 1 ≤ T →
      massZ k (A.corr ρ (lamp T) 0) ≤ B*T^k/T^3 := by
  let M := J+|ρ|
  let w := coneWidth R M
  have hp : 0 < M := add_pos_of_pos_of_nonneg A.jpos (abs_nonneg _)
  have hw : 0 < w := coneWidth_pos R hp
  let m := massZ k (coneTail R M)
  have hm : 0 ≤ m := tsum_nonneg (fun x => mul_nonneg
    (pow_nonneg (size_pos x).le _) (abs_nonneg _))
  let B := 4*(w+2)^(k+2)*(10*localC C^2)
  refine ⟨B+m,by unfold B; positivity,?_⟩
  intro T ht
  have ht' : 0 < T := zero_lt_one.trans_le ht
  have hceil : (⌈w*T⌉₊:ℝ)+1 ≤ (w+2)*T := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ w*T)]
  have hs := split_mass k (A.corr_rapid ρ ht' (fence_lamp ht')) (coneTail_rapid R M)
    (by positivity : 0 ≤ 10*localC C^2/T^5) (inv_pos.mpr ht').le (hl.lamp_near hc ht' 0) (fun _ => A.lamp_far ρ ht)
  rw [add_mul,add_div]
  refine hs.trans (add_le_add ?_ ?_)
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hceil (k+2)) (by norm_num : (0:ℝ) ≤ 4))
      (by positivity : 0 ≤ 10*localC C^2/T^5)).trans_eq ?_
    unfold B
    rw [mul_pow,pow_add T]
    field_simp
  · rw [le_div_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hk) hm
    exact le_trans (le_of_eq (by change T⁻¹ * m * T^3 = m*T^2; field_simp)) h

end Sheet

end CylinderZ
