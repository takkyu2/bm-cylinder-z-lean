module

public import CylinderZ.Mass

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

lemma radius_add (x z : Site) : radius (x+z) ≤ radius x + radius z := by
  unfold radius distZ
  simp only [Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero]
  omega

def commonBox (n : ℕ) (z : Site) := (box 0 n).filter (fun x => x+z ∈ box 0 n)

def overlap (n : ℕ) (z : Site) := ((commonBox n z).card:ℝ)/(box 0 n).card

lemma area_pos (n : ℕ) : 0 < ((box 0 n).card:ℝ) := by
  rw [box_card_real]
  positivity

lemma overlap_mem (n : ℕ) (z : Site) : overlap n z ∈ Icc (0:ℝ) 1 := by
  refine ⟨by unfold overlap; positivity,?_⟩
  rw [overlap,div_le_iff₀ (area_pos n),one_mul]
  exact_mod_cast Finset.card_le_card (show commonBox n z ⊆ box 0 n from Finset.filter_subset ..)

lemma overlap_ge (n : ℕ) (z : Site) :
    ((box 0 n).card:ℝ)/(box 0 (n+radius z)).card ≤ overlap (n+radius z) z := by
  have hh : box 0 n ⊆ commonBox (n+radius z) z := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨box_mono 0 (Nat.le_add_right ..) hx,
      in_box.mpr ((radius_add ..).trans (Nat.add_le_add_right (in_box.mp hx) _))⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hh) (by positivity)

lemma fraction (d : ℕ) : Tendsto (fun n : ℕ =>
    ((box 0 n).card:ℝ)/(box 0 (n+d)).card) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 2*((n:ℝ)+d)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (Tendsto.const_mul_atTop (by norm_num)
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
  have h' := ((tendsto_const_nhds (x:=(1:ℝ))).sub
    (h.inv_tendsto_atTop.const_mul (2*(d:ℝ)))).pow 2
  simp only [mul_zero,sub_zero,one_pow] at h'
  apply h'.congr'
  filter_upwards with n
  simp only [Pi.inv_apply,box_card_real,Nat.cast_add]
  field_simp
  ring

lemma overlap_one (z : Site) : Tendsto (fun n => overlap n z) atTop (𝓝 1) := by
  apply (tendsto_add_atTop_iff_nat (radius z)).mp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (fraction _) tendsto_const_nhds
    (fun n => overlap_ge n z) (fun n => (overlap_mem _ _).2)

lemma dotZ_sub (u : Direction) (x y : Site) :
    dotZ u (x-y) = dotZ u x - dotZ u y := by
  simp only [dotZ,Prod.fst_sub,Prod.snd_sub,Int.cast_sub]
  ring

lemma dotZ_add (u : Direction) (x y : Site) :
    dotZ u (x+y) = dotZ u x + dotZ u y := by
  simp only [dotZ,Prod.fst_add,Prod.snd_add,Int.cast_add]
  ring

lemma dotZ_le (u : Direction) (x : Site) :
    |dotZ u x| ≤ (|u.1|+|u.2|)*size x := by
  have h1 : |(x.1:ℝ)| ≤ (radius x:ℝ) := by
    unfold radius distZ
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero,← Int.cast_abs]
    rw [← Int.natCast_natAbs, Int.cast_natCast]
    exact Nat.cast_le.mpr (by omega)
  have h2 : |(x.2:ℝ)| ≤ (radius x:ℝ) := by
    unfold radius distZ
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero,← Int.cast_abs]
    rw [← Int.natCast_natAbs, Int.cast_natCast]
    exact Nat.cast_le.mpr (by omega)
  unfold dotZ size
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (by linarith : |(x.1:ℝ)| ≤ radius x + 1)
    (abs_nonneg _)) (mul_le_mul_of_nonneg_left
      (by linarith : |(x.2:ℝ)| ≤ radius x + 1) (abs_nonneg _))

end CylinderZ
