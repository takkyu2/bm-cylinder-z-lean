module

public import CylinderZ.Rows

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

lemma size_in {r : ℕ} {x : Site} (hx : x ∈ box 0 r) : size x ≤ r+1 := by
  have hh : radius x ≤ r := in_box.mp hx
  unfold size
  gcongr

lemma box_mass {r k : ℕ} {D : Site → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (h : ∀ x, |D x| ≤ a) (s : Finset Site) (hs : s ⊆ box 0 r) :
    ∑ x ∈ s, size x^k*|D x| ≤ 4*((r:ℝ)+1)^(k+2)*a := by
  have hc : (s.card:ℝ) ≤ (2*(r:ℝ)+1)^2 := by
    rw [← box_card_real (0:Site)]
    exact_mod_cast Finset.card_le_card hs
  calc
    _ ≤ ∑ _x ∈ s, ((r:ℝ)+1)^k*a := by
      exact Finset.sum_le_sum fun x hx => mul_le_mul
        (pow_le_pow_left₀ (size_pos _).le (size_in (hs hx)) _) (h x) (abs_nonneg _) (by positivity)
    _ ≤ (2*((r:ℝ)+1))^2*(((r:ℝ)+1)^k*a) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hc.trans (by gcongr; linarith)) (by positivity)
    _ = _ := by rw [pow_add]; ring

lemma split_mass {r : ℕ} (k : ℕ) {D E : Site → ℝ} {a b : ℝ}
    (hd : Rapid D) (he : Rapid E)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : ∀ x, |D x| ≤ a)
    (h2 : ∀ x ∉ box 0 r, |D x| ≤ b*E x) :
    massZ k D ≤ 4*((r:ℝ)+1)^(k+2)*a + b*massZ k E := by
  refine le_of_tendsto (hd k).hasSum (Eventually.of_forall fun s => ?_)
  rw [← Finset.sum_sdiff (show s ∩ box 0 r ⊆ s from Finset.inter_subset_left),add_comm]
  apply add_le_add (box_mass ha h1 _ Finset.inter_subset_right)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((he k).sum_le_tsum (s \ (s ∩ box 0 r)) (fun x _ => mul_nonneg (pow_nonneg (size_pos x).le _) (abs_nonneg _))) hb)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  have hx' := Finset.mem_sdiff.mp hx
  rw [mul_left_comm b]
  exact mul_le_mul_of_nonneg_left
    ((h2 x (fun h => hx'.2 (Finset.mem_inter.mpr ⟨hx'.1,h⟩))).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) hb)) (pow_nonneg (size_pos _).le _)

end CylinderZ
