module

public import CylinderZ.Square
public import CylinderZ.Comparison

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {r : ℕ}

def radialTaylor (r : ℕ) (z : Site) :=
  ac (line r) 0 ^ 2 + gradient r * (-(dotZ axis z)^2/2 + -(dotZ north z)^2/2)

lemma product_error (hr : 0 < r) (z : Site) :
    |auto (tile r) (weight r) z - radialTaylor r z| ≤
      22000000/(r:ℝ)^2 * size z^4 := by
  let w := ac (line r)
  let c := ac (diff (line r)) 0
  let e (j : ℤ) := w j - w 0 + c*(j:ℝ)^2/2
  have he : auto (tile r) (weight r) z - radialTaylor r z =
      (w z.1 - w 0)*(w z.2 - w 0) + w 0*(e z.1 + e z.2) := by
    rw [auto_product hr, radialTaylor,gradient]
    simp only [dotZ,axis,north,e,w,c]
    ring
  have ha : |w z.1 - w 0| ≤ 4608/(r:ℝ)*size z^2 := line_second hr (coord_one z)
  have hb : |w z.2 - w 0| ≤ 4608/(r:ℝ)*size z^2 := line_second hr (coord_two z)
  have hd : |e z.1| ≤ 9216/(r:ℝ)^3*size z^4 := line_fourth hr (coord_one z)
  have hf : |e z.2| ≤ 9216/(r:ℝ)^3*size z^4 := line_fourth hr (coord_two z)
  rw [he]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul,abs_of_nonneg (show 0 ≤ w 0 from ac_nonneg _)]
  refine (add_le_add (mul_le_mul ha hb (abs_nonneg _) (by positivity))
    (mul_le_mul (line_ac hr) ((abs_add_le ..).trans (add_le_add hd hf)) (abs_nonneg _)
      (by positivity))).trans ?_
  field_simp
  linarith [show 0 ≤ size z^4 by positivity]

variable {D : Site → ℝ}

lemma Rapid.taylor (h : Rapid D) (hz : ∑' z, D z = 0) (r : ℕ) :
    HasSum (fun z => radialTaylor r z * D z)
      (gradient r * (moment D axis + moment D north)) := by
  have hh := (h.summable.hasSum.mul_left (ac (line r) 0 ^ 2)).add
    (((h.moment_sum axis).hasSum.add (h.moment_sum north).hasSum).mul_left (gradient r))
  rw [hz,mul_zero,zero_add] at hh
  apply hh.congr
  intro s
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold radialTaylor
  ring

set_option maxHeartbeats 600000 in
lemma Rapid.expand (hd : Rapid D) (hz : ∑' z, D z = 0) (hr : 0 < r) :
    |quad D (tile r) (CylinderZ.weight r) - gradient r * (moment D axis + moment D north)| ≤
    22000000/(r:ℝ)^2 * massZ 4 D := by
  have ht := hd.taylor hz r
  rw [quad_eq,← ht.tsum_eq,← (auto_summable ..).tsum_sub ht.summable,← Real.norm_eq_abs,
    massZ,← tsum_mul_left]
  have hs := ((auto_summable D (tile r) (CylinderZ.weight r)).sub ht.summable).norm
  apply (norm_tsum_le_tsum_norm hs).trans
  apply hs.tsum_le_tsum _ ((hd 4).mul_left _)
  intro z
  rw [Real.norm_eq_abs,← sub_mul,abs_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (product_error hr _) (abs_nonneg _)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Sheet

variable {R : ℕ} {J ρ T C : ℝ} {x y : Site} {A : Sheet H 0 R J}

lemma Regular.window {f : ℝ → ℝ} (hf : A.Regular ρ f) (hp : ∀ E, 0 ≤ E → 0 ≤ f E) (hr : 0 < r) :
    quad (A.corr ρ f 0) (tile r) (weight r) ≤
      82944 * (A.slope ρ f axis + A.slope ρ f north) +
      22000000/(r:ℝ)^2 * massZ 4 (A.corr ρ f 0) := by
  have h := (le_abs_self _).trans (hf.rapid.expand hf.zero hr)
  exact (sub_le_iff_le_add'.mp h).trans (add_le_add
    (mul_le_mul_of_nonneg_right (gradient_le hr)
      (add_nonneg (hf.nonneg hp _) (hf.nonneg hp _))) le_rfl)

end Sheet

end CylinderZ
