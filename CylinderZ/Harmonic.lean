module

public import CylinderZ.Overlap
public import CylinderZ.Quadratic

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

def harmonic (D : Site → ℝ) (u : Direction) (p : ℝ) (n : ℕ) :=
  (quad D (box 0 n) (fun x => Real.cos (p * dotZ u x)) +
   quad D (box 0 n) (fun x => Real.sin (p * dotZ u x))) / (box 0 n).card

def fourier (D : Site → ℝ) (u : Direction) (p : ℝ) :=
  ∑' z, Real.cos (p * dotZ u z) * D z

lemma auto_summable (D : Site → ℝ) (S : Finset Site) (f : Site → ℝ) :
    Summable (fun z => auto S f z * D z) := by
  apply summable_of_ne_finset_zero (s:=(S ×ˢ S).image (fun p => p.2-p.1))
  intro z hz
  suffices auto S f z = 0 by rw [this,zero_mul]
  refine Finset.sum_eq_zero fun x hx => ite_eq_right fun h => hz ?_
  exact Finset.mem_image.mpr ⟨(x,x+z),Finset.mem_product.mpr ⟨hx,h⟩,by simp⟩

lemma harmonic_eq (D : Site → ℝ) (u : Direction) (p : ℝ) (n : ℕ) :
    harmonic D u p n = ∑' z, overlap n z * (Real.cos (p*dotZ u z) * D z) := by
  rw [harmonic,quad_eq,quad_eq,← (auto_summable ..).tsum_add (auto_summable ..),← tsum_div_const]
  apply tsum_congr
  intro z
  rw [← add_mul,auto,auto,← Finset.sum_add_distrib]
  have hh (x : Site) :
      (if x+z ∈ box 0 n then Real.cos (p * dotZ u x) * Real.cos (p * dotZ u (x+z)) else 0) +
      (if x+z ∈ box 0 n then Real.sin (p * dotZ u x) * Real.sin (p * dotZ u (x+z)) else 0) =
      if x+z ∈ box 0 n then Real.cos (p*dotZ u z) else 0 := by
    split_ifs
    · rw [← Real.cos_sub,dotZ_add,show p * dotZ u x - p * (dotZ u x + dotZ u z) =
        -(p*dotZ u z) by ring,Real.cos_neg]
    · simp
  simp_rw [hh]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,overlap,commonBox]
  ring

variable {D : Site → ℝ}

lemma Rapid.cos_sum (h : Rapid D) (u : Direction) (p : ℝ) :
    Summable (fun z => Real.cos (p * dotZ u z) * D z) := by
  apply h.weight 0 (C:=1)
  intro x
  simpa using Real.abs_cos_le_one (p*dotZ u x)

lemma Rapid.bulk (h : Rapid D) (u : Direction) (p : ℝ) :
    Tendsto (harmonic D u p) atTop (𝓝 (fourier D u p)) := by
  simp_rw [funext (harmonic_eq D u p)]
  apply tendsto_tsum_of_dominated_convergence h.summable.abs
  · intro z
    simpa using (overlap_one z).mul_const (Real.cos (p*dotZ u z)*D z)
  apply Eventually.of_forall
  intro n z
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (overlap_mem ..).1]
  exact (mul_le_of_le_one_left (by positivity) (overlap_mem ..).2).trans
    (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))

end CylinderZ
