module

public import CylinderZ.Overlap

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {I S : Finset Site} {f : Site → Site → ℝ} {g : Site → ℝ}

lemma sum_marginal {x : Site} (hg : Summable g) (S : Finset Site) (e : Site ≃ Site)
    (h : ∀ y, |f x y| ≤ g (e y)) :
    |∑ y ∈ S, f x y| ≤ ∑' z, |g z| := by
  rw [← Real.norm_eq_abs,← e.tsum_eq (fun z => |g z|)]
  exact (norm_sum_le ..).trans ((Finset.sum_le_sum fun y _ => by
    rw [Real.norm_eq_abs]
    exact (h y).trans (le_abs_self _)).trans
      ((e.summable_iff.mpr hg.abs).sum_le_tsum S (fun _ _ => abs_nonneg _)))

lemma rim_sum (hg : Summable g) (hi : I ⊆ S)
    (h : ∀ z w, |f z w| ≤ g (w-z)) (hz : ∀ z ∈ I, ∀ w ∈ I, f z w = 0) :
    |∑ z ∈ S, ∑ w ∈ S, f z w| ≤ ((S.card:ℝ)-I.card) * (2*∑' z, |g z|) := by
  let b := ∑' z, |g z|
  have hcard : ((S \ I).card:ℝ) = S.card - (I.card:ℝ) := by
    rw [Finset.card_sdiff_of_subset hi,Nat.cast_sub (Finset.card_le_card hi)]
  have hh {p : Site → ℝ} (hb : ∀ z, |p z| ≤ b) :
      |∑ z ∈ S \ I, p z| ≤ ((S.card:ℝ)-I.card)*b := by
    rw [← Real.norm_eq_abs,← hcard,← nsmul_eq_mul,← Finset.sum_const]
    exact (norm_sum_le ..).trans (Finset.sum_le_sum fun z _ => by rw [Real.norm_eq_abs]; exact hb z)
  have h0 : ∑ z ∈ I, ∑ w ∈ I, f w z = 0 :=
    Finset.sum_eq_zero fun z hz' => Finset.sum_eq_zero fun w hw => hz w hw z hz'
  rw [← Finset.sum_sdiff hi,Finset.sum_comm (s:=I) (t:=S),
    ← Finset.sum_sdiff hi (f:=fun z => ∑ w ∈ I, f w z),h0,add_zero]
  refine (abs_add_le ..).trans ((add_le_add (hh ?_) (hh ?_)).trans_eq ?_)
  · intro z
    exact sum_marginal hg S (Equiv.subRight z) (h z)
  · intro z
    exact sum_marginal (f:=fun z w => f w z) (x:=z) hg I (Equiv.subLeft z) (fun w => h w z)
  · unfold b
    ring

lemma rim_zero (d : ℕ) (g : Site → ℝ) :
    Tendsto (fun n => (((box 0 (n+d)).card:ℝ) - (box 0 n).card) * (2*∑' z, |g z|) /
      (box 0 (n+d)).card) atTop (𝓝 0) := by
  have h := ((tendsto_const_nhds (x:=(1:ℝ))).sub (fraction d)).mul_const (2*∑' z, |g z|)
  rw [sub_self,zero_mul] at h
  apply h.congr'
  filter_upwards with n
  have hp := area_pos (n+d)
  field_simp

end CylinderZ
