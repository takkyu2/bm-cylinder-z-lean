module

public import CylinderZ.Majorant
public import CylinderZ.Center

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

lemma rect_sum {S D : Finset Site} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : (S.card:ℝ) ≤ a) (hd : (D.card:ℝ) ≤ a) {f : Site → Site → ℝ}
    (h : ∀ x ∈ S, ∀ y ∈ D, |f x y| ≤ b) :
    |∑ x ∈ S, ∑ y ∈ D, f x y| ≤ a*(a*b) := by
  simp only [← Real.norm_eq_abs] at *
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _x ∈ S, ∑ _y ∈ D, b := Finset.sum_le_sum fun x hx =>
      (norm_sum_le ..).trans (Finset.sum_le_sum fun _ hy => h _ hx _ hy)
    _ ≤ _ := by simp only [Finset.sum_const,nsmul_eq_mul]; gcongr

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Sheet

variable {R : ℕ} {J ρ T C : ℝ} {x y : Site} {A : Sheet H 0 R J}
variable {ν : ℝ} {z w : Site} {X Y : Op H} {S D : Finset Site}

lemma moment_majorant (A : Sheet H 0 R J) (hν : 0 < ν) (u : Direction) :
    ∃ g : Site → ℝ, Summable g ∧ ∀ D z w, |A.blockMoment ν u D z w| ≤ g (w-z) := by
  obtain ⟨f,hf,h⟩ := A.entry_majorant hν
  let a := (2*(R:ℝ)+1)^2
  let c := mag u * a
  have ha : 0 ≤ a := sq_nonneg _
  have hc : 0 ≤ c := mul_nonneg (sq_nonneg _) ha
  refine ⟨_,(((hf 2).mul_left c).mul_left a).mul_left a,?_⟩
  intro D z w
  have hcard (j : Site) : ((box j R ∩ D).card:ℝ) ≤ a := by
    unfold a
    rw [← box_card_real j]
    exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  rw [A.moment_trim]
  apply rect_sum ha (by positivity) (hcard z) (hcard w)
  intro x hx y hy
  have hx' := (Finset.mem_inter.mp hx).1
  have hy' := (Finset.mem_inter.mp hy).1
  rw [abs_mul,← mul_assoc]
  exact mul_le_mul (weight_near u hx' hy') (h z w x y hx' hy') (abs_nonneg _)
    (mul_nonneg hc (sq_nonneg _))

lemma error_majorant (A : Sheet H 0 R J) (hν : 0 < ν) (u : Direction) :
    ∃ g : Site → ℝ, Summable g ∧ ∀ D z w,
      |A.drive ν u z w - A.blockMoment ν u D z w| ≤ g (w-z) := by
  obtain ⟨f,hf,h⟩ := A.moment_majorant hν u
  refine ⟨_,hf.add hf,?_⟩
  intro D z w
  have h0 : box z R ⊆ box z R ∪ box w R := Finset.subset_union_left
  rw [← A.center_block ν u h0 Finset.subset_union_right]
  exact (abs_sub ..).trans (add_le_add (h ..) (h ..))

end Sheet

end CylinderZ
