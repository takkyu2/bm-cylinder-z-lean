module

public import CylinderZ.Fence

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

lemma reflect_box {V : Type*} [AddCommMonoid V] (f : Site → V) (r : ℕ) :
    ∑ x ∈ box 0 r, f (-x) = ∑ x ∈ box 0 r, f x := by
  have ha : ∀ x ∈ box 0 r, -x ∈ box 0 r := by
    intro x hx
    simpa [in_box,distZ] using hx
  exact Finset.sum_bij' (fun x _ => -x) (fun x _ => -x) ha ha
    (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) (fun _ _ => rfl)

lemma tendsto_box : Tendsto (box 0) atTop atTop := by
  apply tendsto_atTop.2
  intro s
  filter_upwards [eventually_ge_atTop (s.sup radius)] with n hn
  intro x hx
  exact in_box.mpr ((Finset.le_sup (f:=radius) hx).trans hn)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Sheet

variable {R : ℕ} {J ρ T C : ℝ} {x y : Site} {A : Sheet H 0 R J}
variable {X Y : Op H} {r : ℕ} {f : ℝ → ℝ}

def total (A : Sheet H 0 R J) (ρ : ℝ) (r : ℕ) :=
  ∑ x ∈ box 0 r, A.density ρ x

lemma total_self (A : Sheet H 0 R J) (ρ : ℝ) (r : ℕ) :
    star (A.total ρ r) = A.total ρ r := by simp [total,star_sum,A.density_self]

lemma total_v (A : Sheet H 0 R J) (ρ : ℝ) (r : ℕ) :
    A.total ρ r A.K.Ω = ∑ x ∈ box 0 r, A.v ρ x := by
  rw [total,sum_apply]
  rfl

lemma total_bound (A : Sheet H 0 R J) (ρ : ℝ) (r : ℕ) :
    ‖A.total ρ r‖ ≤ (box 0 r).card * (J+|ρ|) := by
  refine (norm_sum_le ..).trans ?_
  exact (Finset.sum_le_sum fun x (_ : x ∈ box 0 r) => A.density_bound ρ x).trans_eq
    (by rw [Finset.sum_const,nsmul_eq_mul])

lemma conserve_on {S : Finset Site} (hy : box y R ⊆ S) :
    Commute (A.h y) (∑ x ∈ S, A.n x) := by
  rw [← Finset.sum_sdiff hy]
  apply Commute.add_right _ (A.conserve y)
  apply commute_sum
  intro x hx
  have hd := (Finset.mem_sdiff.mp hx).2
  rw [in_box,distZ_comm] at hd
  exact A.outside y x (not_le.mp hd) (.inl (.inl rfl))

lemma total_comm (ρ : ℝ) (hy : Y ∈ A.loc 0 r) : Commute (A.total ρ r) Y := by
  rw [total]
  unfold density
  rw [Finset.sum_sub_distrib]
  apply Commute.sub_left
  · have he : star (∑ x ∈ box 0 r, A.n x) = ∑ x ∈ box 0 r, A.n x := by
      simp only [star_sum,A.nself]
    apply patch_comm he _ _ hy
    · exact fun x _ => (commute_sum (fun y _ => A.separate x y)).symm
    · exact fun y h => (conserve_on (Finset.coe_subset.mp h)).symm
  · exact (commute_sum (fun _ _ => (Commute.one_right _).smul_right _)).symm

lemma time_flip (hu : A.Uniform ρ) (r : ℕ) (t : ℝ) :
    (⟪A.v ρ 0, A.K.U t (A.total ρ r A.K.Ω)⟫_ℂ).im =
    (⟪A.total ρ r A.K.Ω, A.K.U t (A.v ρ 0)⟫_ℂ).im := by
  rw [A.total_v,map_sum,inner_sum,sum_inner]
  congr 1
  rw [← reflect_box (fun x => ⟪A.v ρ x,A.K.U t (A.v ρ 0)⟫_ℂ)]
  apply Finset.sum_congr rfl
  intro x _
  simpa using (hu (-x) 0 t).symm

lemma im_total (hu : A.Uniform ρ) (hr : 2*R ≤ r) (t : ℝ)
    (ht : width R (J+|ρ|) * |t| ≤ r) :
    |A.K.signal (A.total ρ r A.K.Ω) (A.v ρ 0) (wave t)| ≤
      (box 0 r).card * ((J+|ρ|) * cost R 0 (J+|ρ|) * radial 3 (1/4) r) := by
  let M := J+|ρ|
  have hm : J ≤ M := le_add_of_nonneg_right (abs_nonneg _)
  have hp := A.jpos.trans_le hm
  have he : |A.K.signal (A.total ρ r A.K.Ω) (A.v ρ 0) (wave t)| =
      |(⟪A.total ρ r A.K.Ω,A.K.U |t| (A.v ρ 0)⟫_ℂ).im| := by
    change |(⟪A.total ρ r A.K.Ω,A.K.U t (A.v ρ 0)⟫_ℂ).im| = _
    rcases le_total 0 t with hh|hh
    · rw [abs_of_nonneg hh]
    · rw [abs_of_nonpos hh,A.K.reverse,time_flip hu, abs_neg]
  have hg := A.G_mem 0 (r-R)
  rw [Nat.sub_add_cancel (by omega)] at hg
  have hf := evolves_mem hg (A.density_mem ρ (self_box 0 _)) |t|
  have hb := (A.localize (A.density_mem ρ (self_box 0 0)) hm (A.density_bound _ _)
    (Nat.zero_le (r-R)) (.inl rfl) (abs_nonneg t)).trans
      (err_radial hp (abs_nonneg _) (by omega) (by omega) ht)
  rw [he,v,← A.K.τ_Ω]
  exact (im_change A.K (A.total_self ρ r)
    (evolve_self (A.G_skew ..) (A.density_self ..) _) (total_comm ρ hf) _).trans
      ((mul_le_mul (A.total_bound ..) hb (norm_nonneg _)
        (mul_nonneg (by positivity) hp.le)).trans_eq (by ring))

end Sheet

end CylinderZ
