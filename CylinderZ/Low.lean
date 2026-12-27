module

public import CylinderZ.Order
public import CylinderZ.Match

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Sheet
variable {R : ℕ} {J ρ C : ℝ} (A : Sheet H 0 R J)

lemma site_orbit (ρ : ℝ) (x : Site) : A.K.Orbit (A.density ρ x) :=
  A.orbit (Or.inl rfl) (A.density_mem ρ (self_box x 0))

def Low (ρ C : ℝ) := ∀ x (s : ℝ), 0 < s → ‖A.K.P s (A.v ρ x)‖ ≤ C*s^2

variable {A} in
lemma Low.no_static (hl : A.Low ρ C) (x : Site) : A.K.P 0 (A.v ρ x) = 0 := by
  have h : Tendsto (fun s : ℝ => C*s^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((continuousAt_id (x:=(0:ℝ))).tendsto.pow 2).const_mul C).mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  apply norm_le_zero_iff.mp
  refine ge_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have he := (A.K.P 0).le_opNorm (A.K.P s (A.v ρ x))
  rw [← mul_apply_eq_comp,A.K.P_mul (show 0 < s from hs).le] at he
  exact he.trans ((mul_le_of_le_one_left (norm_nonneg _) (A.K.P_bound 0)).trans (hl x s hs))

end Sheet

variable {W : World} (Z : Control W)
include Z

lemma Control.plane_blur {C T : ℝ} (hc : 0 ≤ C) (hu : W.Compressed C) (x : Site)
    (ht : 0 < T) :
    ‖W.A.K.blur T 6 (W.A.density W.ρ x) W.A.K.Ω‖ ≤ Energy.apron C 8 * T⁻¹^2 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨r,hr⟩ := ((Sheet.err_zero W.R 0 W.M (↑(6:ℕ)*T)).eventually
    (gt_mem_nhds (by positivity : 0 < ε/3))).exists
  let X : W.A.loc x (r+W.R) := ⟨_,W.A.density_mem W.ρ (self_box x _)⟩
  let Y := W.sample x r T 6 X
  obtain ⟨i,hh,hi,hl⟩ := ((Z.fixed_norm x (r+W.R) Y (by positivity : 0 < ε/3)).and
    ((W.large (2*(r+W.R+W.R))).and (W.growR.eventually (eventually_ge_atTop T)))).exists
  have he := hi.mono (by omega : r+W.R ≤ 2*(r+W.R+W.R))
  specialize hh he
  unfold Y at hh
  rw [W.sample_plane,W.sample_cyl] at hh
  have hx : W.glue i x _ he X = (W.B i).density W.ρ x :=
    W.glue_density he (self_box _ _)
  rw [hx] at hh
  have ha := W.A.localize_mean (W.A.density_mem W.ρ (self_box x 0)) W.le_M
    (W.A.density_bound _ _) (Nat.zero_le r) (Or.inl rfl) ht.le 6
  have hb := (W.B i).localize_mean ((W.B i).density_mem W.ρ (self_box x 0)) W.le_M
    ((W.B i).density_bound _ _) (Nat.zero_le r) hi ht.le 6
  have hsoft := (hu i x).up (inv_anti₀ ht hl)
  have ho := (W.B i).orbit (hi.mono (by omega)) ((W.B i).density_mem W.ρ (self_box x 0))
  have hcyl := hsoft.ground ho (inv_pos.mpr ht) ht (by norm_num : (0:ℝ) ≤ 8) hc
    (by rw [mul_assoc,mul_inv_cancel₀ ht.ne',mul_one])
  have ap := (norm_Ω W.A.K _).trans ha
  have bp := (norm_Ω (W.B i).K _).trans hb
  rw [sub_apply] at ap bp
  have aa := (norm_sub_norm_le ..).trans ap
  have bb := (abs_norm_sub_norm_le ..).trans bp
  change ‖W.A.finiteTime x r T 6 (W.A.density W.ρ x) W.A.K.Ω‖ ≤ _ at hh
  change Sheet.err W.R 0 r W.M (↑(6:ℕ)*T) < ε/3 at hr
  linarith! only [aa, (abs_le.mp bb).1, hh, hcyl, hr]

lemma Control.plane_low : ∃ C, 0 ≤ C ∧ W.A.Low W.ρ C := by
  obtain ⟨C,hc,h⟩ := Z.compress_all
  refine ⟨8*Energy.apron C 8, mul_nonneg (by norm_num) (Energy.apron_nonneg hc _),?_⟩
  intro x s hs
  have hh := Z.plane_blur hc h x (inv_pos.mpr hs)
  rw [(W.A.site_orbit ..).vac,inv_inv] at hh
  exact (W.A.K.low_pulse hs (W.A.v W.ρ x)).trans
    ((mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 8)).trans_eq (mul_assoc ..).symm)

end CylinderZ
