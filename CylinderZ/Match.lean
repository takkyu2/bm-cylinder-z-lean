module

public import CylinderZ.Statement
public import CylinderZ.Decay
public import CylinderZ.Fourth

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma norm_Ω (K : Energy H) (X : Op H) : ‖X K.Ω‖ ≤ ‖X‖ :=
  (X.le_opNorm K.Ω).trans_eq (by rw [K.unit,mul_one])

lemma ev_norm_sq (K : Energy H) (X : Op H) : (K.ev (star X * X)).re = ‖X K.Ω‖^2 := by
  rw [Energy.ev,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
  change ((↑‖X K.Ω‖:ℂ)^2).re = _
  rw [← Complex.ofReal_pow,Complex.ofReal_re]

namespace World

variable (W : World) {x y : Site} {i r k : ℕ} {T s : ℝ}

def M := W.J + |W.ρ|
lemma le_M : W.J ≤ W.M := le_add_of_nonneg_right (abs_nonneg _)
lemma M_pos : 0 < W.M := W.A.jpos.trans_le W.le_M
lemma growR : Tendsto (fun i => (W.L i:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp W.grow

lemma large (r : ℕ) : ∀ᶠ i in atTop, inside (W.L i) r :=
  (W.grow.eventually (eventually_gt_atTop (2*r))).mono fun _ h => Or.inr h

lemma Lpos (i : ℕ) : 0 < (W.L i:ℝ) := by exact_mod_cast W.positive i

lemma glue_density (hi : inside (W.L i) r) (hy : y ∈ box x r) :
    W.glue i x r hi ⟨_,W.A.density_mem W.ρ hy⟩ = (W.B i).density W.ρ y := by
  let N : W.A.loc x r := ⟨_,W.A.charge_mem hy⟩
  change W.glue i x r hi (N - (W.ρ:ℂ) • 1) = _
  rw [map_sub,map_smul,map_one,show W.glue i x r hi N = _ from W.matchN i x r hi y hy _]
  rfl

set_option maxHeartbeats 600000 in
lemma glue_G (x : Site) (hi : inside (W.L i) (r+W.R)) :
    W.glue i x _ hi ⟨_,W.A.G_mem x r⟩ = (W.B i).G x r := by
  let Y (y : Site) (hy : y ∈ box x r) : W.A.loc x (r+W.R) := ⟨_, W.A.term_mem hy⟩
  have he : (⟨_,W.A.G_mem x r⟩ : W.A.loc x (r+W.R)) =
      Complex.I • ∑ y ∈ (box x r).attach, Y y y.property := by
    apply Subtype.ext
    change W.A.G x r = (W.A.loc x (r+W.R)).subtype
      (Complex.I • ∑ y ∈ (box x r).attach, Y y y.property)
    rw [map_smul,map_sum]
    change W.A.G x r = Complex.I • ∑ y ∈ (box x r).attach, W.A.h y
    rw [Finset.sum_attach]
    rfl
  rw [he,map_smul,map_sum]
  unfold Sheet.G Sheet.block hamiltonian
  congr 1
  rw [← Finset.sum_attach (box x r) (W.B i).h]
  exact Finset.sum_congr rfl fun y _ => W.matchH _ _ _ _ _ (nested y.property) _

def sample (x : Site) (r : ℕ) (T : ℝ) (n : ℕ) (X : W.A.loc x (r+W.R)) :=
  experiment _ ⟨_,W.A.G_mem x r⟩ X T n

lemma sample_plane (x : Site) (r : ℕ) (T : ℝ) (n : ℕ) (X : W.A.loc x (r+W.R)) :
    (W.sample x r T n X : Op W.plane.H) = W.A.finiteTime x r T n X :=
  map_experiment (W.A.loc x _).subtype _ _ _ _

lemma sample_cyl (x : Site) (r : ℕ) (T : ℝ) (n : ℕ) (X : W.A.loc x (r+W.R))
    (hi : inside (W.L i) (r+W.R)) :
    W.glue i x _ hi (W.sample x r T n X) =
    (W.B i).finiteTime x r T n (W.glue i x _ hi X) := by
  rw [sample,map_experiment,W.glue_G]
  rfl

def Compressed (C : ℝ) := ∀ i x, (W.B i).K.Soft ((W.B i).density W.ρ x) (W.L i : ℝ)⁻¹ C

end World

variable {W : World} (Z : Control W)
include Z

lemma Control.compress_all : ∃ C, 0 ≤ C ∧ W.Compressed C := by
  obtain ⟨s₀,C,hs,hc,h⟩ := Z.compress
  exact ⟨_,le_max_of_le_left hc,fun i x => Energy.enlarge hs W.M_pos.le
    ((W.B i).density_bound _ _) (h i x)⟩

lemma Control.fixed_norm (x : Site) (r : ℕ) (X : W.A.loc x r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ e : inside (W.L i) r,
      ‖(X : Op W.plane.H) W.A.K.Ω‖ ≤ ‖W.glue i x r e X (W.B i).K.Ω‖ + ε := by
  filter_upwards [Z.fixed x r (star X * X) (ε^2) (by positivity)] with i hi e
  have h := (Complex.re_le_norm _).trans (hi e)
  rw [map_mul,map_star, Complex.sub_re] at h
  change (W.A.K.ev (star (X : Op W.plane.H) * X)).re - _ ≤ _ at h
  rw [ev_norm_sq,ev_norm_sq] at h
  nlinarith [norm_nonneg (W.glue i x r e X (W.B i).K.Ω)]

end CylinderZ
