module

public import CylinderZ.Expand

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

lemma tile_translate {z : Site} {r : ℕ} (h : z ∈ tile r) (x : Site) :
    x+z ∈ box x (2*r) := by
  simpa [tile,in_box,distZ] using h

lemma weighted_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Site → V} {r : ℕ} {a : ℝ} (h : ∀ z ∈ tile r, ‖f z‖ ≤ a) :
    ‖∑ z ∈ tile r, weight r z • f z‖ ≤ volumeW r * a := by
  rw [volumeW,Finset.sum_mul]
  apply (norm_sum_le ..).trans
  refine Finset.sum_le_sum fun z hz => ?_
  rw [norm_smul,Real.norm_of_nonneg (weight_nonneg ..)]
  exact mul_le_mul_of_nonneg_left (h _ hz) (weight_nonneg ..)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Sheet

variable {L R r k : ℕ} {x y z : Site} {J : ℝ} (A : Sheet H L R J)

variable {T C ρ M : ℝ}

def panel (ρ : ℝ) (x : Site) (r : ℕ) :=
  ∑ z ∈ tile r, weight r z • A.density ρ (x+z)

lemma panel_mem (ρ : ℝ) (x : Site) {r : ℕ} : A.panel ρ x r ∈ A.loc x (2*r) :=
  (A.loc x _).sum_mem fun _ hz => scalar_mem _ (A.density_mem ρ (tile_translate hz x)) _

lemma panel_self (ρ : ℝ) (x : Site) (r : ℕ) : star (A.panel ρ x r) = A.panel ρ x r := by
  simp only [panel,star_sum,star_smul,star_trivial,A.density_self]

lemma panel_orbit (ρ : ℝ) (x : Site) (h : inside L (2*r+R)) :
    A.K.Orbit (A.panel ρ x r) := A.orbit h (A.panel_mem _ _)

lemma panel_soft (h : ∀ y, A.K.Soft (A.density ρ y) T C) (x : Site) (r : ℕ) :
    A.K.Soft (A.panel ρ x r) T (volumeW r*C) := by
  intro s hs
  simp only [panel,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]
  rw [mul_assoc (volumeW r)]
  exact weighted_norm fun z _ => h (x+z) s hs

lemma panel_local (hk : 2*r ≤ k) (hi : inside L (2*(k+R+R)))
    (ht : 0 ≤ T) (x : Site) (ρ : ℝ) (n : ℕ) :
    ‖A.K.blur T n (A.panel ρ x r) - A.finiteTime x k T n (A.panel ρ x r)‖ ≤
      volumeW r * err R (2*r) k (J+|ρ|) (n*T) := by
  have ho := A.panel_orbit ρ x (hi.mono (by omega : 2*r+R ≤ 2*(k+R+R)))
  rw [Energy.blur,finiteTime,← roll_sub _ _ ho (evo_cont ..)]
  apply roll_norm ht
  intro s hs
  have he (s : ℝ) : A.K.τ s (A.panel ρ x r) - evolve (A.G x k) (A.panel ρ x r) s =
      ∑ z ∈ tile r, weight r z • (A.K.τ s (A.density ρ (x+z)) -
        evolve (A.G x k) (A.density ρ (x+z)) s) := by
    simp only [Energy.τ,evolve,panel,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,
      smul_mul_assoc,smul_sub,Finset.sum_sub_distrib]
  rw [he]
  refine weighted_norm fun z hz => ?_
  have hm := le_add_of_nonneg_right (a:=J) (abs_nonneg ρ)
  exact (A.localize (A.density_mem ρ (tile_translate hz x)) hm (A.density_bound _ _)
    hk hi hs.1).trans (err_mono _ _ _ (A.jpos.trans_le hm) hs.1 (by simpa using hs.2))

end Sheet

namespace World
variable (W : World) {i k r : ℕ}

lemma glue_panel (x : Site) (hk : 2*r ≤ k) (hi : inside (W.L i) k) :
    W.glue i x k hi ⟨_,W.A.loc_mono x hk (W.A.panel_mem W.ρ x)⟩ =
      (W.B i).panel W.ρ x r := by
  let Y (z : Site) (hz : z ∈ tile r) : W.A.loc x k :=
    ⟨_, W.A.density_mem W.ρ (box_mono x hk (tile_translate hz x))⟩
  have he : (⟨_,W.A.loc_mono x hk (W.A.panel_mem W.ρ x)⟩ : W.A.loc x k) =
      ∑ z ∈ (tile r).attach, weight r z • Y z z.property := by
    apply Subtype.ext
    change W.A.panel W.ρ x r = (W.A.loc x k).subtype
      (∑ z ∈ (tile r).attach, weight r z • Y z z.property)
    rw [map_sum]
    simp_rw [alg_smulR]
    change W.A.panel W.ρ x r =
      ∑ z ∈ (tile r).attach, weight r z • W.A.density W.ρ (x+z)
    exact (Finset.sum_attach (tile r) (fun z => weight r z • W.A.density W.ρ (x+z))).symm
  rw [he,map_sum,Sheet.panel,← Finset.sum_attach (tile r)
    (fun z => weight r z • (W.B i).density W.ρ (x+z))]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [alg_smulR]
  exact congrArg (weight r z • ·) (W.glue_density hi
    (box_mono x hk (tile_translate z.property x)))

end World

end CylinderZ
