module

public import CylinderZ.Quiet

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


namespace Energy

lemma fourth_scale (C M L : ℝ) :
    fourth (L^2*C) M = L^4*fourth C M := by
  unfold fourth apron
  ring

lemma fourth_nonneg {C : ℝ} (hc : 0 ≤ C) (M : ℝ) :
    0 ≤ fourth C M := by
  unfold fourth
  have := apron_nonneg hc M
  positivity

end Energy

namespace World

variable (W : World) {x y : Site} {i r k : ℕ} {T s M : ℝ}

def panelBound (C c : ℝ) := Energy.fourth (25*C) (8/c)

lemma panelBound_nonneg {C : ℝ} (hc : 0 ≤ C) (c : ℝ) :
    0 ≤ panelBound C c := Energy.fourth_nonneg (by positivity) _

variable {W} {C c : ℝ}

/-- Uniform integrability for each of the growing cells. -/
lemma Compressed.fourth_panel (hu : W.Compressed C) (hc : 0 ≤ C) (hp : 0 < c)
    (hr : 0 < r) (hk : r ≤ W.L i) (hi : inside (W.L i) (2*r+W.R)) (x : Site) :
    let A := W.B i
    let X := A.K.blur (c*W.L i) 6 (A.panel W.ρ x r)
    ‖X (X A.K.Ω)‖ ≤ panelBound C c := by
  have hh := (W.B i).panel_soft (hu i) x r
  have hv : volumeW r * C ≤ (W.L i:ℝ)^2*(25*C) := by
    rw [show (W.L i:ℝ)^2*(25*C) = 25*(W.L i:ℝ)^2*C by ring]
    exact mul_le_mul_of_nonneg_right ((volume_upper hr).trans (by gcongr)) hc
  have hs : (W.B i).K.Soft ((W.B i).panel W.ρ x r) (W.L i:ℝ)⁻¹ ((W.L i:ℝ)^2*(25*C)) :=
    fun s h => (hh s h).trans (mul_le_mul_of_nonneg_right hv (sq_nonneg _))
  have hl := W.Lpos i
  refine (hs.square ((W.B i).panel_orbit W.ρ x hi) (inv_pos.mpr hl)
    (mul_pos hp hl) (by positivity : 0 ≤ 8/c) (by positivity)
    (by field_simp; norm_num : (8:ℝ) ≤ 8/c*(c*W.L i)*(W.L i:ℝ)⁻¹)).trans_eq ?_
  rw [Energy.fourth_scale,panelBound]
  field_simp

end World

end CylinderZ
