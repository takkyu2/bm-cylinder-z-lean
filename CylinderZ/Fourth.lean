module

public import CylinderZ.Shells

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Energy
variable {K : Energy H} {X : Op H} {r C M T : ℝ}

/-- Norm of the filtered density on the full ground space, even at degeneracy. -/
lemma Soft.ground (h : K.Soft X r C) (hx : K.Orbit X) (hr : 0 < r)
    (ht : 0 < T) (hm : 0 ≤ M) (hc : 0 ≤ C) (hg : 8 ≤ M*T*r) :
    ‖K.blur T 6 X K.Ω‖ ≤ apron C M*r^2 := by
  have hh := (K.blur T 6 X * K.P r).le_opNorm K.Ω
  rw [mul_apply_eq_comp,K.PΩ hr.le,K.unit,mul_one] at hh
  exact hh.trans (h.column hx hr ht hm hc hg)

def fourth (C M : ℝ) := 4*(apron C M)^2 + 16*apron C M*C*M^6

/-- Fourth-moment bound without counting eigenvalues. The intermediate energy may
extend to infinity, so the last passage uses strong spectral exhaustion. -/
lemma Soft.square (h : K.Soft X r C) (hx : K.Orbit X) (hr : 0 < r)
    (ht : 0 < T) (hm : 0 ≤ M) (hc : 0 ≤ C) (hg : 8 ≤ M*T*r) :
    ‖K.blur T 6 X (K.blur T 6 X K.Ω)‖ ≤ fourth C M*r^4 := by
  have hp := apron_nonneg hc M
  let B := K.blur T 6 X
  have hv (s : ℝ) (hs : r ≤ s) : ‖B * K.P s‖ ≤ apron C M*s^2 :=
    (h.up hs).column hx (hr.trans_le hs) ht hm hc
      (hg.trans (mul_le_mul_of_nonneg_left hs (by positivity)))
  have hlim : Tendsto (fun a => B (K.P a (B K.Ω))) atTop (𝓝 (B (B K.Ω))) :=
    (B.continuous.tendsto _).comp (K.exhaustive _)
  rw [fourth,add_mul]
  apply double_exhaust hlim hr (by positivity)
  · rw [← mul_apply_eq_comp]
    exact ((B*K.P (2*r)).le_opNorm _).trans ((mul_le_mul (hv _ (by linarith))
      (h.ground hx hr ht hm hc hg) (norm_nonneg _) (by positivity)).trans_eq (by ring))
  intro a ha
  have ha' : 0 < a := by linarith
  rw [← map_sub,← sub_apply]
  let Y := K.row a (2*a) (B K.Ω)
  have he : K.P (2*a) Y = Y := by
    unfold Y
    rw [← mul_apply_eq_comp,K.P_row (by linarith)]
  have hy : ‖Y‖ ≤ (8/(T*a))^6 * (4*C*a^2) := by
    have hz := (K.row a (2*a) * B * K.P r).le_opNorm K.Ω
    rw [mul_apply_eq_comp, mul_apply_eq_comp, K.PΩ hr.le, K.unit, mul_one] at hz
    exact hz.trans (h.above hx hr ht ha)
  change ‖B Y‖ ≤ _
  rw [← he,← mul_apply_eq_comp]
  refine ((B*K.P (2*a)).le_opNorm _).trans ((mul_le_mul (hv _ (by linarith))
    hy (norm_nonneg _) (by positivity)).trans ?_)
  have hl := decay_six ht hr (by linarith : r ≤ a) hm hg 4 (by decide)
  convert mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 16 * apron C M * C) using 1 <;> ring

end Energy

end CylinderZ
