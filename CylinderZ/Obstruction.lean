module

public import CylinderZ.Twist
public import CylinderZ.Winding

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

def penalty (η e : ℝ) := e + ((e+e)/η)^2

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


namespace Sheet
variable {L R : ℕ} {J : ℝ} {A : Sheet H L R J} {j k u y : ℤ}
variable {b m r : ℕ} {q T M ρ η e ε : ℝ} {U : Op H}

def Wrap.Bands (P : A.Wrap) (b m : ℕ) (q : ℝ) :=
  ∀ U ∈ A.band 0 b, U ∈ unitary _ →
    let V := P.move m U
    let ω := A.K.ev
    ‖ω (U * star V) - ω U * ω (star V)‖ ≤ q

lemma Wrap.shift_ev (P : A.Wrap) (m : ℕ) (U : Op H) :
    ⟪A.K.Ω,star (P.move m U) A.K.Ω⟫_ℂ = ⟪A.K.Ω,star U A.K.Ω⟫_ℂ := by
  rw [← map_star]
  exact P.state _ _

lemma Wrap.Bands.obstruct {P : A.Wrap} (h : P.Bands b m q)
    (hη : 0 < η) (hf : η ≤ ‖1 - twist ρ L‖) (hu : U ∈ A.band 0 b) (hx : U ∈ unitary _)
    (h1 : ‖star (P.move m U) A.K.Ω - twist ρ L ^ m • (star U A.K.Ω)‖ ≤ e)
    (h2 : ‖star (P.move (m+1) U) A.K.Ω - twist ρ L ^ (m+1) • (star U A.K.Ω)‖ ≤ e) :
    1 ≤ q + penalty η e := by
  have hs := Unitary.star_mem hx
  have hc := (two_widths A.K.Ω (star U A.K.Ω) (star (P.move m U) A.K.Ω)
    (star (P.move (m+1) U) A.K.Ω) (twist ρ L) m η hη A.K.unit
    ((unit_vec hs _).trans A.K.unit) (twist_norm ..) hf
    (P.shift_ev ..) (P.shift_ev ..)).2
  have he (V : Op H) : ⟪star U A.K.Ω,V A.K.Ω⟫_ℂ = A.K.ev (U*V) := by
    rw [← ev_pair,star_star]
  have he' : ⟪star U A.K.Ω,A.K.Ω⟫_ℂ = A.K.ev U := by simpa using he 1
  rw [he,he'] at hc
  have hb := h U hu hx
  dsimp only at hb
  have ha := hc.trans (add_le_add h1 (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (add_le_add h1 h2) hη.le) 2))
  change |_ - (1:ℝ)| ≤ penalty η e at ha
  unfold Energy.ev at ha hb
  linarith [(abs_le.mp ha).1]

theorem Collar.obstruction (h : A.Collar r b (6*T) M) (P : A.Wrap)
    (hr : 0 < r) (ht : 0 ≤ T) (hm : 2*b+2*R < m)
    (hη : 0 < η) (hf : η ≤ ‖1 - twist ρ L‖) (hq : P.Bands b m q)
    (h1 : ‖A.K.blur T 6 (A.blend ρ r m) A.K.Ω‖ ≤ ε)
    (h2 : ‖A.K.blur T 6 (A.blend ρ r (m+1)) A.K.Ω‖ ≤ ε) :
    1 ≤ q + penalty η ((ε + loss L R r M) * turn) := by
  obtain ⟨B,hb,hs,he⟩ := h.ends P hr ht ρ
  have _hf := P.band_finite (by have := h.thick; omega) 0 b
  have hp := (A.band 0 b).add_mem (A.strip_member b) hb
  have hself : star (A.strip b+B) = A.strip b+B := by rw [star_add,A.strip_self,hs]
  have hstep (n : ℕ) (hn : 2*b+2*R < n)
      (hx : ‖A.K.blur T 6 (A.blend ρ r n) A.K.Ω‖ ≤ ε) :
      let U := rot (A.strip b+B) turn
      ‖star (P.move n U) A.K.Ω - twist ρ L ^ n • (star U A.K.Ω)‖ ≤ (ε+loss L R r M)*turn := by
    have hy := (norm_Ω A.K _).trans (he n)
    rw [sub_apply] at hy
    apply (P.twist_action h.thick hn hb hs ρ).trans
    apply mul_le_mul_of_nonneg_right _ turn_pos.le
    linarith [(abs_le.mp ((abs_norm_sub_norm_le ..).trans hy)).1]
  exact hq.obstruct hη hf (rot_mem_loc hp turn) (rot_mem hself turn)
    (hstep m hm h1) (hstep (m+1) (by omega) h2)

end Sheet

end CylinderZ
