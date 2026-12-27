module

public import CylinderZ.PanelEnergy

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

lemma choose_small {f : ℝ → ℝ} {ε : ℝ} (hc : ContinuousAt f 0) (h : f 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ f a < ε := by
  have hh : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hc.continuousWithinAt
  have ha : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a := self_mem_nhdsWithin
  exact (ha.and (hh.eventually (gt_mem_nhds h))).exists

def Small {I X : Type} (l : Filter I) (f : I → X → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x, f i x ≤ ε

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Sheet

variable {R : ℕ} {J ρ T C : ℝ} {x y : Site} {A : Sheet H 0 R J}
variable {r : ℕ} {l₀ M B ε c : ℝ}

lemma Low.window_variance (hl : A.Low ρ C) (hc : 0 ≤ C) (hu : A.Uniform ρ)
    (hm : 1 ≤ M) (ht : M ≤ T) (ha : 0 < l₀) (hr : l₀*T ≤ r) (hr' : (r:ℝ) ≤ T)
    (hf : ∀ t : ℝ, 1 ≤ t → massZ 4 (A.corr ρ (lamp t) 0) ≤ B*t^4/t^3)
    (he : 0 < ε) (hp : 0 < c) (hd : 1/c ≤ M) (x : Site) :
    ‖A.K.blur (c*T) 6 (A.panel ρ x r) A.K.Ω‖^2 ≤
      9^6*(25*C*ε^2)^2 + (9^6/ε) *
        ((82944 * (9^6*M^2)) * A.indicatorZ ρ T + (22000000*B/l₀^2)/M) := by
  have h1 := zero_lt_one.trans_le hm
  have h2 := h1.trans_le ht
  have h3 : 0 < (r:ℝ) := lt_of_lt_of_le (by positivity) hr
  have h4 : T/M ≤ c*T := by
    rw [div_le_iff₀ h1,mul_right_comm]
    exact le_mul_of_one_le_left h2.le (by linarith [(div_le_iff₀ hp).mp hd])
  rw [(A.panel_orbit ρ x (.inl rfl)).vac]
  apply (A.K.variance _ (div_pos he h2) (div_pos h2 h1) h4).trans
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (hl.panel_low hc (by exact_mod_cast h3) hr' he x) _) (by norm_num)
  · rw [show 9^6/(ε/T) = 9^6/ε*T by field_simp,mul_assoc]
    exact mul_le_mul_of_nonneg_left (energy_panel hu hm ht ha hr hf x) (by positivity)

/-- Uniform vanishing of filtered plane square charges across all centers. First
fix the low-energy fraction, then the short time scale, before taking the size limit. -/
theorem Low.quiet (hl : A.Low ρ C) (hc : 0 ≤ C) (hu : A.Uniform ρ)
    {I : Type} {l : Filter I} {sizeR : I → ℝ} {rs : I → ℕ}
    (ht : Tendsto sizeR l atTop) (ha : 0 < l₀)
    (hr : ∀ᶠ i in l, l₀*sizeR i ≤ rs i ∧ (rs i : ℝ) ≤ sizeR i)
    (hp : 0 < c)
    (hz : Tendsto (fun i => A.indicatorZ ρ (sizeR i)) l (𝓝 0)) :
    Small l (fun i x => ‖A.K.blur (c*sizeR i) 6 (A.panel ρ x (rs i)) A.K.Ω‖) := by
  intro η hη
  obtain ⟨B,_,hf⟩ := hl.moments hc 4 (by decide)
  obtain ⟨ε,he,he'⟩ := choose_small (f:=fun a => 9^6*(25*C*a^2)^2) (ε:=η^2/3)
    (by fun_prop) (by simp; positivity)
  have h0 : Tendsto (fun m : ℝ => (9^6/ε)*((22000000*B/l₀^2)/m)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x:=22000000*B/l₀^2)).div_atTop (show Tendsto (fun m : ℝ => m) atTop atTop from tendsto_id)
    simpa using h.const_mul (9^6/ε)
  obtain ⟨M,hm,hd,hM⟩ := ((eventually_ge_atTop (1:ℝ)).and ((eventually_ge_atTop (1/c)).and
    (h0.eventually (gt_mem_nhds (by positivity : 0 < η^2/3))))).exists
  have h1 := (hz.const_mul (82944*(9^6*M^2))).const_mul (9^6/ε)
  simp only [mul_zero] at h1
  filter_upwards [hr,ht.eventually (eventually_ge_atTop M),
    h1.eventually (gt_mem_nhds (by positivity : 0 < η^2/3))] with i hri hi hs x
  have hh := hl.window_variance hc hu hm hi ha hri.1 hri.2 hf he hp hd x
  rw [mul_add (9^6/ε)] at hh
  apply (sq_le_sq₀ (norm_nonneg _) hη.le).mp
  linarith only [hh,he',hM,hs]

end Sheet

end CylinderZ
