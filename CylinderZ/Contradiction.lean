module

public import CylinderZ.Scales
public import CylinderZ.BandLimit

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

lemma penalty_mono {η x y : ℝ} (hη : 0 < η) (hx : 0 ≤ x) (h : x ≤ y) :
    penalty η x ≤ penalty η y := by
  unfold penalty
  gcongr

variable {W : World}

/-- The suppression of the plane response on any cofinal selection of circumferences
is incompatible with fractional filling and winding-band correlation decay on that selection. -/
theorem Rules.no_silent (Z : Rules W) {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    (hz : Tendsto (fun i => W.A.indicatorZ W.ρ (W.L i)) l (𝓝 0)) : False := by
  obtain ⟨δ,hδ,hd⟩ := Z.bridge
  obtain ⟨d,a,q,hD,ha,hq,hbands⟩ := Z.bands_tail
  obtain ⟨η,hη,hfill⟩ := Z.filling
  obtain ⟨p,hp,h⟩ := W.arrange hδ hD ha
  have hh := h.filter_mono hl
  have hr : Tendsto (W.scaleR p) l atTop := (W.scale_grow hp).mono_left hl
  have h0 := Z.detected_small hd hl hr (W.duration_pos hp) hp
     (hh.mono fun i hi => ⟨hi.window,hi.small,hi.quiet⟩) (hh.mono fun i hi => hi.large) hz
  have hloss := Sheet.loss_zero hp hr (hh.mono fun i hi => hi.large) W.R W.cap
  obtain ⟨ε,he,he'⟩ := choose_small
    (f:=fun u => q + penalty η (((a+1)/p^2*u + u) * turn)) (ε:=1)
    (by unfold penalty; fun_prop) (by simpa [penalty])
  obtain ⟨i,hg,h1,hb,h2⟩ := (hh.and ((h0 ε he).and
    ((hbands.filter_mono hl).and (hloss.eventually (gt_mem_nhds he))))).exists
  have hb' : (W.wrap i).Bands (W.bandR d i) (W.bandR a i) q := hb
  have ha' : 0 ≤ a+1 := by linarith
  have hw (m : ℕ) (hm : (m:ℝ) ≤ (a+1)*W.L i) :=
    hg.collar.winding (W.wrap i) hg.pos hp hg.large hm ha' he.le (ρ:=W.ρ) h1
  have hspan : (W.bandR a i:ℝ) ≤ (a+1)*W.L i := by linarith [hg.span]
  have hx := hg.collar.obstruction (W.wrap i) hg.pos
    (mul_nonneg (W.duration_pos hp).le (W.Lpos i).le) hg.gap hη (hfill i) hb'
    (hw _ hspan) (hw (W.bandR a i+1) (by push_cast; exact hg.span))
  apply (not_le.mpr he')
  apply hx.trans
  have hL := Sheet.loss_nonneg (W.L i) W.R (W.scaleR p i) W.cap
  have := turn_pos
  exact add_le_add le_rfl (penalty_mono hη (by positivity)
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl (le_of_lt h2)) turn_pos.le))

/-- A single lower bound, uniform on the given circumferences. -/
theorem Rules.on_sizes (Z : Rules W) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ W.A.indicatorZ W.ρ (W.L i) := by
  by_contra! h
  have hex (n : ℕ) : ∃ i, n ≤ i ∧ W.A.indicatorZ W.ρ (W.L i) < ((n:ℝ)+1)⁻¹ :=
    frequently_atTop.mp (h _ (by positivity)) n
  choose σ hσ hh using hex
  have hsig : Tendsto σ atTop atTop := tendsto_atTop_mono hσ tendsto_id
  apply Z.no_silent (l:=map σ atTop) hsig
  rw [tendsto_map'_iff]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
    (fun n => Z.homogeneous.indicator_nonneg (W.Lpos (σ n))) (fun n => (hh n).le)

end CylinderZ
