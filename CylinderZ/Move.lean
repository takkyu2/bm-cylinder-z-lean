module

public import CylinderZ.Blur

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


namespace Energy

variable {K : Energy H} {X Y : Op H}

lemma start (h : HasDerivAt (fun t => K.τ t X) Y 0) (t : ℝ) :
    HasDerivAt (fun s => K.τ s X) (K.τ t Y) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at h ⊢
  have hg := ((K.shift t).continuous.tendsto Y).comp h
  simp only [Function.comp_def,map_smul,map_sub,shift_eq,zero_add,K.τ_zero,← K.τ_add] at hg
  exact hg

lemma orbit_of_start (h : HasDerivAt (fun t => K.τ t X) Y 0) : K.Orbit X :=
  continuous_iff_continuousAt.mpr fun t => (start h t).continuousAt

lemma Orbit.pair {V : Type*} {l : Filter V} {u : V → ℝ} {v : V → Op H}
    (h : K.Orbit X) {t : ℝ} (hu : Tendsto u l (𝓝 t)) (hv : Tendsto v l (𝓝 X)) :
    Tendsto (fun i => K.τ (u i) (v i)) l (𝓝 (K.τ t X)) := by
  have h0 : Tendsto (fun i => K.τ (u i) (v i) - K.τ (u i) X) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [K.τ_dist]
    simpa using (hv.sub_const X).norm
  have h1 := (show Continuous (fun s => K.τ s X) from h).tendsto t |>.comp hu
  simpa [Function.comp_def] using h0.add h1

/-- Backwards evolution of a differentiable local observable. The full time
evolution need only be continuous on the indicated derivative. -/
lemma moving {f : ℝ → Op H} {t s : ℝ}
    (hf : HasDerivAt f X s) (hg : HasDerivAt (fun u => K.τ u (f s)) Y 0)
    (hx : K.Orbit X) :
    HasDerivAt (fun u => K.τ (t-u) (f u)) (K.τ (t-s) (X-Y)) s := by
  have h1 : HasDerivAt (fun u => K.τ (t-u) (f s)) (-(K.τ (t-s) Y)) s := by
    have hp : HasDerivAt (fun u => t-u) (-1) s := by simpa using (hasDerivAt_id' s).const_sub t
    simpa only [Function.comp_def,neg_one_smul] using! (start hg (t-s)).scomp s hp
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf h1 ⊢
  have ht : Tendsto (fun h => t-(s+h)) (𝓝[≠] (0:ℝ)) (𝓝 (t-s)) := by
    have hh : Tendsto (fun h => h) (𝓝[≠] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x:=t)).sub (hh.const_add s)
  have he := (hx.pair ht hf).add h1
  rw [show K.τ (t-s) (X-Y) = K.τ (t-s) X + -(K.τ (t-s) Y) by
    simp [τ,mul_add,add_mul,sub_eq_add_neg]]
  apply he.congr
  intro a
  rw [← K.shift_eq (t-(s+a)),map_smul,map_sub,shift_eq,shift_eq,← smul_add,sub_add_sub_cancel]

lemma localized (K : Energy H) {G B : Op H} {t C : ℝ} (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc 0 t, ∃ Y,
      HasDerivAt (fun u => K.τ u (evolve G B s)) Y 0 ∧
      K.Orbit (bracket G (evolve G B s)) ∧ ‖bracket G (evolve G B s) - Y‖ ≤ C) :
    ‖K.τ t B - evolve G B t‖ ≤ C*t := by
  let f := fun s => K.τ (t-s) (evolve G B s)
  have hh (s : ℝ) (hs : s ∈ Icc 0 t) :
      ∃ v, HasDerivAt f v s ∧ ‖v‖ ≤ C := by
    obtain ⟨Y,hY,hx,he⟩ := h s hs
    exact ⟨_, moving (t:=t) (evolve_ode _ _ s) hY hx, (K.τ_norm ..).trans_le he⟩
  have hd (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivWithinAt f (deriv f s) (Icc 0 t) s := by
    obtain ⟨_,hs',_⟩ := hh s hs
    exact hs'.differentiableAt.hasDerivAt.hasDerivWithinAt
  have he (s : ℝ) (hs : s ∈ Icc 0 t) : ‖deriv f s‖ ≤ C := by
    obtain ⟨_,h',h''⟩ := hh s hs
    rwa [h'.deriv]
  have hl := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd he (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  rw [norm_sub_rev]
  simpa [f,evolve_zero,Real.norm_of_nonneg ht] using hl

end Energy

end CylinderZ
