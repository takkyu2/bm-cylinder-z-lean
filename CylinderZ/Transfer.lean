module

public import CylinderZ.FourthPanel
public import CylinderZ.Cut
public import CylinderZ.Contiguity
public import CylinderZ.Rotation

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

namespace World

variable (W : World) {x y : Site} {i r k : ℕ} {T s M : ℝ}

def detected (i r : ℕ) (x : Site) (c : ℝ) :=
  let A := W.B i
  ‖A.K.blur (c*W.L i) 6 (A.panel W.ρ x r) A.K.Ω‖

def fits (δ : ℝ) (i r : ℕ) :=
  inside (W.L i) (2*(4*r+W.R+W.R)) ∧
    2*((4*r+W.R:ℕ):ℝ)+1 ≤ δ * W.L i

variable {W} {δ u ε c t C : ℝ}

set_option maxRecDepth 3000 in
set_option maxHeartbeats 700000 in
lemma Testing.transfer (hi : W.Testing i δ u ((ε*t/8)^2))
    (hf : W.fits δ i r) (hu : 0 < u) (he : 0 < ε) (ht : 0 < t) (hp : 0 < c)
    (hs : Sheet.Slow W.R W.M (6*(c*W.L i)) r)
    (hC : W.Compressed C) (hc : 0 ≤ C) (hm : panelBound C c*t ≤ ε/2)
    (hr : 0 < r) (hr' : r ≤ W.L i)
    (hE : Sheet.panelError W.R W.M r ≤ min (Real.sqrt u/t) (ε/4)) (x : Site)
    (hq : ‖W.A.K.blur (c*W.L i) 6 (W.A.panel W.ρ x r) W.A.K.Ω‖ ≤ Real.sqrt u/t) :
    W.detected i r x c ≤ ε := by
  let k := 4*r
  let s := c*W.L i
  have hsp : 0 ≤ s := (mul_pos hp (W.Lpos i)).le
  let X := W.A.panel W.ρ x r
  let B := (W.B i).panel W.ρ x r
  let X' := W.A.finiteTime x k s 6 X
  let B' := (W.B i).finiteTime x k s 6 B
  have hx : star X' = X' := W.A.finite_self (W.A.panel_self ..) _ _ _ _
  have hb : star B' = B' := (W.B i).finite_self ((W.B i).panel_self ..) _ _ _ _
  have hi' := hf.1.mono (by omega : 2*r+W.R ≤ 2*(4*r+W.R+W.R))
  have ho := (W.B i).panel_orbit W.ρ x hi'
  have hd := ho.blur_star ((W.B i).panel_self ..) s 6
  unfold M at hs hE
  have cutX := W.A.panel_cut (ρ:=W.ρ) hr (.inl rfl) hsp hs x
  have cutB := (W.B i).panel_cut (ρ:=W.ρ) hr hf.1 hsp hs x
  apply transfer_test W.A.K (W.B i).K hx hb hd hu he ht hm hq
  · exact cutX.trans (le_min_iff.mp hE).1
  · exact cutB.trans (le_min_iff.mp hE).2
  · exact hC.fourth_panel hc hp hr hr' hi' x
  have he' := hf.1.mono (show k+W.R ≤ 2*(4*r+W.R+W.R) by unfold k; omega)
  have hk : 2*r ≤ k+W.R := by unfold k; omega
  let S := W.A.loc x (k+W.R)
  let Z : S := ⟨_, W.A.loc_mono x hk (W.A.panel_mem W.ρ x)⟩
  let Y := W.sample x k s 6 Z
  have hy : (Y : Op W.plane.H) = X' := W.sample_plane x k s 6 Z
  have hz : W.glue i x (k+W.R) he' Y = B' := by
    unfold Y
    rw [W.sample_cyl]
    exact congrArg ((W.B i).finiteTime x k s 6) (W.glue_panel x hk he')
  have hx' : star (Y : Op W.plane.H) = Y := by rw [hy,hx]
  have ha := hi x (k+W.R) hf.2 he' ⟨_,meter_mem Y.property t⟩ (meter_le hx' t)
  rw [map_meter,hz] at ha
  change ‖meter (Y : Op W.plane.H) t W.A.K.Ω‖^2 ≤ u → _ at ha
  rw [hy] at ha
  exact ha

end World

namespace World

variable {W : World} {δ c l₀ C : ℝ} {l : Filter ℕ} {r : ℕ → ℕ}

lemma Bridge.pass (hd : W.Bridge δ) (hC : W.Compressed C) (hc : 0 ≤ C)
    (hl : l ≤ atTop) (hr : Tendsto r l atTop) (hp : 0 < c)
    (hf : ∀ᶠ i in l, W.fits δ i (r i) ∧ r i ≤ W.L i ∧
      Sheet.Slow W.R W.M (6*(c*W.L i)) (r i))
    (hq : Small l (fun i x => ‖W.A.K.blur (c*W.L i) 6 (W.A.panel W.ρ x (r i)) W.A.K.Ω‖)) :
    Small l (fun i x => W.detected i (r i) x c) := by
  intro ε he
  obtain ⟨t,ht,ht'⟩ := choose_small (f:=fun s => panelBound C c*s) (ε:=ε/2)
    (by fun_prop) (by rw [mul_zero]; positivity)
  obtain ⟨u,hu,h⟩ := hd ((ε*t/8)^2) (by positivity)
  have p : 0 < Real.sqrt u/t := by positivity
  have he' := ((Sheet.panelError_zero W.R W.M).comp hr).eventually
    (gt_mem_nhds (lt_min p (by positivity : 0 < ε/4)))
  filter_upwards [h.filter_mono hl,hf,hr.eventually (eventually_gt_atTop 0),he',
    hq _ p] with i hi hh hr' hx hq' x
  exact hi.transfer hh.1 hu he ht hp hh.2.2 hC hc ht'.le hr' hh.2.1 (le_of_lt hx) x (hq' x)

end World

variable {W : World} {δ c l₀ : ℝ} {l : Filter ℕ} {r : ℕ → ℕ}

/-- Uniform vanishing of filtered cylinder square charges with one radius and time scale throughout a tail. -/
theorem Rules.detected_small (Z : Rules W) (hd : W.Bridge δ)
    (hl : l ≤ atTop) (hr : Tendsto r l atTop) (hp : 0 < c) (ha : 0 < l₀)
    (hf : ∀ᶠ i in l, W.fits δ i (r i) ∧ r i ≤ W.L i ∧
      Sheet.Slow W.R W.M (6*(c*W.L i)) (r i))
    (hk : ∀ᶠ i in l, l₀*W.L i ≤ r i)
    (hz : Tendsto (fun i => W.A.indicatorZ W.ρ (W.L i)) l (𝓝 0)) :
    Small l (fun i x => W.detected i (r i) x c) := by
  obtain ⟨C,hc,hC⟩ := Z.toControl.compress_all
  obtain ⟨B,hb,hB⟩ := Z.toControl.plane_low
  apply hd.pass hC hc hl hr hp hf
  refine hB.quiet hb Z.homogeneous (W.growR.mono_left hl) ha ?_ hp hz
  filter_upwards [hf,hk] with i hi hk'
  exact ⟨hk',by exact_mod_cast hi.2.1⟩

end CylinderZ
