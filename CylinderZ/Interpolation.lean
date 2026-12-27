module

public import CylinderZ.Contradiction
public import CylinderZ.Upper

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

namespace World

/-- First upcrossing *after* the start of the good tail.
No monotonicity of the sequence is necessary. -/
lemma cross (W : World) {N : ℕ} {b T : ℝ} (hb : 1 ≤ b)
    (hh : ∀ i, (W.L (i+1):ℝ) ≤ b * W.L i) (ht : (W.L N:ℝ) < T) :
    ∃ i, N ≤ i ∧ T ≤ (W.L i:ℝ) ∧ (W.L i:ℝ) ≤ b*T := by
  classical
  have hex : ∃ i, N ≤ i ∧ T ≤ (W.L i:ℝ) :=
    ((eventually_ge_atTop N).and (W.growR.eventually (eventually_ge_atTop T))).exists
  let i := Nat.find hex
  obtain ⟨hi,hi'⟩ := Nat.find_spec hex
  change N ≤ i at hi
  change T ≤ (W.L i:ℝ) at hi'
  have hni : N < i := hi.lt_of_ne (fun e => ht.not_ge (e.symm ▸ hi'))
  refine ⟨i,hi,hi',?_⟩
  have hn : (W.L (i-1):ℝ) < T :=
    lt_of_not_ge fun h => Nat.find_min hex (show i-1 < i by omega) ⟨by omega,h⟩
  have h := hh (i-1)
  rw [Nat.sub_add_cancel (by omega)] at h
  exact h.trans (mul_le_mul_of_nonneg_left hn.le (zero_le_one.trans hb))

end World

variable {W : World}

theorem Rules.all_times (Z : Rules W) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ T in atTop, a ≤ W.A.indicatorZ W.ρ T := by
  obtain ⟨b,hb,hh⟩ := W.ratios
  obtain ⟨c,hc,h⟩ := Z.on_sizes
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have hb' := zero_lt_one.trans_le hb
  refine ⟨c/b,div_pos hc hb',?_⟩
  filter_upwards [eventually_gt_atTop (W.L N:ℝ)] with T ht
  obtain ⟨i,hi,hl,hu⟩ := W.cross hb hh ht
  have hp := (W.Lpos N).trans ht
  have hu' := Z.homogeneous
  rw [div_le_iff₀ hb',mul_comm _ b]
  apply (hN i hi).trans
  unfold Sheet.indicatorZ
  rw [← mul_assoc]
  exact mul_le_mul hu (add_le_add (hu'.anti hp hl _) (hu'.anti hp hl _))
    (add_nonneg (hu'.positive (W.Lpos i) _) (hu'.positive (W.Lpos i) _)) (by positivity)

theorem Rules.trace_bounds (Z : Rules W) : LinearBounds (traceF (W.A.F W.ρ)) := by
  obtain ⟨a,ha,h⟩ := Z.all_times
  obtain ⟨C,hc,hC⟩ := Z.toControl.plane_low
  obtain ⟨b,hb,hx⟩ := hC.upper hc Z.homogeneous axis
  obtain ⟨d,hd,hy⟩ := hC.upper hc Z.homogeneous north
  refine ⟨a,b+d,ha,add_pos hb hd,?_⟩
  filter_upwards [self_mem_nhdsWithin,tendsto_inv_nhdsGT_zero.eventually h,
    tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop (1:ℝ))] with ν hν hlo ht
  have hp : 0 < ν := hν
  rw [mul_comm a,mul_comm (b+d),← le_inv_mul_iff₀ hp,← inv_mul_le_iff₀ hp]
  refine ⟨hlo,?_⟩
  rw [traceF,mul_add]
  exact add_le_add (hx _ ht) (hy _ ht)

/- Adapted from Holsm/PeierlsKernel.lean in takkyu2/holsm-counting-lean (Apache-2.0).
Only the real/extended-real conversion is used. -/
variable {F : ℝ → Direction → ℝ}

lemma bm4_iff : BM4 F ↔ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ v : Direction, v = axis ∨ v = north →
      a*r ≤ F r v ∧ F r v ≤ b*r := by
  constructor
  · intro h
    have bound (v : Direction) (hv : v = axis ∨ v = north) :
        ∃ a b : ℝ, 0 < a ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, a*r ≤ F r v ∧ F r v ≤ b*r := by
      obtain ⟨hl,hu⟩ := h v hv
      obtain ⟨a,ha,ha'⟩ := EReal.exists_between_coe_real hl
      obtain ⟨b,hb,_⟩ := EReal.exists_between_coe_real hu
      refine ⟨a,b,EReal.coe_pos.mp ha,?_⟩
      filter_upwards [self_mem_nhdsWithin, eventually_lt_of_lt_liminf ha',
        eventually_lt_of_limsup_lt hb] with r hr h₁ h₂
      exact ⟨((lt_div_iff₀ hr).mp (EReal.coe_lt_coe_iff.mp h₁)).le,
        ((div_lt_iff₀ hr).mp (EReal.coe_lt_coe_iff.mp h₂)).le⟩
    obtain ⟨a,b,ha,h₁⟩ := bound axis (.inl rfl)
    obtain ⟨c,d,hc,h₂⟩ := bound north (.inr rfl)
    refine ⟨min a c,max 1 (max b d),lt_min ha hc,lt_max_of_lt_left zero_lt_one,?_⟩
    filter_upwards [self_mem_nhdsWithin,h₁,h₂] with r hr hr₁ hr₂ v hv
    have hr' : 0 < r := hr
    rcases hv with rfl|rfl
    · exact ⟨(mul_le_mul_of_nonneg_right (min_le_left ..) hr'.le).trans hr₁.1,
        hr₁.2.trans (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) hr'.le)⟩
    · exact ⟨(mul_le_mul_of_nonneg_right (min_le_right ..) hr'.le).trans hr₂.1,
        hr₂.2.trans (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) hr'.le)⟩
  · rintro ⟨a,b,ha,_,h⟩ v hv
    constructor
    · refine (EReal.coe_pos.mpr ha).trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
      filter_upwards [self_mem_nhdsWithin,h] with r hr hh
      exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hr).mpr (hh v hv).1)
    · refine lt_of_le_of_lt ?_ (EReal.coe_lt_top b)
      refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [self_mem_nhdsWithin,h] with r hr hh
      exact EReal.coe_le_coe_iff.mpr ((div_le_iff₀ hr).mpr (hh v hv).2)

theorem LinearBounds.axes (h : LinearBounds (traceF F)) (he : EqualAxes F) :
    (∀ u, u = axis ∨ u = north → LinearBounds (fun ν => F ν u)) ∧ BM4 F := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  have hp : ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ u, u = axis ∨ u = north →
      a/2*ν ≤ F ν u ∧ F ν u ≤ b/2*ν := by
    filter_upwards [self_mem_nhdsWithin,h] with ν hν hh u hu
    unfold traceF at hh
    rcases hu with rfl|rfl <;> constructor <;> linarith [he ν hν]
  exact ⟨fun u hu => ⟨a/2,b/2,by positivity,by positivity,hp.mono fun _ h' => h' u hu⟩,
    bm4_iff.mpr ⟨a/2,b/2,by positivity,by positivity,hp⟩⟩

end CylinderZ
