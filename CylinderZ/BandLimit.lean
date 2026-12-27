module

public import CylinderZ.Neutral

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {W : World}

/-- The gap to one is uniform on a tail. Neutrality of every generated
band operator follows from the conservation law at each anchor. -/
lemma Rules.bands_tail (Z : Rules W) : ∃ d a q : ℝ, 0 < d ∧ 4*d < a ∧ q < 1 ∧
    ∀ᶠ i in atTop, ∀ U ∈ (W.B i).band 0 ⌊d * W.L i⌋₊, U ∈ unitary _ →
      let V := (W.wrap i).move ⌊a * W.L i⌋₊ U
      let ω := (W.B i).K.ev
      ‖ω (U * star V) - ω U * ω (star V)‖ ≤ q := by
  obtain ⟨d,a,hd,ha,h⟩ := Z.bands
  obtain ⟨q,hq,hq'⟩ := EReal.exists_between_coe_real h
  refine ⟨d,a,q,hd,ha,EReal.coe_lt_coe_iff.mp (by simpa using hq'),?_⟩
  filter_upwards [eventually_lt_of_limsup_lt hq,W.grow.eventually (eventually_gt_atTop (2*W.R))]
    with i hi hL U hu hU
  dsimp only
  apply EReal.coe_le_coe_iff.mp
  refine le_trans ?_ hi.le
  unfold World.coherence
  dsimp only
  refine le_iSup_of_le ?_ ?_
  · exact ⟨U,hu,hU,(W.wrap i).band_neutral hL hu⟩
  · exact le_rfl

end CylinderZ
