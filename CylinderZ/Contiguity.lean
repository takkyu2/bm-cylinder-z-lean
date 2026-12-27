module

public import CylinderZ.Match

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

namespace World
variable (W : World)

def Testing (i : ℕ) (δ u ε : ℝ) :=
  ∀ x (r : ℕ), 2*(r:ℝ)+1 ≤ δ * W.L i →
    ∀ (e : inside (W.L i) r) (X : W.A.loc x r), ‖X‖ ≤ 1 →
    ‖(X : Op W.plane.H) W.A.K.Ω‖^2 ≤ u →
    ‖W.glue i x r e X (W.B i).K.Ω‖^2 ≤ ε

def Bridge (δ : ℝ) := ∀ ε : ℝ, 0 < ε →
    ∃ u : ℝ, 0 < u ∧ ∀ᶠ i in atTop, W.Testing i δ u ε

variable {W} {δ ε : ℝ}

/-- All increasing subsequences in the movable-square contiguity hypothesis give
a single probability threshold on a whole tail, depending arbitrarily on the target. -/
lemma Contiguous.threshold (h : W.Contiguous δ) (he : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ ∀ᶠ i in atTop, ∀ e : Window W δ i, e.plane ≤ u → e.cylinder ≤ ε := by
  by_contra! hf
  have ex (n : ℕ) : ∃ i, n ≤ i ∧ ∃ e : Window W δ i,
      e.plane ≤ ((n:ℝ)+1)⁻¹ ∧ ε < e.cylinder :=
    frequently_atTop.mp (hf _ (by positivity)) n
  choose σ hσ h' using ex
  choose e hh using h'
  obtain ⟨φ,hφ,hs⟩ := strictMono_subseq_of_tendsto_atTop
    (show Tendsto σ atTop atTop from tendsto_atTop_mono hσ tendsto_id)
  have ht : Tendsto (fun n => (e n).plane) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
      (fun n => ((e n).effect W.A.K.Ω).1) (fun n => (hh n).1)
  have hp := h (σ ∘ φ) hs (fun n => e (φ n)) (ht.comp hφ.tendsto_atTop)
  obtain ⟨n,hn⟩ := (hp.eventually (gt_mem_nhds he)).exists
  exact (hh (φ n)).2.not_ge (le_of_lt hn)

lemma Contiguous.bridge (h : W.Contiguous δ) : W.Bridge δ := by
  intro ε he
  obtain ⟨u,hu,hh⟩ := h.threshold he
  refine ⟨u,hu,?_⟩
  filter_upwards [hh] with i hi x r hs e X hx htest
  have hnorm : ‖(X : Op W.plane.H)‖ ≤ 1 := hx
  let E : Window W δ i :=
    ⟨x,r,hs,e,star X * X,by
      change star (star (X : Op W.plane.H) * X) = star (X : Op W.plane.H) * X
      rw [star_mul,star_star],
      fun v => by
        change (⟪v,(star (X : Op W.plane.H) * X) v⟫_ℂ).re ∈ _
        rw [mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
        change ((↑‖(X : Op W.plane.H) v‖:ℂ)^2).re ∈ _
        rw [← Complex.ofReal_pow,Complex.ofReal_re]
        exact ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _)
          (((X : Op W.plane.H).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hnorm)) _⟩⟩
  have h1 : E.plane = ‖(X : Op W.plane.H) W.A.K.Ω‖^2 := ev_norm_sq _ _
  have h2 : E.cylinder = ‖W.glue i x r e X (W.B i).K.Ω‖^2 := by
    change ((W.B i).K.ev (W.glue i x r e (star X * X))).re = _
    rw [map_mul,map_star,ev_norm_sq]
  exact h2 ▸ hi E (h1.trans_le htest)

end World

variable {W : World}

lemma Rules.bridge (Z : Rules W) : ∃ δ : ℝ, 0 < δ ∧ W.Bridge δ := by
  obtain ⟨δ,hd,h⟩ := Z.contiguous
  exact ⟨δ,hd,h.bridge⟩

end CylinderZ
