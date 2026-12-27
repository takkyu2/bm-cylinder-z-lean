module

public import CylinderZ.Collar
public import CylinderZ.ChargeTime

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


namespace Sheet
variable {L R : ℕ} {J : ℝ} {A : Sheet H L R J} {j k u y : ℤ}
variable {r b : ℕ} {M T : ℝ}

def loss (L R r : ℕ) (M : ℝ) := 2*(cutError L R r M * r + edgeError L R r M)
lemma loss_nonneg (L R r : ℕ) (M : ℝ) : 0 ≤ loss L R r M := by
  have := cutError_nonneg L R r M
  have := edgeError_nonneg L R r M
  unfold loss
  positivity

/-- A single self-adjoint boundary correction works simultaneously at every
separation; its support and norm error do not depend on that separation. -/
theorem Collar.ends (h : A.Collar r b (6*T) M) (P : A.Wrap) (hr : 0 < r)
    (ht : 0 ≤ T) (ρ : ℝ) :
    ∃ B ∈ A.band 0 b, star B = B ∧ ∀ m : ℕ,
      ‖A.K.blur T 6 (A.blend ρ r m) - (A.charge ρ m + P.delta m B)‖ ≤ loss L R r M := by
  have _hf := P.band_finite (by have := h.thick; omega) 0 b
  obtain ⟨hc,g,hg,hgm,hgs,hgb⟩ := h.cut P
  obtain ⟨he,f,hf',hfm,hfs,hfb⟩ := h.edge hr
  let G := fun s => accum g s + f s
  have hG : Continuous G := (accum_cont hg).add hf'
  have h1 : ∀ s, G s ∈ A.band 0 b :=
    fun s => (A.band ..).add_mem (accum_mem hg hgm s) (hfm s)
  have h2 : ∀ s, star (G s) = G s := fun s => by
    rw [show G s = accum g s + f s from rfl,star_add,accum_self hg hgs,hfs]
  refine ⟨_,roll_mem hG h1 T 6 0,roll_self hG h2 _ _ _,?_⟩
  intro m
  have hs := accumulated_cont hc he
  have hr' : 6*T ≤ (r:ℝ) := by
    have hm := A.jpos.trans_le h.bound
    have hv := velocity_pos R hm
    have hh := h.slow
    unfold Slow at hh
    nlinarith [mul_nonneg hv.le ht]
  rw [P.blend_mean h.thick hr hc he,add_sub_add_left_eq_sub,← map_sub]
  unfold loss
  refine (P.delta_bound _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← roll_sub _ _ hs hG]
  apply roll_norm ht
  intro s hs'
  have hs'' : s ∈ Icc (0:ℝ) (6*T) := by simpa using hs'
  change ‖accum (fun u => A.K.τ u (A.cut 0)) s + A.K.τ s (A.edge r) -
    (accum g s + f s)‖ ≤ _
  rw [add_sub_add_comm]
  exact (norm_add_le ..).trans (add_le_add
    ((accum_bound hc hg hs'' (cutError_nonneg ..) hgb).trans
      (mul_le_mul_of_nonneg_left hr' (cutError_nonneg ..))) (hfb _ hs''))

end Sheet

end CylinderZ
