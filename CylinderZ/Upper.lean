module

public import CylinderZ.Weigh
public import CylinderZ.Moments

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

lemma halve_bound (F : ℝ → ℝ) {C : ℝ}
    (h1 : ∀ t : ℝ, 1 ≤ t → t ≤ 4 → t*F t ≤ C)
    (h2 : ∀ t : ℝ, 4 ≤ t → t*F t ≤ C/3 + (2/3)*(t/2 * F (t/2))) :
    ∀ t : ℝ, 1 ≤ t → t*F t ≤ C := by
  suffices ∀ n : ℕ, ∀ t : ℝ, 1 ≤ t → t ≤ n → t*F t ≤ C by
    exact fun t ht => this ⌈t⌉₊ t ht (Nat.le_ceil t)
  intro n
  induction n with
  | zero => intro t h h'; norm_num at h'; linarith
  | succ n ih =>
    intro t ht ht'
    rw [Nat.cast_succ] at ht'
    rcases le_total t 4 with h|h
    · exact h1 t ht h
    · have hh := ih (t/2) (by linarith) (by linarith)
      linarith [h2 t h]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Sheet

variable {R : ℕ} {J ρ T C : ℝ} {x y : Site} {A : Sheet H 0 R J}

lemma Low.short_upper (hl : A.Low ρ C) (hc : 0 ≤ C) (u : Direction) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 1 ≤ t → A.slope ρ (lamp t) u ≤ B/t := by
  obtain ⟨B,hb,h⟩ := hl.moments hc 2 le_rfl
  have hm : 0 ≤ mag u := sq_nonneg _
  refine ⟨mag u * B,mul_nonneg hm hb,?_⟩
  intro t ht
  have ht' : 0 < t := zero_lt_one.trans_le ht
  exact (le_abs_self _).trans (((A.corr_rapid ρ ht' (fence_lamp ht')).moment_bound u).trans
    ((mul_le_mul_of_nonneg_left (h t ht) hm).trans_eq (by field_simp)))

theorem Low.upper (hl : A.Low ρ C) (hc : 0 ≤ C) (hu : A.Uniform ρ) (u : Direction) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 1 ≤ t → t*A.slope ρ (ward t) u ≤ B := by
  obtain ⟨b,hb,h⟩ := hl.short_upper hc u
  let F := fun t => A.slope ρ (ward t) u
  have hn : 0 ≤ F 1 := hu.positive one_pos u
  let B := 1 + 4*F 1 + 768*b
  have hp : 0 < B := by unfold B; positivity
  refine ⟨B,hp,halve_bound F ?_ ?_⟩
  · intro t h1 h4
    have hf : F t ≤ F 1 := hu.anti one_pos h1 u
    unfold B
    linarith [mul_le_mul_of_nonneg_left hf (zero_le_one.trans h1),
      mul_le_mul_of_nonneg_right h4 hn]
  intro t h4
  have ht : 0 < t := by linarith
  have he := (hu.recur ht u).trans (add_le_add
    (mul_le_mul_of_nonneg_left (h (t/4) (by linarith)) (by norm_num)) le_rfl)
  have hd := mul_le_mul_of_nonneg_left he ht.le
  rw [mul_add,mul_left_comm t, show t*(b/(t/4)) = 4*b by field_simp] at hd
  change _ ≤ 64*(4*b) + t * (1/3 * F (t/2)) at hd
  change t*F t ≤ _ at hd
  unfold B
  linarith

theorem Low.bm3 (hl : A.Low ρ C) (hc : 0 ≤ C) (hu : A.Uniform ρ) : BM3 (A.F ρ) := by
  intro u
  obtain ⟨B,hb,h⟩ := hl.upper hc hu u
  have ht : Tendsto (fun ν : ℝ => ν) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h0 : Tendsto (fun ν : ℝ => ν * B) (𝓝[>] 0) (𝓝 0) := by simpa using ht.mul_const B
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
  · filter_upwards [self_mem_nhdsWithin] with ν hν
    exact hu.positive (inv_pos.mpr hν) u
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds one_pos)] with ν hν h'
  have hp : 0 < ν := hν
  exact (inv_mul_le_iff₀ hp).mp (h ν⁻¹ (one_le_inv₀ hp |>.mpr (le_of_lt h')))

end Sheet

end CylinderZ
