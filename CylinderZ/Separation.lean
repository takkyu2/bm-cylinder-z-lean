module

public import CylinderZ.Near

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {X Y Z : Op H}

lemma ev_pair (K : Energy H) (X Y : Op H) :
    K.ev (star X * Y) = ⟪X K.Ω, Y K.Ω⟫_ℂ := by
  rw [Energy.ev,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

lemma ev_herm (K : Energy H) (X Y : Op H) (hx : star X = X) :
    K.ev (X * Y) = ⟪X K.Ω,Y K.Ω⟫_ℂ := by
  simpa only [hx] using ev_pair K X Y

lemma im_zero (K : Energy H) (hx : star X = X) (hy : star Y = Y) (h : Commute X Y) :
    (⟪X K.Ω,Y K.Ω⟫_ℂ).im = 0 := by
  have he : conj ⟪X K.Ω,Y K.Ω⟫_ℂ = ⟪X K.Ω,Y K.Ω⟫_ℂ := by
    rw [inner_conj_symm,← ev_herm K Y X hy,← h.eq,ev_herm K X Y hx]
  have hi := congrArg Complex.im he
  rw [Complex.conj_im] at hi
  linarith

lemma im_change (K : Energy H) (hx : star X = X) (hz : star Z = Z) (h : Commute X Z)
    (Y : Op H) :
    |(⟪X K.Ω,Y K.Ω⟫_ℂ).im| ≤ ‖X‖*‖Y-Z‖ := by
  have he := im_zero K hx hz h
  rw [← sub_zero (⟪X K.Ω,Y K.Ω⟫_ℂ).im,← he,← Complex.sub_im,← inner_sub_right,← sub_apply]
  exact (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm ..).trans
    (mul_le_mul (norm_Ω K X) (norm_Ω K _) (norm_nonneg _) (norm_nonneg _)))

lemma Energy.reverse (K : Energy H) (v w : H) (t : ℝ) :
    (⟪v,K.U t w⟫_ℂ).im = -(⟪w,K.U (-t) v⟫_ℂ).im := by
  rw [← Complex.conj_im,inner_conj_symm,← K.U_star,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]

lemma evolve_self {G : Op H} (hg : star G = -G) (hx : star X = X) (t : ℝ) :
    star (evolve G X t) = evolve G X t := by
  simp only [evolve,star_mul, NormedSpace.star_exp, star_smul,star_neg, hx,star_trivial,hg,
    neg_neg,mul_assoc]

namespace Sheet
variable {R r k : ℕ} {J M T t : ℝ} {x y : Site} (A : Sheet H 0 R J)

lemma loc_far (hx : X ∈ A.loc x k) (hs : star X = X) (hy : Y ∈ A.loc y r)
    (h : k+r+2*R < distZ x y) : Commute X Y := by
  have hh (a b : Site) (ha : a ∈ box x k) (hb : b ∈ box y r) : 2*R < distZ a b := by
    have h1 := in_box.mp ha
    have h2 := in_box.mp hb
    rw [distZ_comm] at h1
    have h3 := distZ_tri x b y
    have h4 := distZ_tri x a b
    omega
  apply patch_comm hs _ _ hy
  · intro b hb
    refine Commute.symm (patch_comm (A.nself b) (fun a _ => A.separate _ _) ?_ hx)
    intro a ha
    exact (A.outside a b (by have := hh a b (ha (self_box a R)) hb; omega) (.inl (.inl rfl))).symm
  · intro b hb
    have h0 := hb (self_box b R)
    refine Commute.symm (patch_comm (A.hself b) ?_ ?_ hx)
    · intro a ha
      apply A.outside b a _ (.inl (.inl rfl))
      rw [distZ_comm]
      have := hh a b ha h0
      omega
    · intro a ha
      exact (A.range a b (hh a b (ha (self_box a R)) h0) (.inl (.inl rfl))).symm

lemma im_forward (hx : X ∈ A.loc x k) (hs : star X = X) (hb : ‖X‖ ≤ M)
    (hy : Y ∈ A.loc y k) (hs' : star Y = Y) (hb' : ‖Y‖ ≤ M)
    (hm : J ≤ M) (hk : k ≤ r) (hd : k+(r+R)+2*R < distZ x y) (ht : 0 ≤ t) :
    |(⟪X A.K.Ω,A.K.U t (Y A.K.Ω)⟫_ℂ).im| ≤ M * err R k r M t := by
  have he := A.localize hy hm hb' hk (Or.inl rfl) ht
  have hf := evolves_mem (A.G_mem y r) (A.loc_mono y (by omega) hy) t
  rw [← A.K.τ_Ω]
  exact (im_change A.K hs (evolve_self (A.G_skew y r) hs' t)
    (A.loc_far hx hs hf hd) _).trans
      (mul_le_mul hb he (norm_nonneg _) (A.jpos.trans_le hm).le)

lemma im_far (hx : X ∈ A.loc x k) (hs : star X = X) (hb : ‖X‖ ≤ M)
    (hy : Y ∈ A.loc y k) (hs' : star Y = Y) (hb' : ‖Y‖ ≤ M)
    (hm : J ≤ M) (hk : k ≤ r) (hd : k+(r+R)+2*R < distZ x y)
    (ht : |t| ≤ T) :
    |(⟪X A.K.Ω,A.K.U t (Y A.K.Ω)⟫_ℂ).im| ≤ M * err R k r M T := by
  have h := A.jpos.trans_le hm
  rcases le_total 0 t with ht'|ht'
  · exact (A.im_forward hx hs hb hy hs' hb' hm hk hd ht').trans
      (mul_le_mul_of_nonneg_left (err_mono _ _ _ h ht' ((le_abs_self _).trans ht)) h.le)
  rw [A.K.reverse,abs_neg]
  rw [distZ_comm] at hd
  exact (A.im_forward hy hs' hb' hx hs hb hm hk hd (neg_nonneg.mpr ht')).trans
    (mul_le_mul_of_nonneg_left (err_mono _ _ _ h (neg_nonneg.mpr ht') ((neg_le_abs _).trans ht)) h.le)

end Sheet

end CylinderZ
