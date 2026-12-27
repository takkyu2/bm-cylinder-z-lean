module

public import CylinderZ.Strip

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

lemma period_mod {V : Type*} {f : ℤ → V} {L : ℕ}
    (h : ∀ i : ℤ, f (i+L) = f i) (i : ℤ) : f i = f (i % (L:ℤ)) := by
  have hp : Function.Periodic f L := h
  simpa only [Int.cast_id,mul_comm (i/(L:ℤ)),Int.emod_add_mul_ediv] using
    hp.int_mul (i/L) (i%L)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


namespace Sheet
variable {L R : ℕ} {J : ℝ} {A : Sheet H L R J} {j k u y : ℤ}
variable {r b : ℕ} {X Y : Op H}

lemma mod_lift (hL : 0 < L) (y : ℤ) : (y%(L:ℤ)).natAbs ≤ L := by
  have h : (0:ℤ) < L := by omega
  have h1 := Int.emod_nonneg y h.ne'
  have h2 := Int.emod_lt_of_pos y h
  omega

lemma Wrap.band_finite (P : A.Wrap) (hL : 0 < L) (j : ℤ) (r : ℕ) :
    FiniteDimensional ℂ (A.band j r) := by
  let S := cols j r ×ˢ cols 0 (L+R)
  have hsub : A.band j r ≤ patch A.n A.h R S := by
    apply StarAlgebra.adjoin_le
    rintro _ (⟨⟨k,y⟩,hk,rfl⟩|⟨⟨k,y⟩,hk,rfl⟩)
    · rw [period_mod (f:=fun u => A.n (k,u)) (P.nper k) y]
      apply patch_n
      exact Finset.mem_product.mpr ⟨hk,in_cols.mpr (by
        dsimp; have := mod_lift hL y; omega)⟩
    · rw [period_mod (f:=fun u => A.h (k,u)) (P.hper k) y]
      apply patch_h
      intro z hz
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hz
      have he : (z.1,y) ∈ box (k,y) R :=
        Finset.mem_product.mpr ⟨hx,in_cols.mpr (by simp)⟩
      apply Finset.mem_product.mpr
      have hz' := hk he
      refine ⟨hz',in_cols.mpr ?_⟩
      rw [in_cols] at hy
      have := mod_lift hL y
      dsimp at hy
      omega
  let _ := A.finite S
  exact FiniteDimensional.of_injective (StarSubalgebra.inclusion hsub).toAlgHom.toLinearMap
    (StarSubalgebra.inclusion_injective hsub)

lemma band_col (A : Sheet H L R J) (hk : k ∈ cols j r) : A.col k ∈ A.band j r :=
  (A.band j r).sum_mem fun _ _ => patch_n _ _ _ hk

lemma band_loc (A : Sheet H L R J) {x : Site} (h : (x.1-j).natAbs + b ≤ r) :
    A.loc x b ≤ A.band j r := by
  apply patch_mono
  intro y hy
  have hd := in_box.mp hy
  unfold distZ at hd
  exact in_cols.mpr (by omega)

lemma band_far (hx : X ∈ A.band j r) (hs : star X = X)
    (hy : Y ∈ A.band k b) (hd : r+b+2*R < (j-k).natAbs) : Commute X Y := by
  have hxy (x y : Site) (h1 : x.1 ∈ cols j r) (h2 : y.1 ∈ cols k b) :
      2*R < (x.1-y.1).natAbs := by
    rw [in_cols] at h1 h2; omega
  apply patch_comm hs _ _ hy
  · intro y hy'
    refine Commute.symm (patch_comm (A.nself y) (fun _ _ => A.separate _ _) ?_ hx)
    intro x h
    have := hxy x y (h (self_box x R)) hy'
    exact (A.outside_x (by omega)).symm
  · intro y h
    have h' := h (self_box y R)
    refine Commute.symm (patch_comm (A.hself y) ?_ ?_ hx)
    · intro x hx'
      have := hxy x y hx' h'
      exact A.outside_x (by omega)
    · intro x hx'
      have hh := hxy x y (hx' (self_box x R)) h'
      exact (A.range x y (hh.trans_le (le_max_left ..)) (.inr hh)).symm

lemma col_self (A : Sheet H L R J) (j : ℤ) : star (A.col j) = A.col j := by
  simp only [col,star_sum,A.nself]

lemma col_comm (A : Sheet H L R J) (j k : ℤ) : Commute (A.col j) (A.col k) :=
  commute_sum fun _ _ => (commute_sum (fun _ _ => A.separate ..)).symm

lemma band_outside_col (hy : Y ∈ A.band j r) (hk : k ∉ cols j r) : Commute (A.col k) Y := by
  apply patch_comm (A.col_self k) _ _ hy
  · exact fun x _ => (commute_sum (fun _ _ => A.separate ..)).symm
  · intro x hh
    have he : R < (x.1-k).natAbs := by
      by_contra! h
      exact hk (hh (show (k,x.2) ∈ box x R from Finset.mem_product.mpr
        ⟨in_cols.mpr (by omega),in_cols.mpr (by simp)⟩))
    exact (commute_sum (fun _ _ => A.outside_x he)).symm

end Sheet

end CylinderZ
