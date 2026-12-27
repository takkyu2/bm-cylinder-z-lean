module

public import CylinderZ.Statement
public import CylinderZ.Dynamics

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {L R r k : ℕ} {x y z : Site} {J : ℝ}

@[simp] lemma distZ_self (x : Site) : distZ x x = 0 := by simp [distZ]
lemma distZ_comm (x y : Site) : distZ x y = distZ y x := by unfold distZ; omega
lemma distZ_tri (x y z : Site) : distZ x z ≤ distZ x y + distZ y z := by
  unfold distZ; omega

@[simp] lemma in_cols {i j : ℤ} : i ∈ cols j r ↔ (i-j).natAbs ≤ r := by
  rw [cols,Finset.mem_Icc]; omega

lemma in_box : y ∈ box x r ↔ distZ y x ≤ r := by
  rw [box,Finset.mem_product,in_cols,in_cols,distZ,max_le_iff]

@[simp] lemma self_box (x : Site) (r : ℕ) : x ∈ box x r := in_box.mpr (by simp)
lemma box_mono (x : Site) (h : r ≤ k) : box x r ⊆ box x k :=
  fun _ hy => in_box.mpr ((in_box.mp hy).trans h)
lemma nested (hy : y ∈ box x r) : box y R ⊆ box x (r+R) := by
  intro z hz
  exact in_box.mpr ((distZ_tri z y x).trans
    ((Nat.add_le_add (in_box.mp hz) (in_box.mp hy)).trans_eq (Nat.add_comm ..)))

@[simp] lemma cols_card (j : ℤ) (r : ℕ) : (cols j r).card = 2*r+1 := by
  rw [cols,Int.card_Icc]; omega
@[simp] lemma box_card (x : Site) (r : ℕ) : (box x r).card = (2*r+1)^2 := by
  rw [box,Finset.card_product,cols_card,cols_card,sq]

lemma box_card_real (x : Site) (r : ℕ) : ((box x r).card:ℝ) = (2*r+1)^2 := by
  rw [box_card]; push_cast; rfl

lemma inside.mono (h : inside L r) (hk : k ≤ r) : inside L k := by unfold inside at *; omega

lemma patch_n {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (n h : Site → Op H) (R : ℕ) {S : Set Site} (hx : x ∈ S) :
    n x ∈ patch n h R S :=
  StarAlgebra.subset_adjoin ℂ _ (Or.inl ⟨x,hx,rfl⟩)

lemma patch_h {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (n h : Site → Op H) {S : Set Site} (hx : (↑(box x R) : Set Site) ⊆ S) :
    h x ∈ patch n h R S :=
  StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨x,hx,rfl⟩)

lemma patch_mono {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (n h : Site → Op H) (R : ℕ) {S T : Set Site} (he : S ⊆ T) : patch n h R S ≤ patch n h R T := by
  apply StarAlgebra.adjoin_mono
  rintro _ (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
  · exact Or.inl ⟨x,he hx,rfl⟩
  · exact Or.inr ⟨x,hx.trans he,rfl⟩

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Sheet

variable {L R r k : ℕ} {x y z : Site} {J : ℝ} (A : Sheet H L R J)

include A in
lemma jpos : 0 < J := zero_lt_one.trans_le A.positive

instance locFinite (x : Site) (r : ℕ) : FiniteDimensional ℂ (A.loc x r) :=
  A.finite _

lemma charge_mem (hy : y ∈ box x r) : A.n y ∈ A.loc x r := patch_n _ _ _ hy

lemma density_mem (ρ : ℝ) (hy : y ∈ box x r) : A.density ρ y ∈ A.loc x r :=
  (A.loc x r).sub_mem (A.charge_mem hy) ((A.loc x r).smul_mem (A.loc x r).one_mem _)

lemma term_mem (hy : y ∈ box x r) : A.h y ∈ A.loc x (r+R) :=
  patch_h A.n A.h (Finset.coe_subset.mpr (nested hy))

lemma block_mem (x : Site) (r : ℕ) : A.block x r ∈ A.loc x (r+R) :=
  (A.loc x (r+R)).sum_mem fun _ hy => A.term_mem hy

lemma block_self (x : Site) (r : ℕ) : star (A.block x r) = A.block x r := by
  simp [block,hamiltonian,star_sum,A.hself]

lemma density_self (ρ : ℝ) (x : Site) : star (A.density ρ x) = A.density ρ x := by
  simp [density,A.nself]

lemma density_bound (ρ : ℝ) (x : Site) : ‖A.density ρ x‖ ≤ J+|ρ| := by
  refine (norm_sub_le ..).trans (add_le_add (A.nbound x) ?_)
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  let : Nontrivial H := ⟨A.K.Ω,0, fun h => by
    have h' := A.K.unit
    rw [h,norm_zero] at h'
    exact zero_ne_one h'⟩
  simp

end Sheet

end CylinderZ
