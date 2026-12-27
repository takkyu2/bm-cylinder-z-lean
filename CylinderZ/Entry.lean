module

public import CylinderZ.Coupling

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Sheet

variable {R : ℕ} {J ρ T C : ℝ} {x y : Site} {A : Sheet H 0 R J}
variable {ν : ℝ} {z w : Site} {X Y : Op H} {S D : Finset Site}

lemma flow_zero (h : Commute (A.h z) X) : A.flow z X = 0 :=
  comm_zero (h.smul_right _)

lemma coupling_zero_right (h : Commute (A.h w) Y) :
    A.coupling ν z w X Y = 0 := by
  simp [coupling,flow_zero h,bracket,Energy.ev,Energy.mixed]

lemma coupling_zero_left (h : Commute (A.h z) X) (h' : Commute X Y) :
    A.coupling ν z w X Y = 0 := by
  rw [coupling,flow_zero h]
  simp only [Energy.mixed,zero_apply,inner_zero_left,Complex.zero_re,sub_zero]
  split_ifs with ha
  · subst w
    have h1 := h.symm
    have h2 := h'.smul_right (-Complex.I)
    have hx : Commute X (A.flow z Y) := (h1.mul_right h2).sub_right (h2.mul_right h1)
    simp [comm_zero (hx.smul_left Complex.I),Energy.ev]
  · rfl

lemma neutral_left (A : Sheet H 0 R J) (ν : ℝ) (z w y : Site) :
    ∑ x ∈ box z R, A.entry ν z w x y = 0 := by
  unfold entry
  rw [← A.coupling_sum_left]
  exact coupling_zero_left (A.conserve z) (commute_sum fun _ _ => A.separate ..).symm

lemma neutral_right (A : Sheet H 0 R J) (ν : ℝ) (z w x : Site) :
    ∑ y ∈ box w R, A.entry ν z w x y = 0 := by
  unfold entry
  rw [← A.coupling_sum_right]
  exact coupling_zero_right (A.conserve w)

lemma away (A : Sheet H 0 R J) (h : x ∉ box z R) : Commute (A.h z) (A.n x) := by
  rw [in_box,distZ_comm] at h
  exact A.outside z x (lt_of_not_ge h) (.inl (.inl rfl))

lemma entry_left (h : x ∉ box z R) : A.entry ν z w x y = 0 :=
  coupling_zero_left (A.away h) (A.separate ..)

lemma entry_right (h : y ∉ box w R) : A.entry ν z w x y = 0 :=
  coupling_zero_right (A.away h)

def blockMoment (A : Sheet H 0 R J) (ν : ℝ) (u : Direction) (D : Finset Site) (z w : Site) :=
  ∑ x ∈ D, ∑ y ∈ D, -(dotZ u (y-x))^2/2 * A.entry ν z w x y

lemma moment_trim (A : Sheet H 0 R J) (ν : ℝ) (u : Direction) (D : Finset Site) (z w : Site) :
    A.blockMoment ν u D z w = ∑ x ∈ box z R ∩ D, ∑ y ∈ box w R ∩ D,
      -(dotZ u (y-x))^2/2 * A.entry ν z w x y := by
  unfold blockMoment
  symm
  refine Eq.trans (b:=∑ x ∈ box z R ∩ D, ∑ y ∈ D, -(dotZ u (y-x))^2/2 * A.entry ν z w x y)
    (Finset.sum_congr rfl fun x _ => Finset.sum_subset Finset.inter_subset_right ?_)
    (Finset.sum_subset Finset.inter_subset_right ?_)
  · intro y hy hy'
    rw [entry_right (fun h => hy' (Finset.mem_inter.mpr ⟨h,hy⟩)),mul_zero]
  intro x hx hx'
  exact Finset.sum_eq_zero fun y _ => by
    rw [entry_left (fun h => hx' (Finset.mem_inter.mpr ⟨h,hx⟩)),mul_zero]

end Sheet

end CylinderZ
