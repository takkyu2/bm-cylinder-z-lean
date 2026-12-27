module

public import CylinderZ.Move
public import CylinderZ.SpecOps

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Sheet

variable {L R r k : ℕ} {x y z : Site} {J : ℝ} (A : Sheet H L R J)

variable {B : Op H} {t M : ℝ}

def countZ (R : ℕ) := ((2*(2*R)+1:ℕ):ℝ)^2
def velocity (R : ℕ) (M : ℝ) := speed M (countZ R) (↑(2*R:ℕ))

lemma countZ_pos (R : ℕ) : 0 < countZ R := by unfold countZ; positivity
lemma velocity_pos (R : ℕ) (hm : 0 < M) : 0 < velocity R M := by
  have hc := countZ_pos R
  unfold velocity speed
  positivity

def G (x : Site) (r : ℕ) := Complex.I • A.block x r

lemma G_mem (x : Site) (r : ℕ) : A.G x r ∈ A.loc x (r+R) :=
  (A.loc x _).smul_mem (A.block_mem x r) _

lemma G_skew (x : Site) (r : ℕ) : star (A.G x r) = -A.G x r :=
  iskew (A.block_self x r)

lemma term_cone (hb : B ∈ A.loc x k) (hm : J ≤ M) (hn : ‖B‖ ≤ M) (hk : k ≤ r)
    (hi : inside L (2*(r+R+R))) (hy : y ∈ box x (r+R+R)) (ht : 0 ≤ t) :
    ‖bracket (Complex.I • A.h y) (evolve (A.G x r) B t)‖ ≤
      2*M^2 * Real.exp (velocity R M * t - ((distZ y x:ℝ) - (k+2*R:ℕ))) := by
  let W := box x (r+R+R)
  let P := (box x r).subtype (fun i => i ∈ W)
  let X (i : ↥W) := Complex.I • A.h i.val
  let N (i : ↥W) := P.filter (fun j => distZ j.val i.val ≤ 2*R)
  let d (i : ↥W) := (distZ i.val x:ℝ) - (k+2*R:ℕ)
  have hr (i : ↥W) := in_box.mp i.property
  have hs : ShortRange X B P N d M (countZ R) (↑(2*R:ℕ)) := by
    refine ⟨hn,fun i => ⟨iskew (A.hself _),?_,?_,Finset.filter_subset _ _,?_,?_,?_⟩⟩
    · unfold X
      rw [norm_smul,Complex.norm_I,one_mul]
      exact (A.hbound _).trans hm
    · intro h
      have he : k+2*R < distZ i.val x := by exact_mod_cast (sub_pos.mp h)
      exact ((far_term hb he (hi.mono (by have := hr i; omega))).smul_left _).eq
    · have hsub : (N i).map (Function.Embedding.subtype (fun a => a ∈ W)) ⊆ box i.val (2*R) := by
        intro a ha
        obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp ha
        exact in_box.mpr (Finset.mem_filter.mp hp).2
      have h := Finset.card_le_card hsub
      rw [Finset.card_map,box_card] at h
      unfold countZ
      exact_mod_cast h
    · intro j hj hj'
      have h : 2*R < distZ j.val i.val :=
        lt_of_not_ge fun hh => hj' (Finset.mem_filter.mpr ⟨hj,hh⟩)
      have he := distZ_tri j.val x i.val
      rw [distZ_comm x i.val] at he
      have hi' : inside L (distZ j.val i.val) := hi.mono (by
        have := hr j; have := hr i; omega)
      exact (((A.range _ _ h (.inl hi')).symm.smul_left _).smul_right _).eq
    · intro j hj
      have hh := (Finset.mem_filter.mp hj).2
      rw [distZ_comm] at hh
      have hl : distZ i.val x ≤ distZ j.val x + 2*R :=
        (distZ_tri _ j.val _).trans ((Nat.add_le_add_right hh _).trans_eq (Nat.add_comm ..))
      have ha : (distZ i.val x:ℝ) ≤ distZ j.val x + (↑(2*R:ℕ):ℝ) := by exact_mod_cast hl
      unfold d
      linarith
  have eq : (∑ i ∈ P, X i) = A.G x r := by
    unfold G block hamiltonian P X
    rw [Finset.sum_subtype_of_mem (fun y => Complex.I • A.h y)
      (fun i h => show i ∈ W from box_mono x (by omega) h), Finset.smul_sum]
  have h := hs.cone (A.jpos.trans_le hm) (countZ_pos _) ht ⟨y,hy⟩
  rw [eq] at h
  exact h.trans (mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity))
end Sheet

end CylinderZ
