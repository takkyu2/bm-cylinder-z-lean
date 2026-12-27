module

public import CylinderZ.LocalCone

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Sheet

variable {L R r k : ℕ} {x y z : Site} {J : ℝ} (A : Sheet H L R J)

variable {B : Op H} {t M : ℝ}

lemma orbit (hi : inside L (k+R)) (hb : B ∈ A.loc x k) : A.K.Orbit B :=
  Energy.orbit_of_start (A.generate x k hi _ hb)

def err (R k r : ℕ) (M t : ℝ) :=
  (2*((r+R+R:ℕ):ℝ)+1)^2 *
    (2*M^2 * Real.exp (velocity R M * t - ((r:ℝ) - (k+2*R:ℕ)))) * t

lemma err_nonneg (R k r : ℕ) (M : ℝ) (ht : 0 ≤ t) : 0 ≤ err R k r M t := by
  unfold err; positivity

lemma err_mono (R k r : ℕ) (hm : 0 < M) {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    err R k r M s ≤ err R k r M t := by
  have := velocity_pos R hm
  unfold err
  gcongr

lemma localize (hb : B ∈ A.loc x k) (hm : J ≤ M) (hn : ‖B‖ ≤ M) (hk : k ≤ r)
    (hi : inside L (2*(r+R+R))) (ht : 0 ≤ t) :
    ‖A.K.τ t B - evolve (A.G x r) B t‖ ≤ err R k r M t := by
  apply A.K.localized ht
  intro s hs
  let Y := evolve (A.G x r) B s
  have hy : Y ∈ A.loc x (r+R) := evolves_mem (A.G_mem x r)
    (A.loc_mono x (by omega) hb) s
  have hd := hi.mono (by omega : r+R+R ≤ 2*(r+R+R))
  refine ⟨_, A.generate x (r+R) hd _ hy, A.orbit hd (comm_mem (A.G_mem x r) hy),?_⟩
  let W := box x (r+R+R) \ box x r
  let X := fun z => Complex.I • A.h z
  have he : A.G x (r+R+R) = A.G x r + ∑ z ∈ W, X z := by
    unfold W X G block hamiltonian
    rw [← Finset.smul_sum,← smul_add, add_comm (∑ y ∈ box x r, A.h y),
      Finset.sum_sdiff (box_mono x (by omega))]
  change ‖bracket (A.G x r) Y - bracket (A.G x (r+R+R)) Y‖ ≤ _
  rw [he,show bracket (A.G x r + ∑ z ∈ W, X z) Y =
    bracket (A.G x r) Y + bracket (∑ z ∈ W, X z) Y by
      unfold bracket; noncomm_ring,
    sub_add_cancel_left, norm_neg, bracket_sum]
  apply (norm_sum_le W _).trans
  let c := 2*M^2 * Real.exp (velocity R M * t - ((r:ℝ) - (k+2*R:ℕ)))
  calc
    _ ≤ ∑ _z ∈ W, c := by
      refine Finset.sum_le_sum fun z hz => ?_
      obtain ⟨hz1,hz2⟩ := Finset.mem_sdiff.mp hz
      have hh : (r:ℝ) ≤ distZ z x := by
        exact_mod_cast (lt_of_not_ge fun h => hz2 (in_box.mpr h)).le
      refine (A.term_cone hb hm hn hk hi hz1 hs.1).trans ?_
      have hv := velocity_pos R (A.jpos.trans_le hm)
      unfold c
      gcongr
      exact hs.2
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,← box_card_real]
      have hh := Finset.card_le_card (show W ⊆ box x (r+R+R) from Finset.sdiff_subset)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by unfold c; positivity)

def finiteTime (A : Sheet H L R J) (x : Site) (r : ℕ) (T : ℝ) (n : ℕ) (X : Op H) :=
  roll T n (evolve (A.G x r) X) 0

lemma localize_mean {T : ℝ} (hb : B ∈ A.loc x k) (hm : J ≤ M) (hn : ‖B‖ ≤ M)
    (hk : k ≤ r) (hi : inside L (2*(r+R+R))) (ht : 0 ≤ T) (n : ℕ) :
    ‖A.K.blur T n B - A.finiteTime x r T n B‖ ≤ err R k r M (n*T) := by
  rw [Energy.blur,finiteTime,← roll_sub T n (A.orbit (hi.mono (by omega)) hb) (evo_cont ..)]
  refine roll_norm ht n 0 fun s hs => ?_
  exact (A.localize hb hm hn hk hi hs.1).trans
    (err_mono R k r (A.jpos.trans_le hm) hs.1 (by simpa using hs.2))

end Sheet

end CylinderZ
