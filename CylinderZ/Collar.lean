module

public import CylinderZ.Accum

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


namespace Sheet
variable {L R : ℕ} {J : ℝ} {A : Sheet H L R J} {j k u y : ℤ}
variable {r b : ℕ} {t M : ℝ}

def cutError (L R r : ℕ) (M : ℝ) :=
  ((2*R+1:ℕ):ℝ) * (((2*R+1:ℕ):ℝ) * ((L:ℝ) * (((2*R+1:ℕ):ℝ) * residue R M r)))
def edgeError (L R r : ℕ) (M : ℝ) := (2*(r:ℝ))*((L:ℝ) * residue R M r)

lemma cutError_nonneg (L R r : ℕ) (M : ℝ) : 0 ≤ cutError L R r M := by
  have := residue_nonneg R M r
  unfold cutError
  positivity

lemma edgeError_nonneg (L R r : ℕ) (M : ℝ) : 0 ≤ edgeError L R r M := by
  have := residue_nonneg R M r
  unfold edgeError
  positivity

lemma atom_mem (A : Sheet H L R J) {x y : Site} (hy : y ∈ box x R) :
    A.atom x y ∈ A.loc x R := by
  have hx := A.term_mem (self_box x 0)
  rw [zero_add] at hx
  exact comm_mem ((A.loc x R).smul_mem hx _) (A.charge_mem hy)

lemma atom_bound (A : Sheet H L R J) (x y : Site) : ‖A.atom x y‖ ≤ 2*J^2 := by
  have h : ‖Complex.I • A.h x‖ ≤ J := by
    rw [norm_smul,Complex.norm_I,one_mul]; exact A.hbound x
  unfold atom bracket
  apply (norm_sub_le ..).trans
  rw [show 2*J^2 = J*J+J*J by ring]
  exact add_le_add ((norm_mul_le ..).trans (mul_le_mul h (A.nbound y) (norm_nonneg _) A.jpos.le))
    ((norm_mul_le ..).trans (mul_le_mul (A.nbound y) h (norm_nonneg _) A.jpos.le))

lemma atom_self (A : Sheet H L R J) (x y : Site) : star (A.atom x y) = A.atom x y := by
  rw [atom,bracket,star_sub,star_mul,star_mul,A.nself,iskew (A.hself _),mul_neg,neg_mul,neg_sub_neg]

/-- Small fixed supports suffice even when tracking a wrapping operator. -/
structure Collar (A : Sheet H L R J) (r b : ℕ) (t M : ℝ) : Prop where
  pos : 0 ≤ t
  bound : J ≤ M
  comm : 2*J^2 ≤ M
  slow : Slow R M t r
  room : inside L (2*(4*r+R+R))
  core : R ≤ r
  band : 6*r+R ≤ b
  thick : 2*R < L

lemma Collar.atom (h : A.Collar r b t M) (hj : j ∈ cols 0 R)
    (hk : k ∈ cols j R) (hy : y ∈ cols u R) :
    A.Tracked b t (A.atom (j,u) (k,y)) (residue R M r) := by
  have h1 := h.core
  have h2 := h.band
  rw [in_cols] at hj
  exact track_local (A.atom_mem (Finset.mem_product.mpr ⟨hk,hy⟩)) (A.atom_self ..)
    ((A.atom_bound ..).trans h.comm) h.bound (by omega) h.room (by dsimp; omega) h.pos h.slow

lemma Collar.cut (h : A.Collar r b t M) (P : A.Wrap) :
    A.Tracked b t (A.cut 0) (cutError L R r M) := by
  have he (i : ℤ) : ((cols i R).card:ℝ) = ((2*R+1:ℕ):ℝ) := by rw [cols_card]
  have ha (j : ℤ) (hj : j ∈ cols 0 R) (k : ℤ) (hk : k ∈ cols j R) :
      A.Tracked b t (if (0:ℤ) < k then A.flux j k else 0)
        ((L:ℝ) * (((2*R+1:ℕ):ℝ) * residue R M r)) := by
    split
    · rw [P.column_flux h.thick,show (L:ℝ) = ((Finset.range L).card:ℝ) by simp]
      refine Tracked.count fun u _ => ?_
      rw [← he u]
      exact Tracked.count fun y hy => h.atom hj hk hy
    · have := residue_nonneg R M r
      exact Tracked.zero (by positivity)
  rw [cutError,← he 0]
  refine Tracked.count (f:=fun j => A.cutPart 0 j) fun j hj => ?_
  unfold cutPart
  simpa only [he] using (Tracked.count (s:=cols j R)
    (f:=fun i => if 0 < i then A.flux j i else 0) (ha j hj))

lemma Collar.column (h : A.Collar r b t M) (hj : j.natAbs ≤ 2*r) :
    A.Tracked b t (A.col j) ((L:ℝ)*residue R M r) := by
  have hh := h.band
  unfold col
  convert Tracked.count (s:=Finset.range L) (f:=fun y => A.n (j,y))
    (A:=A) (b:=b) (t:=t) (c:=residue R M r) (fun y _ =>
      track_local (A.charge_mem (self_box (j,y) 0)) (A.nself _) ((A.nbound _).trans h.bound)
        h.bound (by omega) h.room (by dsimp; omega) h.pos h.slow) using 1
  rw [Finset.card_range]

lemma Collar.correction (h : A.Collar r b t M) (hj : j.natAbs ≤ 2*r) :
    A.Tracked b t (A.correction j) (edgeError L R r M) := by
  have hp := residue_nonneg R M r
  have hv {m : ℕ} (hm : m ≤ 2*r) :
      ((intervalZ m).card:ℝ)*((L:ℝ)*residue R M r) ≤ edgeError L R r M := by
    rw [intervalZ_card,edgeError]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
  unfold Sheet.correction
  split_ifs with h'
  · apply Tracked.neg
    refine (Tracked.count (s:=intervalZ j.toNat) (f:=A.col) ?_).mono (hv (by omega))
    intro i hi
    rw [in_intervalZ] at hi
    exact h.column (by omega)
  · refine (Tracked.count (s:=intervalZ j.natAbs) (f:=fun i => A.col (i+j)) ?_).mono (hv hj)
    intro i hi
    rw [in_intervalZ] at hi
    exact h.column (by omega)

lemma Collar.edge (h : A.Collar r b t M) (hr : 0 < r) :
    A.Tracked b t (A.edge r) (edgeError L R r M) := by
  have hz (z : Site) (hz : z ∈ tile r) :
      A.Tracked b t (weight r z • A.correction z.1) (weight r z * edgeError L R r M) := by
    have hh := (Finset.mem_product.mp hz).1
    simp only [Prod.fst_zero,in_cols,sub_zero] at hh
    simpa only [abs_of_nonneg (weight_nonneg r z)] using (h.correction hh).scale (weight r z)
  have he := (Tracked.sum hz).scale (volumeW r)⁻¹
  rw [← Finset.sum_mul,← volumeW,abs_of_pos (inv_pos.mpr (volume_pos hr)),← mul_assoc,
    inv_mul_cancel₀ (volume_pos hr).ne',one_mul] at he
  exact he

end Sheet

end CylinderZ
