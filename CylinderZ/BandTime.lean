module

public import CylinderZ.Blend
public import CylinderZ.Cut

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


namespace Sheet
variable {L R : ℕ} {J : ℝ} {A : Sheet H L R J} {j k u y : ℤ}
variable {b r n : ℕ} {X Y : Op H} {t c d M : ℝ}

def Tracked (A : Sheet H L R J) (b : ℕ) (t : ℝ) (X : Op H) (c : ℝ) :=
  A.K.Orbit X ∧ ∃ g : ℝ → Op H, Continuous g ∧ (∀ s, g s ∈ A.band 0 b) ∧
    (∀ s, star (g s) = g s) ∧ ∀ s ∈ Icc 0 t, ‖A.K.τ s X - g s‖ ≤ c

lemma Tracked.mono (h : A.Tracked b t X c) (he : c ≤ d) : A.Tracked b t X d := by
  obtain ⟨ho,g,hg,hm,hs,hh⟩ := h
  exact ⟨ho,g,hg,hm,hs,fun s h => (hh s h).trans he⟩

lemma Tracked.zero (hc : 0 ≤ c) : A.Tracked b t 0 c := by
  refine ⟨by simp [Energy.Orbit,Energy.τ]; exact continuous_const,fun _ => 0,continuous_const,fun _ =>
    (A.band 0 b).zero_mem,fun _ => star_zero _,?_⟩
  intro s _
  simpa [Energy.τ]

lemma Tracked.add (hx : A.Tracked b t X c) (hy : A.Tracked b t Y d) :
    A.Tracked b t (X+Y) (c+d) := by
  obtain ⟨ho,g,hg,hm,hs,hh⟩ := hx
  obtain ⟨ho',g',hg',hm',hs',hh'⟩ := hy
  refine ⟨ho.add ho',fun s => g s+g' s,hg.add hg',fun s =>
    (A.band ..).add_mem (hm s) (hm' s),fun s => by rw [star_add,hs,hs'],?_⟩
  intro s h
  rw [← A.K.shift_eq, map_add,A.K.shift_eq,A.K.shift_eq,
    show A.K.τ s X + A.K.τ s Y - (g s + g' s) = (A.K.τ s X-g s)+(A.K.τ s Y-g' s) by abel]
  exact (norm_add_le ..).trans (add_le_add (hh s h) (hh' s h))

lemma Tracked.scale (hx : A.Tracked b t X c) (a : ℝ) :
    A.Tracked b t (a • X) (|a| * c) := by
  obtain ⟨ho,g,hg,hm,hs,hh⟩ := hx
  refine ⟨ho.scale _,fun s => a • g s,(continuous_const (y:=a)).smul hg,
    fun s => scalar_mem _ (hm s) _, fun s => by rw [star_smul,star_trivial,hs],?_⟩
  intro s h
  rw [← A.K.shift_eq,map_smul,A.K.shift_eq,← smul_sub,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hh s h) (abs_nonneg _)

lemma Tracked.neg (hx : A.Tracked b t X c) : A.Tracked b t (-X) c := by
  simpa using hx.scale (-1)

lemma Tracked.sum {ι : Type*} {s : Finset ι} {f : ι → Op H} {a : ι → ℝ}
    (h : ∀ i ∈ s, A.Tracked b t (f i) (a i)) :
    A.Tracked b t (∑ i ∈ s, f i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Tracked.zero le_rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun _ hx => h _ (Finset.mem_insert_of_mem hx)))

lemma Tracked.count {ι : Type*} {s : Finset ι} {f : ι → Op H}
    (h : ∀ i ∈ s, A.Tracked b t (f i) c) :
    A.Tracked b t (∑ i ∈ s, f i) (s.card*c) := by
  simpa only [Finset.sum_const,nsmul_eq_mul] using Tracked.sum (a:=fun _ => c) h

lemma track_local {x : Site} {k : ℕ} (hh : X ∈ A.loc x k)
    (hs : star X = X) (hn : ‖X‖ ≤ M) (hm : J ≤ M) (hk : k ≤ 2*r)
    (hi : inside L (2*(4*r+R+R))) (hb : x.1.natAbs+(4*r+R) ≤ b)
    (ht : 0 ≤ t) (hv : Slow R M t r) :
    A.Tracked b t X (residue R M r) := by
  have hg := A.G_mem x (4*r)
  have hx : X ∈ A.loc x (4*r+R) := A.loc_mono x (by omega) hh
  refine ⟨A.orbit (hi.mono (by omega)) hh,evolve (A.G x (4*r)) X,
    evo_cont ..,fun s => A.band_loc (by simpa) (evolves_mem hg hx s),
    fun s => evolve_self (A.G_skew ..) hs s,?_⟩
  intro s h
  have hp := A.jpos.trans_le hm
  exact (A.localize hh hm hn (by omega : k ≤ 4*r) hi h.1).trans
    ((err_mono _ _ _ hp h.1 h.2).trans (hv.error hp ht hk))

end Sheet

end CylinderZ
