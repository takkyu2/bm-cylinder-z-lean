module

public import CylinderZ.Obstruction
public import CylinderZ.Transfer

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

namespace Sheet

lemma loss_zero {l : Filter ℕ} {r L : ℕ → ℕ} {p : ℝ}
    (hp : 0 < p) (hr : Tendsto r l atTop)
    (hb : ∀ᶠ i in l, p*L i ≤ r i) (R : ℕ) (M : ℝ) :
    Tendsto (fun i => loss (L i) R (r i) M) l (𝓝 0) := by
  let D := ((2*R+1:ℕ):ℝ)
  let C := 2*(D^3+2)
  have hh := ((residue_zero R M 2).comp hr).const_mul (C/p)
  rw [mul_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · exact Eventually.of_forall fun _ => loss_nonneg ..
  have hc : 0 ≤ C := by unfold C D; positivity
  filter_upwards [hb] with i hi
  have he : loss (L i) R (r i) M =
      C*(L i)*(r i)*residue R M (r i) := by
    unfold loss cutError edgeError C D
    ring
  rw [he]
  simp only [Function.comp_apply, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (residue_nonneg ..)
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  calc
    C * L i * r i * p = C * ((p*L i)*r i) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hc
      nlinarith [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α:=ℝ) (r i)),
        Nat.cast_nonneg (α:=ℝ) (r i)]

end Sheet

namespace World

variable (W : World) {δ d a p c : ℝ} {i r : ℕ}

def cap := W.J + 2*W.J^2
lemma cap_pos : 0 < W.cap := add_pos_of_pos_of_nonneg W.A.jpos (by positivity)
def scaleR (p : ℝ) (i : ℕ) := ⌊2*p*W.L i⌋₊
def bandR (d : ℝ) (i : ℕ) := ⌊d*W.L i⌋₊
def duration (p : ℝ) :=
  p / (6 * (Sheet.velocity W.R W.M + Sheet.velocity W.R W.cap + 1))

lemma scale_grow (hp : 0 < p) : Tendsto (W.scaleR p) atTop atTop :=
  tendsto_nat_floor_atTop.comp (W.growR.const_mul_atTop (by positivity : 0 < 2*p))

lemma scale_fits (hp : 0 < p) :
    ∀ᶠ i in atTop, p*W.L i ≤ W.scaleR p i ∧ (W.scaleR p i:ℝ) ≤ 2*p*W.L i := by
  filter_upwards [(W.growR.const_mul_atTop hp).eventually (eventually_ge_atTop 1)] with i hi
  constructor
  · unfold scaleR
    linarith [Nat.lt_floor_add_one (2*p*W.L i)]
  · exact Nat.floor_le (by positivity)

lemma duration_pos (hp : 0 < p) : 0 < W.duration p := by
  have := Sheet.velocity_pos W.R W.M_pos
  have := Sheet.velocity_pos W.R W.cap_pos
  unfold duration
  positivity

lemma slow (hp : 0 < p) (hr : p*W.L i ≤ r) :
    Sheet.Slow W.R W.M (6*(W.duration p*W.L i)) r ∧
    Sheet.Slow W.R W.cap (6*(W.duration p*W.L i)) r := by
  let v := Sheet.velocity W.R W.M
  let w := Sheet.velocity W.R W.cap
  have hv : 0 < v := Sheet.velocity_pos _ W.M_pos
  have hw : 0 < w := Sheet.velocity_pos _ W.cap_pos
  have ht := W.duration_pos hp
  have he : (v+w+1)*(6*(W.duration p*W.L i)) = p*W.L i := by
    change (v+w+1)*(6*(p/(6*(v+w+1))*W.L i)) = _
    field_simp
  have hx {u : ℝ} (h : u ≤ v+w) : (u+1)*(6*(W.duration p*W.L i)) ≤ r :=
    (mul_le_mul_of_nonneg_right (add_le_add_left h 1) (by positivity)).trans (he.le.trans hr)
  exact ⟨hx (le_add_of_nonneg_right hw.le),hx (le_add_of_nonneg_left hv.le)⟩

/-- All size inequalities are simultaneous on the very same tail. -/
structure Arrangement (W : World) (δ d a p : ℝ) (i : ℕ) : Prop where
  large : p*W.L i ≤ W.scaleR p i
  pos : 0 < W.scaleR p i
  small : W.scaleR p i ≤ W.L i
  window : W.fits δ i (W.scaleR p i)
  quiet : Sheet.Slow W.R W.M (6*(W.duration p * W.L i)) (W.scaleR p i)
  collar : (W.B i).Collar (W.scaleR p i) (W.bandR d i)
    (6*(W.duration p * W.L i)) W.cap
  gap : 2*W.bandR d i + 2*W.R < W.bandR a i
  span : ((W.bandR a i:ℝ)+1) ≤ (a+1)*W.L i

lemma arrange (hδ : 0 < δ) (hd : 0 < d) (ha : 4*d < a) :
    ∃ p : ℝ, 0 < p ∧ ∀ᶠ i in atTop, W.Arrangement δ d a p i := by
  let p := min 1 (min d δ) / 200
  have hp : 0 < p := by unfold p; positivity
  have ha' : 0 < a := by linarith
  have hh : 200*p ≤ 1 ∧ 200*p ≤ d ∧ 200*p ≤ δ := by
    unfold p
    rw [mul_div_cancel₀ _ (by norm_num : (200:ℝ) ≠ 0)]
    exact ⟨min_le_left ..,(min_le_right ..).trans (min_le_left ..),
      (min_le_right ..).trans (min_le_right ..)⟩
  refine ⟨p,hp,?_⟩
  filter_upwards [W.scale_fits hp,(W.scale_grow hp).eventually (eventually_gt_atTop W.R)]
    with i hi hr
  have hpL := W.Lpos i
  have hrL : 100*W.scaleR p i ≤ W.L i := by
    have h : (100:ℝ)*W.scaleR p i ≤ W.L i := by
      linarith [mul_le_mul_of_nonneg_right hh.1 hpL.le,hi.2]
    exact_mod_cast h
  have hrd : 100*W.scaleR p i ≤ W.bandR d i := by
    apply Nat.le_floor
    push_cast
    linarith [mul_le_mul_of_nonneg_right hh.2.1 hpL.le,hi.2]
  have he : 100*(W.scaleR p i:ℝ) ≤ δ*W.L i := by
    linarith [mul_le_mul_of_nonneg_right hh.2.2 hpL.le,hi.2]
  have hb : 4*W.bandR d i ≤ W.bandR a i := by
    apply Nat.le_floor
    unfold bandR
    push_cast
    linarith [mul_le_mul_of_nonneg_right ha.le hpL.le,Nat.floor_le (by positivity : 0 ≤ d*W.L i)]
  have hk : inside (W.L i) (2*(4*W.scaleR p i+W.R+W.R)) := Or.inr (by omega)
  obtain ⟨hv,hw⟩ := W.slow hp hi.1
  refine ⟨hi.1,by omega,by omega,⟨hk,?_⟩,hv,
    ⟨mul_nonneg (by norm_num) (mul_nonneg (W.duration_pos hp).le hpL.le),
      le_add_of_nonneg_right (by positivity),le_add_of_nonneg_left W.A.jpos.le,
      hw,hk,hr.le,by omega,by omega⟩,by omega,?_⟩
  · have h : 2*(4*W.scaleR p i+W.R)+1 ≤ 100*W.scaleR p i := by omega
    exact le_trans (by exact_mod_cast h) he
  · unfold bandR
    have hL : (1:ℝ) ≤ W.L i := by exact_mod_cast W.positive i
    linarith [Nat.floor_le (by positivity : 0 ≤ a*W.L i)]

end World

end CylinderZ
