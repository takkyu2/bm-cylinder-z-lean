module

public import CylinderZ.Envelope

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {D D' : (ℝ → ℂ) → ℝ} {M N T c : ℝ} {f g : ℝ → ℂ}

def Fenced (T : ℝ) (f : ℝ → ℝ) :=
  Test (liftR f) ∧ ∀ {D M}, Signal D M → ∀ {c : ℝ}, 0 ≤ c →
  ∀ n : ℕ, 12 ≤ n → (∀ t, |t| ≤ n*T → |D (wave t)| ≤ c) →
    T * |D (fun x => Complex.I * liftR f x)| ≤ 10*(c+decay^n*M)

lemma Signal.nonneg (h : Signal D M) : 0 ≤ M :=
  (abs_nonneg _).trans (h.small (twave 0) (fun _ _ => (norm_wave ..).le))

lemma fence_ward (ht : 0 < T) : Fenced T (ward T) := by
  refine ⟨tward ht,?_⟩
  intro D M hd c hc n hn hw
  have := hd.nonneg
  have := decay_pos
  exact (hd.ward_bound hc ht n hw).trans (mul_le_mul_of_nonneg_right
    (by norm_num) (by positivity))

lemma fence_lamp (ht : 0 < T) : Fenced T (lamp T) := by
  refine ⟨tlamp ht,?_⟩
  intro D M hd c hc n hn hw
  have := hd.nonneg
  have := decay_pos
  have hl : (12:ℝ) ≤ n := by exact_mod_cast hn
  exact (hd.lamp_bound ht (c:=c) (fun t h => hw t
    (h.trans (mul_le_mul_of_nonneg_right hl ht.le)))).trans
      (by gcongr; exact le_add_of_nonneg_right (by positivity))

namespace Sheet
variable {R k d : ℕ} {f : ℝ → ℝ}

def tail (R k : ℕ) (M T : ℝ) (d : ℕ) :=
  (10/T) * (M * cost R k M * radial 3 (1/4) d +
    (Real.exp 1 * (M*M)) * radial 0 (rate R M T) d)

lemma tail_pos (R k : ℕ) (hm : 0 < M) (ht : 0 < T) (d : ℕ) :
    0 < tail R k M T d := by
  have := cost_pos R k hm
  have := radial_pos 3 (1/4) d
  have := radial_pos 0 (rate R M T) d
  unfold tail; positivity

lemma tail_rapid (R k : ℕ) (hm : 0 < M) (ht : 0 < T) :
    Rapid (fun x => tail R k M T (radius x)) :=
  (((Rapid.rad (by norm_num : (0:ℝ)<1/4) 3).scale (M * cost R k M)).add
    ((Rapid.rad (rate_pos R hm ht) 0).scale (Real.exp 1*(M*M)))).scale (10/T)

def cutoff (R k : ℕ) (M T : ℝ) := 2*(k+3*R+1)+⌈width R M * T * 12⌉₊

lemma step_min (hm : 0 < M) (ht : 0 < T) (hd : cutoff R k M T ≤ d) :
    12 ≤ steps R M T d := by
  apply Nat.le_floor
  unfold rate
  rw [le_inv_mul_iff₀ (mul_pos (width_pos R hm) ht)]
  norm_num
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (by unfold cutoff at hd; omega))

lemma signal_tail (hf : Fenced T f) (hm : 0 < M) (ht : 0 < T)
    (hd : cutoff R k M T ≤ d) (hs : Signal D N)
    {a : ℝ} (ha : 0 ≤ a) (hb : N ≤ a*(M*M))
    (h : ∀ t, |t| ≤ steps R M T d*T →
      |D (wave t)| ≤ a * (M * cost R k M * radial 3 (1/4) d)) :
    |D (fun x => Complex.I * liftR f x)| ≤ a * tail R k M T d := by
  have := cost_pos R k hm
  have := radial_pos 3 (1/4) d
  have h1 := hf.2 hs (by positivity : 0 ≤ a * (M * cost R k M * radial 3 (1/4) d))
    _ (step_min hm ht hd) h
  have h2 := mul_le_mul (decay_steps R M T d) hb hs.nonneg
    (mul_nonneg (Real.exp_pos _).le (radial_pos ..).le)
  apply le_of_mul_le_mul_left _ ht
  refine h1.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl h2)
    (by norm_num : (0:ℝ) ≤ 10)).trans_eq ?_)
  unfold tail
  field_simp

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {J : ℝ} {A : Sheet H 0 R J} {x y : Site} {X Y : Op H}

lemma short_im (hx : X ∈ A.loc x k) (hs : star X = X) (hb : ‖X‖ ≤ M)
    (hy : Y ∈ A.loc y k) (hs' : star Y = Y) (hb' : ‖Y‖ ≤ M)
    (hm : J ≤ M) (hd : 2*(k+3*R+1) ≤ distZ x y)
    {t : ℝ} (ht : width R M * |t| ≤ (distZ x y:ℝ)) :
    |A.K.signal (X A.K.Ω) (Y A.K.Ω) (wave t)| ≤
      M * cost R k M * radial 3 (1/4) (distZ x y) := by
  have h := A.jpos.trans_le hm
  have h1 := A.im_far hx hs hb hy hs' hb' hm
    (r:=distZ x y / 2) (by omega) (by omega) (le_refl |t|)
  rw [mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left
    (err_radial h (abs_nonneg _) (by omega) (by omega) ht) h.le)

lemma spatial_tail (hx : X ∈ A.loc x k) (hs : star X = X) (hb : ‖X‖ ≤ M)
    (hy : Y ∈ A.loc y k) (hs' : star Y = Y) (hb' : ‖Y‖ ≤ M)
    (hm : J ≤ M) (ht : 0 < T) (hf : Fenced T f) (hd : cutoff R k M T ≤ distZ x y) :
    |A.K.mixed (X A.K.Ω) (Y A.K.Ω) (liftR f)| ≤ tail R k M T (distZ x y) := by
  have h := A.jpos.trans_le hm
  have hsig := (A.orbit (Or.inl rfl) hy).as_signal (X A.K.Ω)
  rw [← A.K.signal_I _ _ hf.1, ← one_mul (tail ..)]
  apply signal_tail hf h ht hd hsig zero_le_one
  · rw [one_mul]
    exact mul_le_mul ((norm_Ω _ X).trans hb) ((norm_Ω _ Y).trans hb') (norm_nonneg _) h.le
  intro t hh
  rw [one_mul]
  exact short_im hx hs hb hy hs' hb' hm (by unfold cutoff at hd; omega)
    ((mul_le_mul_of_nonneg_left hh (width_pos R h).le).trans (steps_time R h ht _))

end Sheet

end CylinderZ
