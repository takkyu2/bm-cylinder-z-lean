module

public import CylinderZ.DecayFilter

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

/-- A real functional on the spectral calculus. The averaging identity
is proved below for the imaginary part of each matrix element. Linearity
of the estimate also gives translation covariance from time data alone. -/
structure Signal (D : (ℝ → ℂ) → ℝ) (M : ℝ) : Prop where
  add : ∀ {f g}, Test f → Test g → D (fun x => f x + g x) = D f + D g
  scale : ∀ a : ℝ, ∀ {f}, Test f → D (fun x => (a:ℂ)*f x) = a * D f
  small : ∀ {f}, Test f → (∀ x, 0 ≤ x → ‖f x‖ ≤ 1) → |D f| ≤ M
  cont : ∀ {f}, Test f → Continuous (fun t => D (fun x => f x * wave t x))
  mean : ∀ T : ℝ, ∀ {f}, Test f →
    D (fun x => f x * pulse T x) = damp T (fun t => D (fun x => f x * wave t x))

variable {D D' : (ℝ → ℂ) → ℝ} {M N T c : ℝ} {f g : ℝ → ℂ}

lemma Signal.sub (h : Signal D M) (h' : Signal D' N) :
    Signal (fun f => D f - D' f) (M+N) where
  add hf hg := by rw [h.add hf hg,h'.add hf hg]; ring
  scale a {_} hf := by rw [h.scale a hf,h'.scale a hf]; ring
  small hf hb := (abs_sub ..).trans (add_le_add (h.small hf hb) (h'.small hf hb))
  cont hf := (h.cont hf).sub (h'.cont hf)
  mean T {_} hf := by rw [h.mean T hf,h'.mean T hf,damp_sub _ (h.cont hf) (h'.cont hf)]

lemma Signal.minus (h : Signal D M) (hf : Test f) (hg : Test g) :
    D (fun x => f x - g x) = D f - D g := by
  have he : (fun x => f x - g x) = (fun x => f x + ((-1:ℝ):ℂ)*g x) := by ext1; simp [sub_eq_add_neg]
  rw [he,h.add hf ((ctest _).mul hg),h.scale (-1) hg]; ring

lemma damp_abs {f : ℝ → ℝ} (T : ℝ) (h : ∀ t, |t| ≤ |T| → |f t| ≤ c) :
    |damp T f| ≤ c := by
  have he : damp T f = damp 1 (fun t => f (t*T)) := by simp [damp]
  rw [he,← Real.norm_eq_abs]
  apply damp_norm zero_le_one
  intro t ht
  rw [Real.norm_eq_abs]
  exact h _ (by rw [abs_mul,abs_of_nonneg ht.1]; exact mul_le_of_le_one_left (abs_nonneg _) ht.2)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Energy

def signal (K : Energy H) (v w : H) (f : ℝ → ℂ) := (⟪v,K.q f w⟫_ℂ).im
def mixed (K : Energy H) (v w : H) (f : ℝ → ℂ) := (⟪v,K.q f w⟫_ℂ).re

lemma signal_I (K : Energy H) (v w : H) (hf : Test f) :
    K.signal v w (fun E => Complex.I * f E) = K.mixed v w f := by
  rw [signal,K.smul _ hf,smul_apply,inner_smul_right,Complex.I_mul_im]
  rfl

lemma Orbit.as_signal {K : Energy H} {X : Op H} (hx : K.Orbit X) (v : H) :
    Signal (K.signal v (X K.Ω)) (‖v‖*‖X K.Ω‖) := by
  let L (f : ℝ → ℂ) := Complex.imCLM.comp
    (((innerSL ℂ v).comp (K.q f)).restrictScalars ℝ |>.comp
      ((ContinuousLinearMap.apply ℂ H K.Ω).restrictScalars ℝ))
  have he {f : ℝ → ℂ} (hf : Test f) (t : ℝ) :
      K.signal v (X K.Ω) (fun x => f x * wave t x) = L f (K.τ t X) := by
    rw [signal,K.mul hf (twave t), mul_apply_eq_comp]
    change _ = (⟪v,K.q f (K.τ t X K.Ω)⟫_ℂ).im
    rw [K.τ_Ω]
    rfl
  constructor
  · intro f g hf hg
    simp only [Energy.signal,K.add hf hg,add_apply,inner_add_right,Complex.add_im]
  · intro a f hf
    rw [Energy.signal,K.smul _ hf,smul_apply,inner_smul_right,Complex.im_ofReal_mul]
    rfl
  · intro f hf hb
    exact (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_left (((K.q f).le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (K.bound hf hb))) (norm_nonneg _)))
  · intro f hf
    simp_rw [he hf]
    exact (L f).continuous.comp hx
  · intro T f hf
    simp_rw [he hf]
    rw [← damp_map T (L f) hx,Energy.signal,K.mul hf (tpulse T),mul_apply_eq_comp,
      ← hx.single T]
    rfl

end Energy


namespace Signal

variable {r a t : ℝ}

def Tube (D : (ℝ → ℂ) → ℝ) (c r a : ℝ) (f : ℝ → ℂ) :=
  Test f ∧ ∀ t, |t| + a ≤ r → |D (fun x => f x * wave t x)| ≤ c

lemma Tube.start (h : ∀ t, |t| ≤ r → |D (wave t)| ≤ c) :
    Tube D c r 0 (fun _ => 1) := by
  refine ⟨ctest _,?_⟩
  simpa using h

lemma Tube.step (h : Tube D c r a f) (hd : Signal D M) (T : ℝ) :
    Tube D c r (a+|T|) (fun x => f x * pulse T x) := by
  refine ⟨h.1.mul (tpulse _),?_⟩
  intro t ht
  simp_rw [mul_right_comm (f _) (pulse T _) (wave t _)]
  rw [hd.mean T (h.1.mul (twave t))]
  apply damp_abs T
  intro u hu
  simp_rw [mul_assoc, ← wave_add]
  exact h.2 _ (by linarith [abs_add_le t u])

lemma Tube.power (h : Tube D c r a f) (hd : Signal D M) (T : ℝ) (n : ℕ) :
    Tube D c r (a+n*|T|) (fun x => f x * pulse T x ^ n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    simpa only [Nat.cast_add,Nat.cast_one, add_mul,one_mul,add_assoc,pow_succ,mul_assoc] using
      ih.step hd T

lemma Tube.finish (h : Tube D c r a f) (ha : a ≤ r) : |D f| ≤ c := by
  simpa [wave_zero] using h.2 0 (by simpa)

end Signal

end CylinderZ
