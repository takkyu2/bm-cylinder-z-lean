module

public import CylinderZ.Spectrum
public import CylinderZ.Dynamics

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

open Asymptotics

lemma wave_zero (x : ℝ) : wave 0 x = 1 := by simp [wave]
lemma wave_add (s t x : ℝ) : wave (s+t) x = wave s x * wave t x := by
  simp [wave,mul_add,add_mul,Complex.exp_add]

lemma wave_star (s x : ℝ) : conj (wave s x) = wave (-s) x := by
  simp [wave, ← Complex.exp_conj]

def cutE (s x : ℝ) := (x:ℂ) * gate s x

lemma tcut (s : ℝ) : Test (cutE s) := by
  refine ⟨Complex.continuous_ofReal.measurable.mul (tgate s).1, |s|, ?_⟩
  intro x hx
  unfold cutE gate
  split
  next h => simpa [abs_of_nonneg hx] using h.trans (le_abs_self s)
  next => simp

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Energy

variable (K : Energy H) {s r t T : ℝ} {f g : ℝ → ℂ}


def D (s : ℝ) := K.q (cutE s)

@[simp] lemma U_zero : K.U 0 = 1 := by simp [U, show wave 0 = fun _ => 1 from funext wave_zero]
lemma U_add (s t : ℝ) : K.U (s+t) = K.U s * K.U t := by
  rw [U, U, U, ← K.mul (twave s) (twave t)]
  exact congrArg K.q (funext (wave_add s t))
@[simp] lemma U_star (t : ℝ) : star (K.U t) = K.U (-t) := by
  rw [U,U,← K.adj (twave t)]
  exact congrArg K.q (funext (wave_star t))

lemma U_unit (t : ℝ) : K.U t ∈ unitary (Op H) := by
  constructor <;> simp only [K.U_star, ← K.U_add, neg_add_cancel, add_neg_cancel, K.U_zero]

@[simp] lemma U_Ω (t : ℝ) : K.U t K.Ω = K.Ω := by
  rw [U,K.vacuum (twave t)]
  simp [wave]

@[simp] lemma τ_zero (X : Op H) : K.τ 0 X = X := by simp [τ]

lemma τ_add (t u : ℝ) (X : Op H) : K.τ (t+u) X = K.τ t (K.τ u X) := by
  rw [τ,U_add,star_mul,τ,τ]
  simp only [mul_assoc]

@[simp] lemma τ_Ω (t : ℝ) (X : Op H) : K.τ t X K.Ω = K.U t (X K.Ω) := by
  simp only [τ, mul_apply_eq_comp, K.U_star, K.U_Ω]

@[simp] lemma τ_norm (t : ℝ) (X : Op H) : ‖K.τ t X‖ = ‖X‖ := by
  rw [τ,uright (Unitary.star_mem (K.U_unit t)),uleft (K.U_unit t)]

lemma τ_dist (t : ℝ) (X Y : Op H) : ‖K.τ t X - K.τ t Y‖ = ‖X-Y‖ := by
  rw [← K.τ_norm t (X-Y)]
  simp only [τ,mul_sub,sub_mul]

@[simp] lemma P_star (s : ℝ) : star (K.P s) = K.P s :=
  K.selfAdj (tgate s) (by intro E _; simp [gate])

@[simp] lemma D_star (s : ℝ) : star (K.D s) = K.D s :=
  K.selfAdj (tcut s) (by intro E _; by_cases h : E ≤ s <;> simp [cutE,gate,h])

lemma P_bound (s : ℝ) : ‖K.P s‖ ≤ 1 := K.bound (tgate s) (by
  intro E _; unfold gate; split <;> simp)

lemma D_bound (hs : 0 ≤ s) : ‖K.D s‖ ≤ s := K.bound (tcut s) (by
  intro E h; unfold cutE gate; split
  next h' => simpa [abs_of_nonneg h] using h'
  next => simpa using hs)

lemma PΩ (hs : 0 ≤ s) : K.P s K.Ω = K.Ω := by
  rw [P,K.vacuum (tgate s)]
  simp [gate,hs]

lemma P_mul (h : r ≤ s) : K.P r * K.P s = K.P r := by
  rw [P,P,← K.mul (tgate r) (tgate s)]
  apply congrArg K.q
  funext E
  by_cases he : E ≤ r
  · simp [gate,he,he.trans h]
  · simp [gate,he]

lemma mul_P (h : r ≤ s) : K.P s * K.P r = K.P r :=
  (K.commute (tgate _) (tgate _)).eq.trans (K.P_mul h)

lemma DP (h : r ≤ s) : K.D s * K.P r = K.D r := by
  rw [D,P,← K.mul (tcut s) (tgate r),D]
  apply congrArg K.q
  funext E
  by_cases he : E ≤ r
  · simp [cutE,gate,he,he.trans h]
  · simp [cutE,gate,he]

lemma PD (h : r ≤ s) : K.P r * K.D s = K.D r :=
  (K.commute (tgate _) (tcut _)).eq.trans (K.DP h)

lemma UP (t s : ℝ) : K.U t * K.P s = K.P s * K.U t :=
  (K.commute (twave _) (tgate _)).eq

lemma DU (s t : ℝ) : K.D s * K.U t = K.U t * K.D s :=
  (K.commute (tcut _) (twave _)).eq

lemma smulR (a : ℝ) (hf : Test f) : K.q (fun E => (a:ℂ) * f E) = a • K.q f := by
  rw [K.smul _ hf,Complex.coe_smul]

lemma hasDeriv_U_P (s t : ℝ) :
    HasDerivAt (fun u => K.U u * K.P s) (Complex.I • (K.U t * K.D s)) t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  apply IsBigO.trans_isLittleO _ (isLittleO_pow_id (n:=2) (by decide))
  apply isBigO_iff.mpr
  refine ⟨|s|^2,?_⟩
  have he : ∀ᶠ h : ℝ in 𝓝 0, ‖h‖ * |s| < 1 :=
    (continuousAt_id.norm.mul continuousAt_const).eventually
      (gt_mem_nhds (by simp))
  filter_upwards [he] with h hh
  unfold U P D
  rw [← K.mul (twave _) (tgate _),← K.mul (twave _) (tgate _),← K.mul (twave _) (tcut _),
    ← K.smul _ ((twave _).mul (tcut _)), ← K.smulR _ ((ctest _).mul ((twave _).mul (tcut _))),
    ← K.sub ((twave _).mul (tgate _)) ((twave _).mul (tgate _)),
    ← K.sub (((twave _).mul (tgate _)).sub ((twave _).mul (tgate _)))
      ((ctest _).mul ((ctest _).mul ((twave _).mul (tcut _))))]
  apply K.bound ((((twave _).mul (tgate _)).sub ((twave _).mul (tgate _))).sub
      ((ctest _).mul ((ctest _).mul ((twave _).mul (tcut _)))))
  intro x hx
  by_cases hs : x ≤ s
  · simp only [gate, ite_eq_left hs, cutE, mul_one, wave_add]
    let z := Complex.I * (h:ℂ) * x
    have hz : ‖z‖ ≤ ‖h‖ * |s| := by
      simp only [z,norm_mul,Complex.norm_I,one_mul,Complex.norm_real]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hx]
      exact hs.trans (le_abs_self _)
    rw [show wave t x * wave h x - wave t x - h * (Complex.I * (wave t x * x)) =
      wave t x * (Complex.exp z - 1 - z) by unfold z; unfold wave; ring,
      norm_mul, norm_wave, one_mul]
    exact (Complex.norm_exp_sub_one_sub_id_le (hz.trans hh.le)).trans
      ((pow_le_pow_left₀ (norm_nonneg _) hz 2).trans_eq (by rw [mul_pow,norm_pow,mul_comm]))
  · simp [gate,cutE,hs]; positivity

end Energy

end CylinderZ
