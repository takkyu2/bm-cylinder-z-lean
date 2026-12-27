module

public import CylinderZ.Statement

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {f g : ℝ → ℂ} {c s : ℝ}

lemma Test.bnd (hf : Test f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ E : ℝ, 0 ≤ E → ‖f E‖ ≤ C := by
  obtain ⟨C,h⟩ := hf.2
  exact ⟨C,(norm_nonneg _).trans (h 0 le_rfl),h⟩

lemma ctest (z : ℂ) : Test (fun _ => z) := ⟨measurable_const,_,fun _ _ => le_rfl⟩

lemma Test.add (hf : Test f) (hg : Test g) : Test (fun x => f x + g x) := by
  obtain ⟨C,h⟩ := hf.2
  obtain ⟨D,k⟩ := hg.2
  exact ⟨hf.1.add hg.1,C+D,fun E he => (norm_add_le ..).trans (add_le_add (h E he) (k E he))⟩

lemma Test.sub (hf : Test f) (hg : Test g) : Test (fun x => f x - g x) := by
  obtain ⟨C,h⟩ := hf.2
  obtain ⟨D,k⟩ := hg.2
  exact ⟨hf.1.sub hg.1,C+D,fun E he => (norm_sub_le ..).trans (add_le_add (h E he) (k E he))⟩

lemma Test.mul (hf : Test f) (hg : Test g) : Test (fun x => f x * g x) := by
  obtain ⟨C,hc,h⟩ := hf.bnd
  obtain ⟨D,_,k⟩ := hg.bnd
  exact ⟨hf.1.mul hg.1,C*D,fun E he => (norm_mul_le ..).trans
    (mul_le_mul (h E he) (k E he) (norm_nonneg _) hc)⟩

lemma Test.pow (hf : Test f) (n : ℕ) : Test (fun x => f x ^ n) := by
  obtain ⟨C,_,h⟩ := hf.bnd
  exact ⟨hf.1.pow_const _, C^n, fun E he => (norm_pow _ _).le.trans
    (pow_le_pow_left₀ (norm_nonneg _) (h E he) n)⟩

lemma Test.adj (hf : Test f) : Test (fun x => conj (f x)) := by
  obtain ⟨C,h⟩ := hf.2
  exact ⟨Complex.continuous_conj.measurable.comp hf.1,C, fun x hx => by simpa using h x hx⟩

lemma tgate (s : ℝ) : Test (gate s) := by
  refine ⟨Measurable.ite measurableSet_Iic measurable_const measurable_const,1,?_⟩
  intro x _
  unfold gate
  split <;> simp

@[simp] lemma norm_wave (t x : ℝ) : ‖wave t x‖ = 1 := by
  simp [wave,Complex.norm_exp]

lemma twave (t : ℝ) : Test (wave t) :=
  ⟨(by unfold wave; fun_prop : Continuous _).measurable,1,fun x _ => (norm_wave t x).le⟩

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Energy

variable (K : Energy H)

@[simp] lemma q_one : K.q (fun _ => 1) = 1 := by rw [K.const, one_smul]
@[simp] lemma q_zero : K.q (fun _ => 0) = 0 := by rw [K.const, zero_smul]

lemma sub (hf : Test f) (hg : Test g) :
    K.q (fun x => f x - g x) = K.q f - K.q g := by
  rw [eq_sub_iff_add_eq, ← K.add (hf.sub hg) hg]
  simp

lemma smul (z : ℂ) (hf : Test f) : K.q (fun E => z * f E) = z • K.q f := by
  rw [K.mul (ctest z) hf, K.const, smul_mul_assoc, one_mul]

lemma commute (hf : Test f) (hg : Test g) : Commute (K.q f) (K.q g) := by
  change K.q f * K.q g = K.q g * K.q f
  rw [← K.mul hf hg, ← K.mul hg hf]
  simp_rw [mul_comm (f _)]

lemma pow (hf : Test f) (n : ℕ) : K.q (fun x => f x ^ n) = (K.q f)^n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [pow_succ, K.mul (hf.pow n) hf, ih]

lemma selfAdj (hf : Test f) (hr : ∀ E, 0 ≤ E → conj (f E) = f E) : star (K.q f) = K.q f := by
  rw [← K.adj hf]
  exact K.same hf.adj hf hr

lemma positive (hf : Test f) (hp : ∀ E, 0 ≤ E → 0 ≤ (f E).re ∧ (f E).im = 0) (v : H) :
    0 ≤ (⟪v,K.q f v⟫_ℂ).re := by
  let g (x : ℝ) : ℂ := (Real.sqrt (f x).re : ℝ)
  have ht : Test g := by
    obtain ⟨C,hc,h⟩ := hf.bnd
    refine ⟨Complex.continuous_ofReal.measurable.comp (hf.1.re.sqrt),Real.sqrt C,?_⟩
    intro x hx
    rw [show g x = _ from rfl, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((Complex.re_le_norm _).trans (h x hx))
  have hq : K.q f = star (K.q g) * K.q g := by
    rw [← K.adj ht, ← K.mul ht.adj ht]
    apply K.same hf (ht.adj.mul ht)
    intro x hx
    obtain ⟨a,b⟩ := hp x hx
    apply Complex.ext <;> simp [g, b, Real.mul_self_sqrt a]
  rw [hq, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  rw [inner_self_eq_norm_sq_to_K]
  change 0 ≤ ((↑‖K.q g v‖ : ℂ)^2).re
  rw [← Complex.ofReal_pow, Complex.ofReal_re]
  positivity

lemma bound (hf : Test f) (h : ∀ E, 0 ≤ E → ‖f E‖ ≤ c) : ‖K.q f‖ ≤ c := by
  have hc := (norm_nonneg _).trans (h 0 le_rfl)
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro v
  have hp := K.positive ((ctest ((c:ℂ)^2)).sub (hf.adj.mul hf)) (by
    intro x hx
    rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
      Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (h x hx) 2),rfl⟩) v
  rw [K.sub (ctest _) (hf.adj.mul hf), K.const, K.mul hf.adj hf, K.adj hf,
      sub_apply, smul_apply, one_apply_eq_self,
      mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      inner_sub_right, ContinuousLinearMap.adjoint_inner_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hp
  change 0 ≤ ((c:ℂ)^2 * (↑‖v‖ : ℂ)^2 - (↑‖K.q f v‖ : ℂ)^2).re at hp
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re] at hp
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ c * ‖v‖)).mp
  rw [mul_pow]
  linarith

end Energy

end CylinderZ
