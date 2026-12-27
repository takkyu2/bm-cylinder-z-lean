module

public import CylinderZ.Statement
public import CylinderZ.Geometry

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

def radius (x : Site) := distZ x 0
def size (x : Site) := (radius x : ℝ) + 1

lemma size_one (x : Site) : 1 ≤ size x := le_add_of_nonneg_left (by positivity)
lemma size_pos (x : Site) : 0 < size x := zero_lt_one.trans_le (size_one x)

def radial (k : ℕ) (b : ℝ) (r : ℕ) := ((r:ℝ)+1)^k * Real.exp (-b*r)

lemma radial_pos (k : ℕ) (b : ℝ) (r : ℕ) : 0 < radial k b r := by
  unfold radial; positivity

lemma radial_sum {b : ℝ} (hb : 0 < b) (k : ℕ) : Summable (radial k b) := by
  have he : ‖Real.exp (-b)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_lt_one_iff]
    linarith
  have h := (summable_pow_mul_geometric_of_norm_lt_one k he).comp_injective
    (show Function.Injective (fun i : ℕ => i+1) from fun _ _ e => Nat.add_right_cancel e)
  apply (h.mul_right (Real.exp b)).congr
  intro i
  simp only [Function.comp_apply,radial,← Real.exp_nat_mul,Nat.cast_add,Nat.cast_one,
    mul_assoc,← Real.exp_add]
  ring_nf

lemma shell_sum {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Summable (fun x : Site => radial k b (radius x)) := by
  apply summable_of_sum_le (c:=∑' n, 4*radial (k+2) b n)
    (fun _ => (radial_pos ..).le)
  intro s
  let u := s.image radius
  rw [← Finset.sum_fiberwise_of_maps_to (t:=u) (g:=radius)
    (fun _ h => Finset.mem_image_of_mem _ h)]
  refine le_trans (b:=∑ n ∈ u, 4*radial (k+2) b n) (Finset.sum_le_sum ?_)
    (((radial_sum hb (k+2)).mul_left (4:ℝ)).sum_le_tsum u
      (fun _ _ => mul_nonneg (by norm_num) (radial_pos ..).le))
  intro n _
  let a := s.filter (fun x => radius x = n)
  have hsub : a ⊆ box 0 n := fun x hx => in_box.mpr (Finset.mem_filter.mp hx).2.le
  have hc : (a.card:ℝ) ≤ (2*(n:ℝ)+1)^2 := by
    rw [← box_card_real (0:Site)]
    exact_mod_cast Finset.card_le_card hsub
  have he : (∑ x ∈ a, radial k b (radius x)) = ∑ _x ∈ a, radial k b n :=
    Finset.sum_congr rfl fun _ hx => by rw [(Finset.mem_filter.mp hx).2]
  rw [he,Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (radial_pos ..).le).trans ?_
  calc
    _ ≤ (2*((n:ℝ)+1))^2 * radial k b n := by gcongr <;> first | linarith | exact (radial_pos ..).le
    _ = _ := by unfold radial; rw [pow_add]; ring

def Rapid (D : Site → ℝ) := ∀ k : ℕ, Summable (fun x => size x ^ k * |D x|)

def massZ (k : ℕ) (D : Site → ℝ) := ∑' x : Site, size x ^ k * |D x|

variable {D E : Site → ℝ}

lemma Rapid.weight (h : Rapid D) {f : Site → ℝ} (k : ℕ) {C : ℝ}
    (hf : ∀ x, |f x| ≤ C * size x ^ k) :
    Summable (fun x => f x * D x) := by
  apply Summable.of_norm_bounded ((h k).mul_left C)
  intro x
  rw [Real.norm_eq_abs,abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf x) (abs_nonneg _)

lemma Rapid.summable (h : Rapid D) : Summable D := by
  have hs := h 0
  simp only [pow_zero,one_mul] at hs
  exact hs.of_abs

lemma Rapid.rad {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Rapid (fun x => radial n b (radius x)) := by
  intro k
  apply (shell_sum hb (k+n)).congr
  intro x
  rw [abs_of_pos (radial_pos ..)]
  unfold radial size
  rw [pow_add,mul_assoc]

lemma Rapid.compact (s : Finset Site) (h : ∀ x ∉ s, D x = 0) : Rapid D := by
  intro k
  apply summable_of_ne_finset_zero (s:=s)
  intro x hx
  simp [h x hx]

lemma Rapid.add (hd : Rapid D) (he : Rapid E) : Rapid (fun x => D x + E x) := by
  intro k
  refine ((hd k).add (he k)).of_nonneg_of_le
    (fun x => mul_nonneg (pow_nonneg (size_pos x).le _) (abs_nonneg _)) ?_
  intro x
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le ..) (pow_nonneg (size_pos x).le _)

lemma Rapid.scale (h : Rapid D) (c : ℝ) : Rapid (fun x => c * D x) := by
  intro k
  apply ((h k).mul_left |c|).congr
  intro x
  rw [abs_mul]
  ring

lemma Rapid.dom (h : Rapid D) (he : ∀ x, |E x| ≤ D x) : Rapid E := by
  intro k
  refine (h k).of_nonneg_of_le (fun x =>
    mul_nonneg (pow_nonneg (size_pos x).le _) (abs_nonneg _)) ?_
  intro x
  exact mul_le_mul_of_nonneg_left ((he x).trans (le_abs_self _))
    (pow_nonneg (size_pos x).le _)

lemma Rapid.bound (h : Rapid D) (he : ∀ x, |E x| ≤ D x) (k : ℕ) :
    massZ k E ≤ massZ k D := by
  apply ((h.dom he) k).tsum_le_tsum _ (h k)
  intro x
  exact mul_le_mul_of_nonneg_left ((he x).trans (le_abs_self _))
    (pow_nonneg (size_pos x).le _)

end CylinderZ
