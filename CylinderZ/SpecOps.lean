module

public import CylinderZ.Geometry
public import CylinderZ.Time

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {A B : Type} [CStarAlgebra A] [CStarAlgebra B]
  {S : StarSubalgebra ℂ A} [FiniteDimensional ℂ S] {X Y : A} {T : ℝ}

def liftLin (φ : S →⋆ₐ[ℂ] B) : S →L[ℝ] B :=
  (LinearMap.toContinuousLinearMap φ.toAlgHom.toLinearMap).restrictScalars ℝ

lemma lin_apply (φ : S →⋆ₐ[ℂ] B) (X : S) : liftLin φ X = φ X := rfl

lemma alg_exp (φ : S →⋆ₐ[ℂ] B) (X : S) :
    φ (NormedSpace.exp X) = NormedSpace.exp (φ X) := by
  let _ : NormedAlgebra ℚ S := .restrictScalars ℚ ℂ S
  let _ : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
  exact NormedSpace.map_exp φ (liftLin φ).continuous X

lemma alg_smulR (φ : S →⋆ₐ[ℂ] B) (X : S) (t : ℝ) :
    φ (t • X) = t • φ X := map_smul (liftLin φ) _ _

lemma scalar_mem (S : StarSubalgebra ℂ A) (h : X ∈ S) (t : ℝ) : t • X ∈ S := by
  simpa only [Complex.coe_smul] using S.smul_mem h (t:ℂ)

lemma exp_mem (h : X ∈ S) : NormedSpace.exp X ∈ S := by
  rw [show NormedSpace.exp X = S.subtype (NormedSpace.exp (⟨X,h⟩:S)) from
    (alg_exp S.subtype ⟨X,h⟩).symm]
  exact Subtype.property _

lemma rot_mem_loc (h : X ∈ S) (t : ℝ) : rot X t ∈ S :=
  exp_mem (scalar_mem S (S.smul_mem h _) _)

lemma evolves_mem (hg : X ∈ S) (hb : Y ∈ S) (t : ℝ) : evolve X Y t ∈ S :=
  S.mul_mem (S.mul_mem (exp_mem (scalar_mem S hg _)) hb) (exp_mem (scalar_mem S (S.neg_mem hg) _))

omit [FiniteDimensional ℂ S] in
lemma comm_mem (hx : X ∈ S) (hy : Y ∈ S) : bracket X Y ∈ S :=
  S.sub_mem (S.mul_mem hx hy) (S.mul_mem hy hx)

lemma roll_mem {f : ℝ → A} (hf : Continuous f) (h : ∀ t, f t ∈ S) (T : ℝ) (n : ℕ) (t : ℝ) :
    roll T n f t ∈ S := by
  let g (s : ℝ) : S := ⟨f s,h s⟩
  have hg : Continuous g := hf.subtype_mk _
  have he : ↑(roll T n g t) = roll T n f t := roll_map T n (liftLin S.subtype) hg t
  rw [← he]
  exact Subtype.property _

/-- One *fixed* element in the common local algebra for a bounded time experiment.
The two representations can be unrelated outside the patch. -/
def experiment (S : StarSubalgebra ℂ A) (G X : S) (T : ℝ) (n : ℕ) : S :=
  roll T n (fun s => NormedSpace.exp (s • G) * X * NormedSpace.exp (s • (-G))) 0

lemma map_experiment (φ : S →⋆ₐ[ℂ] B) (G X : S) (T : ℝ) (n : ℕ) :
    φ (experiment S G X T n) = roll T n (evolve (φ G) (φ X)) 0 := by
  let _ : NormedAlgebra ℚ S := .restrictScalars ℚ ℂ S
  let f := fun s : ℝ => NormedSpace.exp (s • G) * X * NormedSpace.exp (s • (-G))
  have hc : Continuous f := by unfold f; fun_prop
  have hh := roll_map T n (liftLin φ) hc 0
  change φ (experiment S G X T n) = roll T n (fun t => φ (f t)) 0 at hh
  simpa only [f, map_mul,alg_exp,alg_smulR,map_neg] using! hh

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


lemma patch_comm {R : ℕ} {n h : Site → Op H} {D : Set Site} {W Q : Op H}
    (hQ : star Q = Q) (hn : ∀ x ∈ D, Commute Q (n x))
    (hh : ∀ x, (↑(box x R) : Set Site) ⊆ D → Commute Q (h x))
    (hw : W ∈ patch n h R D) : Commute Q W := by
  refine StarAlgebra.adjoin_induction (p:=fun Z _ => Commute Q Z) ?_ ?_
    (fun _ _ _ _ ha hb => ha.add_right hb) (fun _ _ _ _ ha hb => ha.mul_right hb)
    (fun Z _ hz => Commute.star_right (by rwa [hQ])) hw
  · rintro _ (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
    · exact hn _ hx
    · exact hh _ hx
  · intro c
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Commute.one_right _).smul_right _

lemma commute_sum {ι A : Type*} [Semiring A] {f : ι → A} {s : Finset ι} {X : A}
    (h : ∀ i ∈ s, Commute X (f i)) : Commute X (∑ i ∈ s, f i) := by
  change X * _ = _ * X
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => (h i hi).eq

namespace Sheet
variable {L R r k : ℕ} {x y : Site} {J : ℝ} {A : Sheet H L R J} {B : Op H}

lemma far_term (hb : B ∈ A.loc x k) (hd : k+2*R < distZ y x)
    (hi : inside L (distZ y x + k)) : Commute (A.h y) B := by
  apply patch_comm (A.hself y) _ _ hb
  · intro z hz
    have h := in_box.mp hz
    have h1 := distZ_tri y z x
    have h2 := distZ_tri y x z
    rw [distZ_comm x z] at h2
    exact A.outside y z (by omega) (.inl (hi.mono (by omega)))
  · intro z hz
    have h := in_box.mp (hz (self_box z R))
    have h1 := distZ_tri y z x
    have h2 := distZ_tri y x z
    rw [distZ_comm x z] at h2
    exact A.range y z (by omega) (.inl (hi.mono (by omega)))

lemma loc_mono (A : Sheet H L R J) (x : Site) (h : r ≤ k) :
    A.loc x r ≤ A.loc x k :=
  patch_mono _ _ _ (Finset.coe_subset.mpr (box_mono x h))

end Sheet

end CylinderZ
