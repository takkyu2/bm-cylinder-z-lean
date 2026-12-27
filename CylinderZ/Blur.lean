module

public import CylinderZ.Time
public import CylinderZ.Levels

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

variable {A : Type*} [CStarAlgebra A] {f g : ℝ → A} {T : ℝ}

lemma damp_left (X : A) (hf : Continuous f) (T : ℝ) :
    X * damp T f = damp T (fun t => X * f t) :=
  damp_map T (ContinuousLinearMap.mul ℝ A X) hf

lemma damp_right (X : A) (hf : Continuous f) (T : ℝ) :
    damp T f * X = damp T (fun t => f t * X) :=
  damp_map T ((ContinuousLinearMap.mul ℝ A).flip X) hf

lemma damp_scale (z : ℂ) (hf : Continuous f) (T : ℝ) :
    z • damp T f = damp T (fun t => z • f t) :=
  damp_map T (z • ContinuousLinearMap.id ℝ A) hf

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Energy

def Orbit (K : Energy H) (X : Op H) := Continuous (fun t => K.τ t X)

variable {K : Energy H} {X Y : Op H} {n : ℕ}

lemma Orbit.add (hx : K.Orbit X) (hy : K.Orbit Y) : K.Orbit (X+Y) := by
  simpa only [Orbit, τ, mul_add, add_mul] using! (Continuous.add hx hy)

lemma Orbit.sub (hx : K.Orbit X) (hy : K.Orbit Y) : K.Orbit (X-Y) := by
  simpa only [Orbit, τ, mul_sub, sub_mul] using! (Continuous.sub hx hy)

lemma Orbit.scale (hx : K.Orbit X) (a : ℝ) : K.Orbit (a • X) := by
  simpa only [Orbit, τ, mul_smul_comm, smul_mul_assoc] using!
    (continuous_const (y:=a)).smul (show Continuous _ from hx)

def shift (K : Energy H) (t : ℝ) : Op H →L[ℝ] Op H :=
  ((ContinuousLinearMap.mul ℝ (Op H)).flip (star (K.U t))).comp (ContinuousLinearMap.mul ℝ (Op H) (K.U t))

lemma shift_eq (K : Energy H) (t : ℝ) (X : Op H) : K.shift t X = K.τ t X := rfl

lemma Orbit.move (hx : K.Orbit X) (T : ℝ) (n : ℕ) (t : ℝ) :
    K.τ t (K.blur T n X) = roll T n (fun u => K.τ u X) t := by
  induction n generalizing t with
  | zero => simp [blur,roll]
  | succ n ih =>
    have hc := roll_cont T n (show Continuous _ from hx)
    have eq (s : ℝ) : K.τ t (roll T n (fun u => K.τ u X) s) =
        roll T n (fun u => K.τ u X) (t+s) := by
      rw [← ih s,← K.τ_add,ih]
    simp only [blur,roll, zero_add,← K.shift_eq t]
    rw [damp_map _ _ hc]
    simp_rw [K.shift_eq,eq]

lemma Orbit.iter (hx : K.Orbit X) (T : ℝ) (n : ℕ) : K.Orbit (K.blur T n X) := by
  unfold Orbit
  simp_rw [hx.move]
  exact roll_cont T n hx

@[simp] lemma blur_zero (K : Energy H) (T : ℝ) (X : Op H) : K.blur T 0 X = X :=
  K.τ_zero X

lemma Orbit.step (hx : K.Orbit X) (T : ℝ) (n : ℕ) :
    K.blur T (n+1) X = damp T (fun t => K.τ t (K.blur T n X)) := by
  simp_rw [hx.move]
  simp only [blur,roll,zero_add]

lemma Orbit.blur_sub (hx : K.Orbit X) (hy : K.Orbit Y) (T : ℝ) (n : ℕ) :
    K.blur T n (X-Y) = K.blur T n X - K.blur T n Y := by
  rw [blur,blur,blur,← roll_sub _ _ hx hy]
  simp only [τ, mul_sub, sub_mul]

lemma Orbit.blur_add (hx : K.Orbit X) (hy : K.Orbit Y) (T : ℝ) (n : ℕ) :
    K.blur T n (X+Y) = K.blur T n X + K.blur T n Y := by
  rw [blur,blur,blur,← roll_add _ _ hx hy]
  simp only [τ, mul_add, add_mul]

lemma Orbit.blur_scale (hx : K.Orbit X) (a T : ℝ) (n : ℕ) :
    K.blur T n (a • X) = a • K.blur T n X := by
  have h := roll_map T n (a • ContinuousLinearMap.id ℝ (Op H)) hx 0
  simpa only [blur, ContinuousLinearMap.id_apply, smul_apply, τ, mul_smul_comm, smul_mul_assoc] using h.symm

lemma Orbit.blur_star (hx : K.Orbit X) (h : star X = X) (T : ℝ) (n : ℕ) :
    star (K.blur T n X) = K.blur T n X := by
  have hh := roll_map T n (starL ℝ : Op H ≃L[ℝ] Op H).toContinuousLinearMap hx 0
  change star (K.blur T n X) = roll T n (fun t => star (K.τ t X)) 0 at hh
  simpa only [blur,τ,star_mul,star_star,h,mul_assoc] using hh

lemma blur_norm (K : Energy H) (ht : 0 ≤ T) (n : ℕ) (X : Op H) :
    ‖K.blur T n X‖ ≤ ‖X‖ := roll_norm ht n 0 fun t _ => (K.τ_norm t X).le

lemma Orbit.corner (hx : K.Orbit X) {A B : Op H}
    (ha : ∀ t, Commute A (K.U t)) (hb : ∀ t, Commute B (K.U t)) (T : ℝ) (n : ℕ) :
    A * K.blur T n X * B = K.blur T n (A * X * B) := by
  let L := ((ContinuousLinearMap.mul ℝ (Op H)).flip B).comp (ContinuousLinearMap.mul ℝ (Op H) A)
  have h := roll_map T n L hx 0
  change A * K.blur T n X * B = roll T n (fun t => A * K.τ t X * B) 0 at h
  rw [h,blur]
  exact congrArg (fun f : ℝ → Op H => roll T n f 0) (funext fun t => by
    simp only [τ, K.U_star, ← mul_assoc, (ha t).eq, mul_assoc _ (K.U (-t)) B, ← (hb (-t)).eq])

end Energy

end CylinderZ
