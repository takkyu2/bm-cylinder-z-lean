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
variable {ρ T : ℝ} {r m : ℕ}

lemma charge_stationary (A : Sheet H L R J) (s a : ℝ) :
    A.K.τ s (a • (1 : Op H)) = a • (1 : Op H) := by
  rw [← A.K.shift_eq,map_smul,A.K.shift_eq,Energy.τ,mul_one,(A.K.U_unit s).2]

lemma Wrap.strip_time (P : A.Wrap) (hL : 2*R < L) (hc : A.K.Orbit (A.cut 0))
    (m : ℕ) (s : ℝ) :
    A.K.τ s (A.strip m) = A.strip m +
      P.delta m (accum (fun u => A.K.τ u (A.cut 0)) s) := by
  let f := fun u => A.K.τ u (A.cut 0)
  have h (u : ℝ) : HasDerivAt (fun v => A.K.τ v (A.strip m)) (P.delta m (f u)) u := by
    rw [show f u = A.K.τ u (A.cut 0) from rfl,← P.delta_time]
    exact Energy.start (P.strip_start hL m) u
  have hg : Continuous (fun u => P.delta m (f u)) := (P.delta m).continuous.comp hc
  rw [accum_map _ hc,accum,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => h u) (hg.intervalIntegrable ..),A.K.τ_zero]
  abel

def accumulated (A : Sheet H L R J) (r : ℕ) (s : ℝ) :=
  accum (fun u => A.K.τ u (A.cut 0)) s + A.K.τ s (A.edge r)

lemma accumulated_cont (hc : A.K.Orbit (A.cut 0)) (he : A.K.Orbit (A.edge r)) :
    Continuous (A.accumulated r) := (accum_cont hc).add he

lemma Wrap.blend_time (P : A.Wrap) (hL : 2*R < L) (hr : 0 < r) (hc : A.K.Orbit (A.cut 0))
    (ρ : ℝ) (m : ℕ) (s : ℝ) :
    A.K.τ s (A.blend ρ r m) = A.charge ρ m + P.delta m (A.accumulated r s) := by
  rw [P.blend_eq ρ hr,← P.delta_eq,← A.K.shift_eq,map_add,charge,map_sub,
    A.K.shift_eq,A.K.shift_eq,A.K.shift_eq,P.strip_time hL hc,A.charge_stationary,
    P.delta_time,accumulated,map_add]
  abel

lemma Wrap.blend_orbit (P : A.Wrap) (hL : 2*R < L) (hr : 0 < r)
    (hc : A.K.Orbit (A.cut 0)) (he : A.K.Orbit (A.edge r)) (ρ : ℝ) (m : ℕ) :
    A.K.Orbit (A.blend ρ r m) := by
  unfold Energy.Orbit
  simp_rw [P.blend_time hL hr hc]
  exact continuous_const.add ((P.delta m).continuous.comp (accumulated_cont hc he))

lemma Wrap.blend_mean (P : A.Wrap) (hL : 2*R < L) (hr : 0 < r)
    (hc : A.K.Orbit (A.cut 0)) (he : A.K.Orbit (A.edge r)) (ρ : ℝ) (m n : ℕ) (T : ℝ) :
    A.K.blur T n (A.blend ρ r m) =
    A.charge ρ m + P.delta m (roll T n (A.accumulated r) 0) := by
  simp_rw [Energy.blur,P.blend_time hL hr hc]
  have hh := (P.delta m).continuous.comp (accumulated_cont hc he)
  rw [roll_add _ _ continuous_const (show Continuous
    (fun t => P.delta m (A.accumulated r t)) from hh),roll_const,← roll_map _ _ _ (accumulated_cont hc he)]

end Sheet

end CylinderZ
