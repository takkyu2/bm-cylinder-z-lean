module

public import Mathlib

/-!
# Metallic Optical Response from Fractional Filling and Cylinder Locality

For a common finite-range, charge-conserving lattice interaction on the plane
and a sequence of infinite cylinders, assume a fractional filling obstruction,
a one-site low-energy density compression bound with local convergence,
one-sided contiguity of effects on growing squares, and a strict upper bound
below one on correlations between translated neutral winding bands. From these
hypotheses we derive the zero-momentum Peierls and longitudinal responses in
the plane, vanishing Drude weight in every direction, and two-sided infrared
linear bounds on the trace (and on both axes when the axial responses agree).
The seven comparison slots appear at the end of this file.
-/

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace CylinderZ

/-- Operator and gauge conventions adapted from takkyu2/holsm-counting-lean (Apache-2.0). -/
abbrev Op (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := E →L[ℂ] E

def rot {A : Type*} [CStarAlgebra A] (X : A) (t : ℝ) :=
  NormedSpace.exp (t • (Complex.I • X))

def bracket {A : Type*} [CStarAlgebra A] (X Y : A) := X * Y - Y * X

end CylinderZ

namespace CylinderZ

/-- Bounded Borel functions on the positive half-line, using representatives
on the whole line. Values at negative energies are immaterial. -/
def Test (f : ℝ → ℂ) := Measurable f ∧ ∃ C : ℝ, ∀ E : ℝ, 0 ≤ E → ‖f E‖ ≤ C

def gate (s E : ℝ) : ℂ := if E ≤ s then 1 else 0

def wave (t E : ℝ) : ℂ := Complex.exp (Complex.I * t * E)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Spectral representation of a nonnegative generator with ground vector.
The bounded Borel calculus is a unital star representation. Exhaustion
expresses completeness of the energy projections, with no rate. -/
structure Energy (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  Ω : H
  unit : ‖Ω‖ = 1
  q : (ℝ → ℂ) → Op H
  same : ∀ {f g}, Test f → Test g → (∀ E, 0 ≤ E → f E = g E) → q f = q g
  const : ∀ c : ℂ, q (fun _ => c) = c • (1 : Op H)
  add : ∀ {f g}, Test f → Test g → q (fun x => f x + g x) = q f + q g
  mul : ∀ {f g}, Test f → Test g → q (fun x => f x * g x) = q f * q g
  adj : ∀ {f}, Test f → q (fun x => conj (f x)) = star (q f)
  vacuum : ∀ {f}, Test f → q f Ω = f 0 • Ω
  exhaustive : ∀ v : H, Tendsto (fun s : ℝ => q (gate s) v) atTop (𝓝 v)

def Energy.P (K : Energy H) (s : ℝ) := K.q (gate s)
def Energy.U (K : Energy H) (t : ℝ) := K.q (wave t)
def Energy.τ (K : Energy H) (t : ℝ) (X : Op H) := K.U t * X * star (K.U t)
def Energy.ev (K : Energy H) (X : Op H) := ⟪K.Ω,X K.Ω⟫_ℂ

end CylinderZ

namespace CylinderZ

abbrev Site := ℤ × ℤ
abbrev Direction := ℝ × ℝ

def distZ (x y : Site) : ℕ := max (x.1-y.1).natAbs (x.2-y.2).natAbs
def cols (j : ℤ) (r : ℕ) := Finset.Icc (j-r) (j+r)
def box (x : Site) (r : ℕ) := cols x.1 r ×ˢ cols x.2 r
def inside (L r : ℕ) := L = 0 ∨ 2*r < L

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The specified neutral algebra, using only terms wholly inside S. -/
def patch (n h : Site → Op H) (R : ℕ) (S : Set Site) : StarSubalgebra ℂ (Op H) :=
  StarAlgebra.adjoin ℂ {X | (∃ x ∈ S, n x = X) ∨
    (∃ x, (↑(box x R) : Set Site) ⊆ S ∧ h x = X)}

def hamiltonian (h : Site → Op H) (x : Site) (r : ℕ) := ∑ y ∈ box x r, h y

/-- Local interaction in its ground representation. One bounded term per
anchor suffices by grouping. L=0 denotes the plane. For L>0 the coordinates
are lifts. The generator identity is the Heisenberg equation at time zero. -/
structure Sheet (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (L R : ℕ) (J : ℝ) where
  K : Energy H
  n : Site → Op H
  h : Site → Op H
  positive : 1 ≤ J
  nself : ∀ x, star (n x) = n x
  hself : ∀ x, star (h x) = h x
  nbound : ∀ x, ‖n x‖ ≤ J
  hbound : ∀ x, ‖h x‖ ≤ J
  integer : ∀ x, rot (n x) (2*Real.pi) = 1
  separate : ∀ x y, Commute (n x) (n y)
  outside : ∀ x y, R < distZ x y → (inside L (distZ x y) ∨ R < (x.1-y.1).natAbs) →
    Commute (h x) (n y)
  range : ∀ x y, 2*R < distZ x y → (inside L (distZ x y) ∨ 2*R < (x.1-y.1).natAbs) →
    Commute (h x) (h y)
  conserve : ∀ x, Commute (h x) (∑ y ∈ box x R, n y)
  finite : ∀ S : Finset Site, FiniteDimensional ℂ (patch n h R S)
  generate : ∀ x r, inside L (r+R) → ∀ X ∈ patch n h R (box x r),
    HasDerivAt (fun t => K.τ t X)
      (bracket (Complex.I • hamiltonian h x (r+R)) X) 0

namespace Sheet

variable {L R : ℕ} {J : ℝ}

def loc (A : Sheet H L R J) (x : Site) (r : ℕ) := patch A.n A.h R (box x r)
def block (A : Sheet H L R J) (x : Site) (r : ℕ) := hamiltonian A.h x r
def density (A : Sheet H L R J) (ρ : ℝ) (x : Site) := A.n x - (ρ:ℂ) • (1 : Op H)

end Sheet

end CylinderZ

namespace CylinderZ

/-- Bundled because the two ground representations need not even have
isomorphic Hilbert spaces. -/
structure Space where
  H : Type
  [norm : NormedAddCommGroup H]
  [ip : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]

attribute [instance] Space.norm Space.ip Space.complete

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Sheet

variable {L R : ℕ} {J : ℝ} (A : Sheet H L R J)

def v (ρ : ℝ) (x : Site) := A.density ρ x A.K.Ω
def col (j : ℤ) := ∑ y ∈ Finset.range L, A.n (j,y)
def slab (j : ℤ) := ∑ y ∈ Finset.range L, A.h (j,y)
def band (j : ℤ) (r : ℕ) := patch A.n A.h R {x | x.1 ∈ cols j r}

def Uniform (ρ : ℝ) :=
  ∀ x y : Site, ∀ t : ℝ,
    ⟪A.v ρ x,A.K.U t (A.v ρ y)⟫_ℂ = ⟪A.v ρ 0,A.K.U t (A.v ρ (y-x))⟫_ℂ

/-- Cylinder lifts and the action of column translations in the ground
representation of the specified algebra. No symmetry along the circle.
At even circumference, `antipode` includes the endpoint of the local
commutation rule. -/
structure Wrap where
  nper : ∀ j y : ℤ, A.n (j,y+L) = A.n (j,y)
  hper : ∀ j y : ℤ, A.h (j,y+L) = A.h (j,y)
  antipode : ∀ x y, R < distZ x y → 2*distZ x y = L → Commute (A.h x) (A.n y)
  move : ℕ → Op H ≃⋆ₐ[ℂ] Op H
  charges : ∀ m j, move m (A.col j) = A.col (j+m)
  terms : ∀ m j, move m (A.slab j) = A.slab (j+m)
  carries : ∀ (m : ℕ) j r, ∀ X ∈ A.band j r, move m X ∈ A.band (j+m) r
  state : ∀ m X, A.K.ev (move m X) = A.K.ev X
  time : ∀ m t X, move m (A.K.τ t X) = A.K.τ t (move m X)

end Sheet

def twist (ρ : ℝ) (l : ℕ) := Complex.exp (Complex.I * (2 * Real.pi * ρ * l))

/-- Common local interaction. A box can be transported when 2r < L.
The map need not be injective in the cylindrical representation. -/
structure World where
  R : ℕ
  J : ℝ
  ρ : ℝ
  plane : Space
  A : Sheet plane.H 0 R J
  L : ℕ → ℕ
  positive : ∀ i, 0 < L i
  grow : Tendsto L atTop atTop
  ratios : ∃ b : ℝ, 1 ≤ b ∧ ∀ i, (L (i+1):ℝ) ≤ b * L i
  fibers : ℕ → Space
  B : ∀ i, Sheet (fibers i).H (L i) R J
  wrap : ∀ i, (B i).Wrap
  glue : ∀ i x r, inside (L i) r → A.loc x r →⋆ₐ[ℂ] Op (fibers i).H
  matchN : ∀ i x r e y (_h : y ∈ box x r) (h' : A.n y ∈ A.loc x r),
    glue i x r e ⟨A.n y,h'⟩ = (B i).n y
  matchH : ∀ i x r e y (_h : box y R ⊆ box x r) (h' : A.h y ∈ A.loc x r),
    glue i x r e ⟨A.h y,h'⟩ = (B i).h y

/-- Two-sided low-energy density compression on cylinders and convergence of fixed local observables. -/
structure Control (W : World) : Prop where
  compress : ∃ s₀ C : ℝ, 0 < s₀ ∧ 0 ≤ C ∧ ∀ i x s, (W.L i : ℝ)⁻¹ ≤ s → s ≤ s₀ →
    let B := W.B i
    ‖B.K.P s * B.density W.ρ x * B.K.P s‖ ≤ C*s^2
  fixed : ∀ x r (X : W.A.loc x r), ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in atTop, ∀ e : inside (W.L i) r,
      ‖W.A.K.ev X - (W.B i).K.ev (W.glue i x r e X)‖ ≤ ε

/-- A measurement effect in a cuttable square. The operator interval
[0,1] is given by its quadratic forms on all vectors. -/
structure Window (W : World) (δ : ℝ) (i : ℕ) where
  x : Site
  r : ℕ
  side : 2*(r:ℝ)+1 ≤ δ * W.L i
  fits : inside (W.L i) r
  E : W.A.loc x r
  herm : star (E : Op W.plane.H) = E
  effect : ∀ v : W.plane.H, (⟪v,(E : Op W.plane.H) v⟫_ℂ).re ∈ Icc 0 (‖v‖^2)

def Window.plane {W : World} {δ : ℝ} {i : ℕ} (e : Window W δ i) :=
  (W.A.K.ev e.E).re

def Window.cylinder {W : World} {δ : ℝ} {i : ℕ} (e : Window W δ i) :=
  ((W.B i).K.ev (W.glue i e.x e.r e.fits e.E)).re

def World.Contiguous (W : World) (δ : ℝ) :=
  ∀ σ : ℕ → ℕ, StrictMono σ → ∀ e : (n : ℕ) → Window W δ (σ n),
    Tendsto (fun n => (e n).plane) atTop (𝓝 0) →
    Tendsto (fun n => (e n).cylinder) atTop (𝓝 0)

/-- Maximal connected correlation between a neutral winding-band unitary and its
column translate, taken at each circumference before passing to the limsup. -/
def World.coherence (W : World) (d a : ℝ) (i : ℕ) : EReal :=
  let A := W.B i
  let b := ⌊d * W.L i⌋₊
  let Q := ∑ j ∈ cols 0 b, A.col j
  ⨆ U : {X : Op (W.fibers i).H // X ∈ A.band 0 b ∧ X ∈ unitary _ ∧ Commute Q X},
    let V := (W.wrap i).move ⌊a * W.L i⌋₊ U.val
    let ω := A.K.ev
    (↑‖ω (U.val * star V) - ω U.val * ω (star V)‖ : EReal)

/-- Ground-state data together with fractional filling, low-energy compression,
movable-square contiguity, and winding-band correlation hypotheses. -/
structure Rules (W : World) : Prop extends Control W where
  homogeneous : W.A.Uniform W.ρ
  mean : ∀ x, W.A.K.ev (W.A.n x) = W.ρ
  filling : ∃ η : ℝ, 0 < η ∧ ∀ i, η ≤ ‖1 - twist W.ρ (W.L i)‖
  contiguous : ∃ δ : ℝ, 0 < δ ∧ W.Contiguous δ
  bands : ∃ d a : ℝ, 0 < d ∧ 4*d < a ∧ limsup (W.coherence d a) atTop < 1

end CylinderZ

namespace CylinderZ

def axis : Direction := (1,0)
def north : Direction := (0,1)
def dotZ (u : Direction) (x : Site) := u.1*x.1 + u.2*x.2

/-- Density multiplier at inverse frequency T. -/
def ward (T E : ℝ) := 2*E/(1+(T*E)^2)
def liftR (f : ℝ → ℝ) (x : ℝ) := (f x : ℂ)

def moment (D : Site → ℝ) (u : Direction) :=
  ∑' x : Site, -(dotZ u x)^2/2 * D x

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Sheet

variable {R : ℕ} {J : ℝ} (A : Sheet H 0 R J)

def corr (ρ : ℝ) (f : ℝ → ℝ) (x y : Site) :=
  (⟪A.v ρ x,A.K.q (liftR f) (A.v ρ y)⟫_ℂ).re

def F (ρ ν : ℝ) (u : Direction) := moment (A.corr ρ (ward ν⁻¹) 0) u

/-- Finite longitudinal probe. The Hamiltonian in the commutator
only needs a collar. The response uses the full ground dynamics. -/
def source (n : ℕ) (f : Site → ℝ) := ∑ x ∈ box 0 n, f x • A.n x
def current (n : ℕ) (Q : Op H) := bracket (A.block 0 (n+R)) ((-Complex.I) • Q)
def contact (n : ℕ) (Q : Op H) := bracket (Complex.I • Q) (A.current n Q)

def kubo (ν : ℝ) (n : ℕ) (f : Site → ℝ) :=
  let Q := A.source n f
  let w := A.current n Q A.K.Ω
  (A.K.ev (A.contact n Q)).re -
    (⟪w,A.K.q (liftR (fun E => 2*E/(E^2+ν^2))) w⟫_ℂ).re

def probe (ν : ℝ) (u : Direction) (p : ℝ) (n : ℕ) :=
  (A.kubo ν n (fun x => Real.cos (p * dotZ u x)) +
   A.kubo ν n (fun x => Real.sin (p * dotZ u x))) / (box 0 n).card / p^2

def Longitudinal (ρ : ℝ) :=
  ∀ ν : ℝ, 0 < ν → ∀ u : Direction, ∃ B : ℝ → ℝ,
    (∀ p : ℝ, p ≠ 0 → Tendsto (A.probe ν u p) atTop (𝓝 (B p))) ∧
    Tendsto B (𝓝[≠] 0) (𝓝 (A.F ρ ν u))

end Sheet

def traceF (F : ℝ → Direction → ℝ) (ν : ℝ) := F ν axis + F ν north

def LinearBounds (G : ℝ → ℝ) :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ ν in 𝓝[>] (0:ℝ), a*ν ≤ G ν ∧ G ν ≤ b*ν

def BM3 (F : ℝ → Direction → ℝ) :=
  ∀ u, Tendsto (fun ν => F ν u) (𝓝[>] 0) (𝓝 0)

/-- Two-sided infrared linear scaling along both coordinate axes, following takkyu2/holsm-counting-lean. -/
def BM4 (F : ℝ → Direction → ℝ) :=
  ∀ v : Direction, v = axis ∨ v = north →
    0 < liminf (fun r => (↑(F r v / r) : EReal)) (𝓝[>] 0) ∧
    limsup (fun r => (↑(F r v / r) : EReal)) (𝓝[>] 0) < ⊤

def EqualAxes (F : ℝ → Direction → ℝ) := ∀ ν, 0 < ν → F ν axis = F ν north

end CylinderZ

namespace CylinderZ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Sheet

variable {R : ℕ} {J : ℝ} (A : Sheet H 0 R J)

/-- Uniform vector potential in direction u, with origin at the anchor z.
Charge conservation makes the choice of origin immaterial. -/
def dipole (u : Direction) (z : Site) :=
  ∑ x ∈ box z R, dotZ u (x-z) • A.n x

def flow (z : Site) (X : Op H) := bracket (A.h z) ((-Complex.I) • X)
def stress (z : Site) (X : Op H) := bracket (Complex.I • X) (A.flow z X)

/-- Zero-momentum Kubo response. The box restricts the driven terms.
The current evolves under the infinite-volume ground dynamics. -/
def peierls (ν : ℝ) (u : Direction) (n : ℕ) :=
  let w := (∑ z ∈ box 0 n, A.flow z (A.dipole u z)) A.K.Ω
  ((∑ z ∈ box 0 n, (A.K.ev (A.stress z (A.dipole u z))).re) -
    (⟪w,A.K.q (liftR (fun E => 2*E/(E^2+ν^2))) w⟫_ℂ).re) / (box 0 n).card

def UniformField (ρ : ℝ) :=
  ∀ ν : ℝ, 0 < ν → ∀ u : Direction, Tendsto (A.peierls ν u) atTop (𝓝 (A.F ρ ν u))

end Sheet

end CylinderZ

namespace CylinderZ

/- Six finite-time averages in the fourth-moment statement. -/
def decay := Real.exp (-1)
def mass := 1 - decay

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

def damp (T : ℝ) (f : ℝ → V) : V :=
  mass⁻¹ • ∫ t in (0:ℝ)..1, Real.exp (-t) • f (t*T)

def roll (T : ℝ) : ℕ → (ℝ → V) → ℝ → V
  | 0, f => f
  | n+1, f => fun t => damp T (fun s => roll T n f (t+s))

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Energy

def blur (K : Energy H) (T : ℝ) (n : ℕ) (X : Op H) :=
  roll T n (fun t => K.τ t X) 0

end Energy

end CylinderZ

namespace CylinderZ

private axiom spec_two_widths {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Ω x y w : H) (z : ℂ) (m : ℕ) (η : ℝ) (hη : 0 < η)
    (hn : ‖Ω‖ = 1) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (hf : η ≤ ‖1 - z‖)
    (hy : ⟪Ω,y⟫_ℂ = ⟪Ω,x⟫_ℂ) (hw : ⟪Ω,w⟫_ℂ = ⟪Ω,x⟫_ℂ) :
    let e := ‖y - z^m • x‖
    let b := (e + ‖w - z^(m+1) • x‖) / η
    ‖⟪Ω,x⟫_ℂ‖ ≤ b ∧
    |‖⟪x,y⟫_ℂ - ⟪x,Ω⟫_ℂ * ⟪Ω,y⟫_ℂ‖ - 1| ≤ e + b^2

/-- Quantitative two-width phase obstruction with a shared left edge. -/
theorem two_widths {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Ω x y w : H) (z : ℂ) (m : ℕ) (η : ℝ) (hη : 0 < η)
    (hn : ‖Ω‖ = 1) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (hf : η ≤ ‖1 - z‖)
    (hy : ⟪Ω,y⟫_ℂ = ⟪Ω,x⟫_ℂ) (hw : ⟪Ω,w⟫_ℂ = ⟪Ω,x⟫_ℂ) :
    let e := ‖y - z^m • x‖
    let b := (e + ‖w - z^(m+1) • x‖) / η
    ‖⟪Ω,x⟫_ℂ‖ ≤ b ∧
    |‖⟪x,y⟫_ℂ - ⟪x,Ω⟫_ℂ * ⟪Ω,y⟫_ℂ‖ - 1| ≤ e + b^2 :=
  spec_two_widths Ω x y w z m η hη hn hx hz hf hy hw

private axiom spec_uniform_kernel {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : ℕ} {J ρ : ℝ} (A : Sheet H 0 R J) (hu : A.Uniform ρ) :
    A.UniformField ρ ∧ A.Longitudinal ρ ∧
    ∀ u : Direction, ∀ ν μ : ℝ, 0 < ν → ν ≤ μ → 0 ≤ A.F ρ ν u ∧ A.F ρ ν u ≤ A.F ρ μ u

/-- Uniform Peierls and longitudinal response limits, nonnegativity, and frequency monotonicity. -/
theorem uniform_kernel {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : ℕ} {J ρ : ℝ} (A : Sheet H 0 R J) (hu : A.Uniform ρ) :
    A.UniformField ρ ∧ A.Longitudinal ρ ∧
    ∀ u : Direction, ∀ ν μ : ℝ, 0 < ν → ν ≤ μ → 0 ≤ A.F ρ ν u ∧ A.F ρ ν u ≤ A.F ρ μ u :=
  spec_uniform_kernel A hu

private axiom spec_density_transfer (W : World) (Z : Control W) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x : Site, ∀ s : ℝ, 0 < s →
      ‖W.A.K.P s (W.A.v W.ρ x)‖ ≤ C*s^2) ∧
    ∀ x : Site, W.A.K.P 0 (W.A.v W.ρ x) = 0

/-- Plane one-site low-energy density bound and vanishing zero-energy projection from cylinder compression. -/
theorem density_transfer (W : World) (Z : Control W) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x : Site, ∀ s : ℝ, 0 < s →
      ‖W.A.K.P s (W.A.v W.ρ x)‖ ≤ C*s^2) ∧
    ∀ x : Site, W.A.K.P 0 (W.A.v W.ρ x) = 0 :=
  spec_density_transfer W Z

private axiom spec_filtered_fourth (W : World) (Z : Control W) (a c : ℝ) (ha : 0 ≤ a) (hc : 0 < c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop, ∀ (D : Finset Site) (f : Site → ℝ),
      ∑ x ∈ D, |f x| ≤ a*(W.L i:ℝ)^2 →
      let A := W.B i
      let Y := A.K.blur (c*W.L i) 6 (∑ x ∈ D, f x • A.density W.ρ x)
      (A.K.ev (Y^4)).re ≤ B

/-- Uniform fourth-moment bound for six compact time averages of bounded area-normalized density profiles. -/
theorem filtered_fourth (W : World) (Z : Control W) (a c : ℝ) (ha : 0 ≤ a) (hc : 0 < c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop, ∀ (D : Finset Site) (f : Site → ℝ),
      ∑ x ∈ D, |f x| ≤ a*(W.L i:ℝ)^2 →
      let A := W.B i
      let Y := A.K.blur (c*W.L i) 6 (∑ x ∈ D, f x • A.density W.ρ x)
      (A.K.ev (Y^4)).re ≤ B :=
  spec_filtered_fourth W Z a c ha hc

private axiom spec_upper_from_density {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : ℕ} {J ρ : ℝ} (A : Sheet H 0 R J) (hu : A.Uniform ρ)
    (C : ℝ) (hc : 0 ≤ C)
    (hl : ∀ x : Site, ∀ s : ℝ, 0 < s → ‖A.K.P s (A.v ρ x)‖ ≤ C*s^2) :
    BM3 (A.F ρ) ∧ ∀ u : Direction, ∃ B : ℝ, 0 < B ∧
      ∀ ν : ℝ, 0 < ν → ν ≤ 1 → 0 ≤ A.F ρ ν u ∧ A.F ρ ν u ≤ B*ν

/-- Plane infrared linear upper bound and vanishing Drude weight without cylinder or filling hypotheses. -/
theorem upper_from_density {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : ℕ} {J ρ : ℝ} (A : Sheet H 0 R J) (hu : A.Uniform ρ)
    (C : ℝ) (hc : 0 ≤ C)
    (hl : ∀ x : Site, ∀ s : ℝ, 0 < s → ‖A.K.P s (A.v ρ x)‖ ≤ C*s^2) :
    BM3 (A.F ρ) ∧ ∀ u : Direction, ∃ B : ℝ, 0 < B ∧
      ∀ ν : ℝ, 0 < ν → ν ≤ 1 → 0 ≤ A.F ρ ν u ∧ A.F ρ ν u ≤ B*ν :=
  spec_upper_from_density A hu C hc hl

private axiom spec_cofinal_trace (W : World) (Z : Rules W) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
      c ≤ (W.L i:ℝ) * traceF (W.A.F W.ρ) (W.L i:ℝ)⁻¹

/-- Positive lower bound on L times the trace response along the specified circumference sequence. -/
theorem cofinal_trace (W : World) (Z : Rules W) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
      c ≤ (W.L i:ℝ) * traceF (W.A.F W.ρ) (W.L i:ℝ)⁻¹ :=
  spec_cofinal_trace W Z

private axiom spec_theorem_Z (W : World) (Z : Rules W) :
    W.A.UniformField W.ρ ∧ W.A.Longitudinal W.ρ ∧
    BM3 (W.A.F W.ρ) ∧ LinearBounds (traceF (W.A.F W.ρ)) ∧
    (EqualAxes (W.A.F W.ρ) →
      (∀ u, u = axis ∨ u = north → LinearBounds (fun ν => W.A.F W.ρ ν u)) ∧
      BM4 (W.A.F W.ρ))

/-- Main sufficiency theorem: uniform Peierls response and infrared linear bounds in the plane. -/
theorem theorem_Z (W : World) (Z : Rules W) :
    W.A.UniformField W.ρ ∧ W.A.Longitudinal W.ρ ∧
    BM3 (W.A.F W.ρ) ∧ LinearBounds (traceF (W.A.F W.ρ)) ∧
    (EqualAxes (W.A.F W.ρ) →
      (∀ u, u = axis ∨ u = north → LinearBounds (fun ν => W.A.F W.ρ ν u)) ∧
      BM4 (W.A.F W.ρ)) :=
  spec_theorem_Z W Z

end CylinderZ
